import java.io.BufferedReader;
import java.io.FileReader;
import java.io.IOException;
import java.util.ArrayDeque;
import java.util.Arrays;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;

public class BranchingBisimAutReducer {

    // In your AUT, label "i" is treated as tau
    private static final int TAU_ID = 0;

    // ====== Trace / heartbeat (reduce only) ======
    private static final boolean TRACE = false;
    private static final long HEARTBEAT_MS = 1000;
    private static final long PROP_HEARTBEAT_EVERY = 200_000;

    private static final class IterStats {
        int iter;
        long iterStartNs;
        long propCalls;
        long insertsNew;
        long insertsDup;
        long pushes;
        long pops;
        long lastBeatNs;
        long lastBeatProp;
    }

    // ============================================================
    // Utils
    // ============================================================

    private static String trim(String s) {
        int n = s.length();
        int i = 0;
        while (i < n && Character.isWhitespace(s.charAt(i))) i++;
        int j = n - 1;
        while (j >= i && Character.isWhitespace(s.charAt(j))) j--;
        return (i <= j) ? s.substring(i, j + 1) : "";
    }

    private static String stripOuterQuotesIfAny(String s) {
        s = trim(s);
        if (s.length() >= 2 && s.charAt(0) == '"' && s.charAt(s.length() - 1) == '"') {
            return s.substring(1, s.length() - 1);
        }
        return s;
    }

    private static long parseU64Strict(String s) {
        s = trim(s);
        if (s.isEmpty()) throw new IllegalArgumentException("Expected a number but got empty string");
        long x = 0;
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if (c < '0' || c > '9') throw new IllegalArgumentException("Non-digit character in number: " + s);
            long nx = x * 10 + (c - '0');
            if (nx < x) throw new IllegalArgumentException("Numeric overflow: " + s);
            x = nx;
        }
        return x;
    }

    private static String normalizeDashes(String s) {
        if (s == null) return "";
        return s.replace('\u2013', '-')
                .replace('\u2014', '-')
                .replace('\u2212', '-')
                .trim();
    }

    private static int findFlagIndex(String[] args, String flag) {
        String want = normalizeDashes(flag);
        for (int i = 0; i < args.length; i++) {
            if (want.equalsIgnoreCase(normalizeDashes(args[i]))) return i;
        }
        return -1;
    }

    private static String normalizeActionText(String raw) {
        if (raw == null) return "";
        String s = trim(raw);
        s = stripOuterQuotesIfAny(s);
        s = trim(s);
        if (s.length() >= 2 && s.charAt(0) == '{' && s.charAt(s.length() - 1) == '}') {
            s = trim(s.substring(1, s.length() - 1));
        }
        return s;
    }

    // ============================================================
    // Label interning (string <-> id)
    // ============================================================

    private static final class LabelInterner {
        private final Map<String, Integer> map = new HashMap<>();
        private int nextId = 1;
        private String[] idToText = new String[16];

        LabelInterner() {
            map.put("i", TAU_ID);
            idToText[TAU_ID] = "i";
        }

        int getId(String labelText) {
            if ("i".equals(labelText)) return TAU_ID;
            Integer id = map.get(labelText);
            if (id != null) return id;
            int newId = nextId++;
            map.put(labelText, newId);
            ensureIdToText(newId);
            idToText[newId] = labelText;
            return newId;
        }

        String getText(int id) {
            if (id == TAU_ID) return "i";
            if (id < 0 || id >= idToText.length) return null;
            return idToText[id];
        }

        int maxId() {
            return nextId - 1;
        }

        private void ensureIdToText(int id) {
            if (id < idToText.length) return;
            int nc = idToText.length;
            while (nc <= id) nc <<= 1;
            idToText = Arrays.copyOf(idToText, nc);
        }
    }

    // ============================================================
    // LTS in CSR
    // ============================================================

    private static final class LTS {
        int n;
        int[] outOff;
        int[] outTo;
        int[] outLbl;
        int[] tauInOff;
        int[] tauInSrc;
    }

    private static final class AutHeader {
        long init;
        int m;
        int n;
    }

    // ============================================================
    // AUT loader
    // ============================================================

    private static final class AutLoader {

        static final class Loaded {
            final LTS lts;
            final AutHeader header;
            final LabelInterner interner;
            int keptM;
            int droppedM;
            long vProcessNs;

            Loaded(LTS lts, AutHeader header, LabelInterner interner) {
                this.lts = lts;
                this.header = header;
                this.interner = interner;
            }
        }

        static Loaded loadStrict(String path, String vertexSetArg) throws IOException {
            final long t0 = System.nanoTime();

            // IMPORTANT: V is parsed by ":" only
            Map<String, Boolean> V = new HashMap<>();
            if (vertexSetArg != null) {
                String arg = vertexSetArg;
                if (!arg.isEmpty()) {
                    String[] parts = arg.split(":");
                    for (String p : parts) {
                        if (p == null) continue;
                        String v = normalizeLabel(p);
                        if (!v.isEmpty()) V.put(v, Boolean.TRUE);
                    }
                }
            }

            try (BufferedReader br = new BufferedReader(new FileReader(path))) {
                String line;

                while ((line = br.readLine()) != null) {
                    line = trim(line);
                    if (!line.isEmpty()) break;
                }
                if (line == null) throw new IllegalArgumentException("AUT file is empty: missing header");

                AutHeader header = parseHeaderStrict(line);
                int n = header.n;
                int m = header.m;

                int[] src = new int[m];
                int[] dst = new int[m];
                int[] lbl = new int[m];

                LabelInterner interner = new LabelInterner();

                int readEdges = 0;
                int kept = 0;
                int dropped = 0;

                while (readEdges < m && (line = br.readLine()) != null) {
                    line = trim(line);
                    if (line.isEmpty()) continue;

                    Transition tr = parseTransitionLine(line);
                    readEdges++;

                    if (tr.from < 0 || tr.from >= n || tr.to < 0 || tr.to >= n) {
                        throw new IllegalArgumentException("State index out of range: n=" + n + ", line=" + line);
                    }

                    String labelText = normalizeLabel(tr.labelText);

                    if (!V.isEmpty() && V.containsKey(labelText)) {
                        dropped++;
                        continue;
                    }

                    int a = interner.getId(labelText);
                    src[kept] = tr.from;
                    dst[kept] = tr.to;
                    lbl[kept] = a;
                    kept++;
                }

                if (readEdges != m) {
                    throw new IllegalArgumentException(
                            "Transition count mismatch: header m=" + m + ", actually read transitions=" + readEdges);
                }

                while ((line = br.readLine()) != null) {
                    if (!trim(line).isEmpty()) {
                        throw new IllegalArgumentException("File contains extra transition line: " + line);
                    }
                }

                src = Arrays.copyOf(src, kept);
                dst = Arrays.copyOf(dst, kept);
                lbl = Arrays.copyOf(lbl, kept);

                LTS lts = buildCsr(n, src, dst, lbl);

                Loaded loaded = new Loaded(lts, header, interner);
                loaded.keptM = kept;
                loaded.droppedM = dropped;
                loaded.vProcessNs = System.nanoTime() - t0;
                return loaded;
            }
        }

        private static AutHeader parseHeaderStrict(String line) {
            line = trim(line);
            if (!line.startsWith("des")) throw new IllegalArgumentException("Header must start with 'des': " + line);
            int lp = line.indexOf('(');
            int rp = line.lastIndexOf(')');
            if (lp < 0 || rp < 0 || rp <= lp) throw new IllegalArgumentException("Header parentheses format error: " + line);

            String inside = line.substring(lp + 1, rp);
            String[] parts = inside.split(",");
            if (parts.length != 3) throw new IllegalArgumentException("Header must have 3 fields: " + line);

            String sInit = trim(parts[0]);
            String sM = trim(parts[1]);
            String sN = trim(parts[2]);

            if (sInit.equals("?") || sM.equals("?") || sN.equals("?")) {
                throw new IllegalArgumentException("Strict mode forbids '?' in header: " + line);
            }

            long init = parseU64Strict(sInit);
            long m64 = parseU64Strict(sM);
            long n64 = parseU64Strict(sN);

            if (init != 0) throw new IllegalArgumentException("Strict mode requires init=0, but got " + init);
            if (n64 <= 0) throw new IllegalArgumentException("n must be >= 1, but got " + n64);
            if (m64 < 0) throw new IllegalArgumentException("m must be non-negative, but got " + m64);
            if (n64 > Integer.MAX_VALUE || m64 > Integer.MAX_VALUE) {
                throw new IllegalArgumentException("n or m too large (exceeds int range)");
            }

            AutHeader h = new AutHeader();
            h.init = init;
            h.m = (int) m64;
            h.n = (int) n64;
            return h;
        }

        private static final class Transition {
            int from;
            String labelText;
            int to;
        }

        private static Transition parseTransitionLine(String line) {
            line = trim(line);
            int lp = line.indexOf('(');
            int rp = line.lastIndexOf(')');
            if (lp < 0 || rp < 0 || rp <= lp) throw new IllegalArgumentException("Transition parentheses format error: " + line);

            int i = lp + 1;
            int comma1 = line.indexOf(',', i);
            if (comma1 < 0 || comma1 > rp) throw new IllegalArgumentException("Missing first comma: " + line);

            String sFrom = trim(line.substring(i, comma1));
            long from64 = parseU64Strict(sFrom);
            if (from64 > Integer.MAX_VALUE) throw new IllegalArgumentException("from exceeds int: " + line);

            i = comma1 + 1;
            while (i < rp && Character.isWhitespace(line.charAt(i))) i++;
            if (i >= rp) throw new IllegalArgumentException("Missing label: " + line);

            Transition tr = new Transition();
            tr.from = (int) from64;

            if (line.charAt(i) == '"') {
                int ql = i;
                int qr = line.lastIndexOf('"', rp);
                if (qr <= ql) throw new IllegalArgumentException("Quoted label not closed: " + line);

                tr.labelText = line.substring(ql + 1, qr);

                int comma2 = line.indexOf(',', qr + 1);
                if (comma2 < 0 || comma2 > rp) throw new IllegalArgumentException("Missing second comma: " + line);

                String sTo = trim(line.substring(comma2 + 1, rp));
                long to64 = parseU64Strict(sTo);
                if (to64 > Integer.MAX_VALUE) throw new IllegalArgumentException("to exceeds int: " + line);

                tr.to = (int) to64;
                return tr;
            } else {
                int comma2 = line.indexOf(',', i);
                if (comma2 < 0 || comma2 > rp) throw new IllegalArgumentException("Missing second comma: " + line);

                tr.labelText = trim(line.substring(i, comma2));

                String sTo = trim(line.substring(comma2 + 1, rp));
                long to64 = parseU64Strict(sTo);
                if (to64 > Integer.MAX_VALUE) throw new IllegalArgumentException("to exceeds int: " + line);

                tr.to = (int) to64;
                return tr;
            }
        }

        private static String normalizeLabel(String raw) {
            raw = trim(raw);
            raw = stripOuterQuotesIfAny(raw);
            raw = trim(raw);
            if (raw.equals("i")) return "i";
            return raw;
        }

        private static LTS buildCsr(int n, int[] src, int[] dst, int[] lbl) {
            int m = src.length;

            int[] outOff = new int[n + 1];
            for (int i = 0; i < m; i++) outOff[src[i] + 1]++;
            for (int s = 1; s <= n; s++) outOff[s] += outOff[s - 1];

            int[] outTo = new int[m];
            int[] outLbl = new int[m];
            int[] cur = Arrays.copyOf(outOff, outOff.length);

            for (int i = 0; i < m; i++) {
                int s = src[i];
                int pos = cur[s]++;
                outTo[pos] = dst[i];
                outLbl[pos] = lbl[i];
            }

            int[] tauInOff = new int[n + 1];
            int mtau = 0;
            for (int i = 0; i < m; i++) {
                if (lbl[i] == TAU_ID) {
                    tauInOff[dst[i] + 1]++;
                    mtau++;
                }
            }
            for (int t = 1; t <= n; t++) tauInOff[t] += tauInOff[t - 1];

            int[] tauInSrc = new int[mtau];
            int[] curIn = Arrays.copyOf(tauInOff, tauInOff.length);
            for (int i = 0; i < m; i++) {
                if (lbl[i] == TAU_ID) {
                    int t = dst[i];
                    int pos = curIn[t]++;
                    tauInSrc[pos] = src[i];
                }
            }

            LTS lts = new LTS();
            lts.n = n;
            lts.outOff = outOff;
            lts.outTo = outTo;
            lts.outLbl = outLbl;
            lts.tauInOff = tauInOff;
            lts.tauInSrc = tauInSrc;
            return lts;
        }
    }

    // ============================================================
    // Reducer
    // ============================================================

    private static long splitmix64(long x) {
        x += 0x9e3779b97f4a7c15L;
        x = (x ^ (x >>> 30)) * 0xbf58476d1ce4e5b9L;
        x = (x ^ (x >>> 27)) * 0x94d049bb133111ebL;
        return x ^ (x >>> 31);
    }

    private static long packPair(int labelId, int blockId) {
        return (((long) labelId) << 32) | (blockId & 0xffffffffL);
    }

    private static final class SigState {
        long[] keys;
        int[] stamp;
        int mask;

        long[] list;
        int listLen;

        long fingerprint;
        int size;

        long orderedHash;

        void init(int initCapPow2) {
            int cap = 1;
            while (cap < initCapPow2) cap <<= 1;
            keys = new long[cap];
            stamp = new int[cap];
            mask = cap - 1;
            list = new long[Math.max(8, cap / 2)];
        }

        void beginIter() {
            listLen = 0;
            fingerprint = 0;
            size = 0;
            orderedHash = 0;
        }

        private void ensureListCapacity(int need) {
            if (need <= list.length) return;
            int newCap = list.length;
            while (newCap < need) newCap <<= 1;
            list = Arrays.copyOf(list, newCap);
        }

        private void rehashGrow(int iterStamp) {
            int oldCap = keys.length;
            long[] oldKeys = keys;
            int[] oldStamp = stamp;

            int newCap = oldCap << 1;
            keys = new long[newCap];
            stamp = new int[newCap];
            mask = newCap - 1;

            for (int i = 0; i < oldCap; i++) {
                if (oldStamp[i] != iterStamp) continue;
                long k = oldKeys[i];
                int idx = (int) splitmix64(k) & mask;
                while (true) {
                    if (stamp[idx] != iterStamp) {
                        stamp[idx] = iterStamp;
                        keys[idx] = k;
                        break;
                    }
                    idx = (idx + 1) & mask;
                }
            }
        }

        boolean insert(long k, int iterStamp, IterStats st) {
            int idx = (int) splitmix64(k) & mask;

            while (true) {
                if (stamp[idx] != iterStamp) {
                    stamp[idx] = iterStamp;
                    keys[idx] = k;

                    ensureListCapacity(listLen + 1);
                    list[listLen++] = k;

                    fingerprint ^= splitmix64(k);
                    size++;
                    if (st != null) st.insertsNew++;

                    if ((size * 100) >= (keys.length * 85)) {
                        rehashGrow(iterStamp);
                    }
                    return true;
                }
                if (keys[idx] == k) {
                    if (st != null) st.insertsDup++;
                    return false;
                }
                idx = (idx + 1) & mask;
            }
        }

        void sortListAndHash() {
            Arrays.sort(list, 0, listLen);
            long h = 0x9e3779b97f4a7c15L ^ (listLen * 0xBF58476D1CE4E5B9L);
            for (int i = 0; i < listLen; i++) {
                long x = list[i] + 0xD1B54A32D192ED03L;
                h = splitmix64(h ^ x);
            }
            orderedHash = h;
        }

        boolean equalsList(SigState other) {
            if (this.listLen != other.listLen) return false;
            for (int i = 0; i < listLen; i++) if (this.list[i] != other.list[i]) return false;
            return true;
        }
    }

    private static final class InertTauIn {
        int[] off;
        int[] src;
        int mInert;

        void ensureCapacity(int n, int maxTauEdges) {
            if (off == null || off.length != n + 1) off = new int[n + 1];
            if (src == null || src.length < maxTauEdges) src = new int[maxTauEdges];
        }

        void build(LTS lts, int[] pi) {
            final int n = lts.n;
            final int[] tauInOff = lts.tauInOff;
            final int[] tauInSrc = lts.tauInSrc;

            Arrays.fill(off, 0);

            int total = 0;
            for (int t = 0; t < n; t++) {
                int bt = pi[t];
                int b = tauInOff[t];
                int e = tauInOff[t + 1];
                int cnt = 0;
                for (int i = b; i < e; i++) {
                    int p = tauInSrc[i];
                    if (pi[p] == bt) cnt++;
                }
                off[t + 1] = cnt;
                total += cnt;
            }

            for (int i = 1; i <= n; i++) off[i] += off[i - 1];
            mInert = total;

            int[] cur = Arrays.copyOf(off, off.length);
            for (int t = 0; t < n; t++) {
                int bt = pi[t];
                int b = tauInOff[t];
                int e = tauInOff[t + 1];
                for (int i = b; i < e; i++) {
                    int p = tauInSrc[i];
                    if (pi[p] != bt) continue;
                    src[cur[t]++] = p;
                }
            }
        }
    }

    private static final class InertTauOut {
        int[] off;
        int[] to;
        int mInert;

        void ensureCapacity(int n, int maxTauEdges) {
            if (off == null || off.length != n + 1) off = new int[n + 1];
            if (to == null || to.length < maxTauEdges) to = new int[maxTauEdges];
        }

        void build(LTS lts, int[] pi) {
            final int n = lts.n;
            final int[] outOff = lts.outOff, outTo = lts.outTo, outLbl = lts.outLbl;

            Arrays.fill(off, 0);

            int total = 0;
            for (int s = 0; s < n; s++) {
                int bs = pi[s];
                int b = outOff[s], e = outOff[s + 1];
                int cnt = 0;
                for (int i = b; i < e; i++) {
                    if (outLbl[i] != TAU_ID) continue;
                    int t = outTo[i];
                    if (pi[t] == bs) cnt++;
                }
                off[s + 1] = cnt;
                total += cnt;
            }

            for (int i = 1; i <= n; i++) off[i] += off[i - 1];
            mInert = total;

            int[] cur = Arrays.copyOf(off, off.length);
            for (int s = 0; s < n; s++) {
                int bs = pi[s];
                int b = outOff[s], e = outOff[s + 1];
                for (int i = b; i < e; i++) {
                    if (outLbl[i] != TAU_ID) continue;
                    int t = outTo[i];
                    if (pi[t] != bs) continue;
                    to[cur[s]++] = t;
                }
            }
        }
    }

    private static final class SCCWork {
        int[] order;
        int ordSz;
        int[] vis;
        int stamp = 1;
        int[] stV;
        int[] stEi;

        SCCWork(int n) {
            order = new int[n];
            vis = new int[n];
            stV = new int[Math.max(8, n)];
            stEi = new int[Math.max(8, n)];
        }

        void reset(int n) {
            if (order.length != n) order = new int[n];
            if (vis.length != n) vis = new int[n];
            ordSz = 0;
            stamp++;
            if (stamp == 0) {
                stamp = 1;
                Arrays.fill(vis, 0);
            }
        }

        void ensureStack(int need) {
            if (need <= stV.length) return;
            int nc = stV.length;
            while (nc < need) nc <<= 1;
            stV = Arrays.copyOf(stV, nc);
            stEi = Arrays.copyOf(stEi, nc);
        }
    }

    private static int buildSCC_Kosaraju(int n,
                                         InertTauOut outG,
                                         InertTauIn inG,
                                         int[] compOf,
                                         SCCWork wk) {
        wk.reset(n);

        for (int s0 = 0; s0 < n; s0++) {
            if (wk.vis[s0] == wk.stamp) continue;

            wk.ensureStack(1);
            int sp = 0;
            wk.stV[sp] = s0;
            wk.stEi[sp] = outG.off[s0];
            sp++;
            wk.vis[s0] = wk.stamp;

            while (sp > 0) {
                int top = sp - 1;
                int v = wk.stV[top];
                int ei = wk.stEi[top];
                int end = outG.off[v + 1];

                if (ei < end) {
                    int to = outG.to[ei];
                    wk.stEi[top] = ei + 1;
                    if (wk.vis[to] != wk.stamp) {
                        wk.ensureStack(sp + 1);
                        wk.stV[sp] = to;
                        wk.stEi[sp] = outG.off[to];
                        sp++;
                        wk.vis[to] = wk.stamp;
                    }
                } else {
                    wk.order[wk.ordSz++] = v;
                    sp--;
                }
            }
        }

        Arrays.fill(compOf, -1);
        int compCnt = 0;

        int[] stack = wk.stV;
        for (int idx = wk.ordSz - 1; idx >= 0; idx--) {
            int v0 = wk.order[idx];
            if (compOf[v0] != -1) continue;

            int sp2 = 0;
            compOf[v0] = compCnt;
            stack[sp2++] = v0;

            while (sp2 > 0) {
                int v = stack[--sp2];
                int b = inG.off[v];
                int e = inG.off[v + 1];
                for (int i = b; i < e; i++) {
                    int p = inG.src[i];
                    if (compOf[p] != -1) continue;
                    compOf[p] = compCnt;
                    if (sp2 == stack.length) wk.ensureStack(sp2 + 1);
                    stack = wk.stV;
                    stack[sp2++] = p;
                }
            }

            compCnt++;
        }

        return compCnt;
    }

    private static final class CompPred {
        int[] off;
        int[] pred;
        long[] tmpEdges;

        void ensureTmp(int need) {
            if (tmpEdges == null || tmpEdges.length < need) tmpEdges = new long[need];
        }

        void ensureCSR(int compCnt, int edgeCnt) {
            if (off == null || off.length < compCnt + 1) off = new int[compCnt + 1];
            if (pred == null || pred.length < edgeCnt) pred = new int[edgeCnt];
        }
    }

    private static void buildCompPred(int n, int compCnt,
                                      int[] compOf,
                                      InertTauIn inertIn,
                                      CompPred cp) {
        int mInert = inertIn.mInert;
        cp.ensureTmp(Math.max(1, mInert));

        int k = 0;
        for (int t = 0; t < n; t++) {
            int ct = compOf[t];
            int b = inertIn.off[t], e = inertIn.off[t + 1];
            for (int i = b; i < e; i++) {
                int p = inertIn.src[i];
                int cpred = compOf[p];
                if (cpred == ct) continue;
                cp.tmpEdges[k++] = (((long) ct) << 32) | (cpred & 0xffffffffL);
            }
        }

        if (k == 0) {
            cp.ensureCSR(compCnt, 0);
            Arrays.fill(cp.off, 0, compCnt + 1, 0);
            return;
        }

        Arrays.sort(cp.tmpEdges, 0, k);

        int uniq = 1;
        for (int i = 1; i < k; i++) if (cp.tmpEdges[i] != cp.tmpEdges[i - 1]) uniq++;

        cp.ensureCSR(compCnt, uniq);
        Arrays.fill(cp.off, 0, compCnt + 1, 0);

        long prev = Long.MIN_VALUE;
        for (int i = 0; i < k; i++) {
            long e = cp.tmpEdges[i];
            if (e == prev) continue;
            prev = e;
            int toComp = (int) (e >>> 32);
            cp.off[toComp + 1]++;
        }
        for (int i = 1; i <= compCnt; i++) cp.off[i] += cp.off[i - 1];

        int[] cur = Arrays.copyOf(cp.off, compCnt + 1);
        prev = Long.MIN_VALUE;
        for (int i = 0; i < k; i++) {
            long e = cp.tmpEdges[i];
            if (e == prev) continue;
            prev = e;
            int toComp = (int) (e >>> 32);
            int fromComp = (int) e;
            cp.pred[cur[toComp]++] = fromComp;
        }
    }

    private static final class SigArenaComp {
        SigState[] sig;
        int iterStamp = 1;
        int compCntCur = 0;

        void ensure(int compCnt, int initCapPow2) {
            if (sig == null) {
                sig = new SigState[compCnt];
                for (int i = 0; i < compCnt; i++) {
                    sig[i] = new SigState();
                    sig[i].init(initCapPow2);
                }
            } else if (sig.length < compCnt) {
                int old = sig.length;
                sig = Arrays.copyOf(sig, compCnt);
                for (int i = old; i < compCnt; i++) {
                    sig[i] = new SigState();
                    sig[i].init(initCapPow2);
                }
            }
            compCntCur = compCnt;
        }

        void beginIter() {
            iterStamp++;
            if (iterStamp == 0) {
                iterStamp = 1;
                for (int i = 0; i < compCntCur; i++) Arrays.fill(sig[i].stamp, 0);
            }
            for (int i = 0; i < compCntCur; i++) sig[i].beginIter();
        }
    }

    private static final class IntStack {
        private int[] a;
        private int sz;

        IntStack(int cap) {
            a = new int[Math.max(8, cap)];
            sz = 0;
        }

        void clear() { sz = 0; }
        boolean isEmpty() { return sz == 0; }

        void push(int x) {
            if (sz == a.length) a = Arrays.copyOf(a, a.length << 1);
            a[sz++] = x;
        }

        int pop() { return a[--sz]; }
    }

    private static final class CompWork {
        IntStack stack = new IntStack(1024);
        int[] inStackStamp = new int[1024];
        int stamp = 1;

        void ensure(int compCnt) {
            if (inStackStamp.length < compCnt) inStackStamp = Arrays.copyOf(inStackStamp, compCnt);
        }

        void begin() {
            stamp++;
            if (stamp == 0) {
                stamp = 1;
                Arrays.fill(inStackStamp, 0);
            }
            stack.clear();
        }

        boolean markAndPush(int c, IterStats st) {
            if (inStackStamp[c] == stamp) return false;
            inStackStamp[c] = stamp;
            stack.push(c);
            if (st != null) st.pushes++;
            return true;
        }
    }

    private static void heartbeat(IterStats st, int s, int edgeIndexInS) {
        if (!TRACE || st == null) return;

        long now = System.nanoTime();
        long elapsedMs = (now - st.lastBeatNs) / 1_000_000L;

        boolean timeDue = elapsedMs >= HEARTBEAT_MS;
        boolean countDue = (st.propCalls - st.lastBeatProp) >= PROP_HEARTBEAT_EVERY;

        if (!timeDue && !countDue) return;

        long totalMs = (now - st.iterStartNs) / 1_000_000L;
        System.out.printf(
                "  [Iter %d heartbeat] t=%dms, propCalls=%d, insertsNew=%d, insertsDup=%d, pushes=%d, pops=%d, at s=%d edge#=%d%n",
                st.iter, totalMs,
                st.propCalls, st.insertsNew, st.insertsDup, st.pushes, st.pops,
                s, edgeIndexInS
        );
        System.out.flush();

        st.lastBeatNs = now;
        st.lastBeatProp = st.propCalls;
    }

    private static void computeSignaturesBySCC(LTS lts,
                                               int[] pi,
                                               SigArenaComp arenaC,
                                               InertTauOut inertOut,
                                               InertTauIn inertIn,
                                               int[] compOf,
                                               SCCWork sccWk,
                                               CompPred compPred,
                                               CompWork workC,
                                               int[] propPosC,
                                               IterStats st) {
        final int n = lts.n;
        final int[] outOff = lts.outOff, outTo = lts.outTo, outLbl = lts.outLbl;

        inertOut.build(lts, pi);
        inertIn.build(lts, pi);

        int compCnt = buildSCC_Kosaraju(n, inertOut, inertIn, compOf, sccWk);

        buildCompPred(n, compCnt, compOf, inertIn, compPred);

        arenaC.ensure(compCnt, 64);
        arenaC.beginIter();

        workC.ensure(compCnt);
        workC.begin();

        if (propPosC.length < compCnt) throw new IllegalStateException("propPosC too small");
        Arrays.fill(propPosC, 0, compCnt, 0);

        for (int s = 0; s < n; s++) {
            int cs = compOf[s];
            SigState sig = arenaC.sig[cs];

            int begin = outOff[s];
            int end = outOff[s + 1];
            int localEdge = 0;

            for (int i = begin; i < end; i++, localEdge++) {
                int a = outLbl[i];
                int u = outTo[i];

                if (a == TAU_ID && pi[s] == pi[u]) continue;

                long key = packPair(a, pi[u]);

                if (st != null) st.propCalls++;
                heartbeat(st, s, localEdge);

                if (sig.insert(key, arenaC.iterStamp, st)) {
                    if (propPosC[cs] < sig.listLen) workC.markAndPush(cs, st);
                }
            }
        }

        while (!workC.stack.isEmpty()) {
            int ct = workC.stack.pop();
            if (st != null) st.pops++;

            SigState stt = arenaC.sig[ct];

            while (propPosC[ct] < stt.listLen) {
                long key = stt.list[propPosC[ct]++];

                int b = compPred.off[ct];
                int e = compPred.off[ct + 1];
                for (int i = b; i < e; i++) {
                    int cp = compPred.pred[i];
                    SigState sp = arenaC.sig[cp];

                    if (sp.insert(key, arenaC.iterStamp, st)) {
                        if (propPosC[cp] < sp.listLen) workC.markAndPush(cp, st);
                    }
                }
            }
        }
    }

    private static boolean reassignPartitionHashConsRefineOnly_ByComp(SigArenaComp arenaC,
                                                                      int[] compOf,
                                                                      int[] pi,
                                                                      int[] newPi) {
        final int n = pi.length;

        for (int c = 0; c < arenaC.compCntCur; c++) arenaC.sig[c].sortListAndHash();

        int cap = 1;
        while (cap < (n << 1)) cap <<= 1;
        int mask = cap - 1;

        int[] rep = new int[cap];
        int[] usedStamp = new int[cap];
        int stamp = 1;
        Arrays.fill(rep, -1);

        int nextId = 0;

        for (int s = 0; s < n; s++) {
            SigState ss = arenaC.sig[compOf[s]];
            int oldBlock = pi[s];

            long h = ss.orderedHash
                    ^ (ss.fingerprint + 0x9e3779b97f4a7c15L)
                    ^ (((long) ss.size) << 17)
                    ^ (((long) oldBlock) * 0xD6E8FEB86659FD93L);

            int idx = (int) splitmix64(h) & mask;

            while (true) {
                if (usedStamp[idx] != stamp) {
                    usedStamp[idx] = stamp;
                    rep[idx] = s;
                    newPi[s] = nextId++;
                    break;
                }

                int r = rep[idx];

                if (pi[r] == oldBlock) {
                    SigState sr = arenaC.sig[compOf[r]];
                    if (sr.size == ss.size &&
                        sr.fingerprint == ss.fingerprint &&
                        sr.orderedHash == ss.orderedHash &&
                        ss.equalsList(sr)) {
                        newPi[s] = newPi[r];
                        break;
                    }
                }

                idx = (idx + 1) & mask;
            }
        }

        boolean changed = false;
        for (int s = 0; s < n; s++) {
            if (pi[s] != newPi[s]) {
                changed = true;
                break;
            }
        }
        if (changed) System.arraycopy(newPi, 0, pi, 0, n);
        return changed;
    }

    private static final class ReduceResult {
        final int[] pi;
        final int iterations;
        final long bisimNs;

        ReduceResult(int[] pi, int iterations, long bisimNs) {
            this.pi = pi;
            this.iterations = iterations;
            this.bisimNs = bisimNs;
        }
    }

    public static ReduceResult reduce(LTS lts) {
        final long t0All = System.nanoTime();

        final int n = lts.n;
        int[] pi = new int[n];
        int[] newPi = new int[n];

        InertTauOut inertOut = new InertTauOut();
        InertTauIn inertIn = new InertTauIn();
        inertOut.ensureCapacity(n, lts.tauInSrc.length);
        inertIn.ensureCapacity(n, lts.tauInSrc.length);

        int[] compOf = new int[n];
        SCCWork sccWk = new SCCWork(n);
        CompPred compPred = new CompPred();

        SigArenaComp arenaC = new SigArenaComp();
        CompWork workC = new CompWork();
        int[] propPosC = new int[n];

        int iter = 0;
        while (true) {
            IterStats st = TRACE ? new IterStats() : null;
            long t0 = System.nanoTime();
            if (st != null) {
                st.iter = iter;
                st.iterStartNs = t0;
                st.lastBeatNs = t0;
                st.lastBeatProp = 0;
            }

            computeSignaturesBySCC(lts, pi, arenaC, inertOut, inertIn, compOf, sccWk, compPred, workC, propPosC, st);
            boolean changed = reassignPartitionHashConsRefineOnly_ByComp(arenaC, compOf, pi, newPi);

            iter++;
            if (!changed) break;
        }

        long bisimNs = System.nanoTime() - t0All;
        return new ReduceResult(pi, iter, bisimNs);
    }

    private static int blocksOf(int[] pi) {
        int max = 0;
        for (int x : pi) if (x > max) max = x;
        return max + 1;
    }

    // ============================================================
    // IR(phi, Actions)
    // ============================================================

    public interface IRChecker {
        boolean IR(String phiText, String[] actions, int count);
    }

    public static final class ModalFormulaIR implements IRChecker {
        private final Set<String> phiActions;

        public ModalFormulaIR(String phiText) {
            this.phiActions = extractFormulaActions(phiText);
        }

        @Override
        public boolean IR(String phiTextIgnored, String[] actions, int count) {
            for (int i = 0; i < count; i++) {
                String a = normalizeActionText(actions[i]);
                if (a.isEmpty()) continue;
                if (phiActions.contains(a)) return false;
            }
            return true;
        }
    }

    private static Set<String> extractFormulaActions(String phiText) {
        Set<String> set = new HashSet<>();
        if (phiText == null) return set;
        String s = phiText;

        for (int i = 0; i < s.length(); i++) {
            if (s.charAt(i) != '<') continue;
            int j = s.indexOf('>', i + 1);
            if (j < 0) break;
            String a = normalizeActionText(s.substring(i + 1, j));
            if (!a.isEmpty()) set.add(a);
            i = j;
        }

        int idx = 0;
        while (true) {
            int i = s.indexOf("\\langle", idx);
            if (i < 0) break;
            int j = s.indexOf("\\rangle", i + 7);
            if (j < 0) break;
            String a = normalizeActionText(s.substring(i + 7, j));
            if (!a.isEmpty()) set.add(a);
            idx = j + 7;
        }

        return set;
    }

    // ============================================================
    // Counterexample generation
    // ============================================================

    public enum BrCEKind {
        TRUE,
        COUNTEREXAMPLE,
        BOT_SEARCH_EXHAUSTED,
        BOT_NODE_LIMIT
    }

    private enum OneSideKind {
        COUNTEREXAMPLE,
        SEARCH_EXHAUSTED,
        NODE_LIMIT
    }

    public static final class Counterexample {
        public final int originP, originQ;
        public final int witnessP;
        public final int[] pathActs;
        public final int pathLen;
        public final int[] F;
        public final int Flen;

        Counterexample(int originP, int originQ, int witnessP,
                       int[] pathActs, int pathLen,
                       int[] F, int Flen) {
            this.originP = originP;
            this.originQ = originQ;
            this.witnessP = witnessP;
            this.pathActs = pathActs;
            this.pathLen = pathLen;
            this.F = F;
            this.Flen = Flen;
        }
    }

    private static final class OneSideResult {
        final OneSideKind kind;
        final Counterexample ce;

        private OneSideResult(OneSideKind kind, Counterexample ce) {
            this.kind = kind;
            this.ce = ce;
        }

        static OneSideResult CE(Counterexample ce) {
            return new OneSideResult(OneSideKind.COUNTEREXAMPLE, ce);
        }

        static OneSideResult Exhausted() {
            return new OneSideResult(OneSideKind.SEARCH_EXHAUSTED, null);
        }

        static OneSideResult NodeLimit() {
            return new OneSideResult(OneSideKind.NODE_LIMIT, null);
        }
    }

    public static final class BrCEResult {
        public final BrCEKind kind;
        public final Counterexample ce;

        private BrCEResult(BrCEKind kind, Counterexample ce) {
            this.kind = kind;
            this.ce = ce;
        }

        public static BrCEResult True() { return new BrCEResult(BrCEKind.TRUE, null); }
        public static BrCEResult CE(Counterexample ce) { return new BrCEResult(BrCEKind.COUNTEREXAMPLE, ce); }
        public static BrCEResult BotSearchExhausted() { return new BrCEResult(BrCEKind.BOT_SEARCH_EXHAUSTED, null); }
        public static BrCEResult BotNodeLimit() { return new BrCEResult(BrCEKind.BOT_NODE_LIMIT, null); }
    }

    private static final class CEIntArena {
        int[] data = new int[1024];
        int used = 0;

        int allocCopy(int[] src, int offSrc, int len) {
            if (len <= 0) return -1;
            int need = used + len;
            if (need > data.length) {
                int nc = data.length;
                while (nc < need) nc <<= 1;
                data = Arrays.copyOf(data, nc);
            }
            int off = used;
            System.arraycopy(src, offSrc, data, off, len);
            used += len;
            return off;
        }
    }

    private static final class CEStampSet {
        int[] stamp;
        int curStamp = 1;
        int[] list = new int[64];
        int size = 0;

        CEStampSet(int universeSize) {
            stamp = new int[universeSize];
        }

        void reset() {
            size = 0;
            curStamp++;
            if (curStamp == 0) {
                curStamp = 1;
                Arrays.fill(stamp, 0);
            }
        }

        boolean add(int x) {
            if (stamp[x] == curStamp) return false;
            stamp[x] = curStamp;
            if (size == list.length) list = Arrays.copyOf(list, list.length << 1);
            list[size++] = x;
            return true;
        }

        boolean contains(int x) { return stamp[x] == curStamp; }
    }

    private static final class QSetRef {
        int off, len;
        long hash;
        QSetRef(int off, int len, long hash) { this.off = off; this.len = len; this.hash = hash; }
    }

    private static long hashSortedSlice(int[] data, int off, int len) {
        long h = 0x9e3779b97f4a7c15L ^ ((long) len * 0xBF58476D1CE4E5B9L);
        for (int i = 0; i < len; i++) {
            long x = (data[off + i] * 0xD1B54A32D192ED03L) + 0x94d049bb133111ebL;
            h = splitmix64(h ^ x);
        }
        return h;
    }

    private static boolean equalSortedSlice(int[] data, int off1, int off2, int len) {
        for (int i = 0; i < len; i++) if (data[off1 + i] != data[off2 + i]) return false;
        return true;
    }

    private static final class NodeStore {
        int[] p = new int[1024];
        int[] qOff = new int[1024];
        int[] qLen = new int[1024];
        long[] qHash = new long[1024];
        int[] parent = new int[1024];
        int[] parentAct = new int[1024];
        int[] depth = new int[1024];
        int size = 0;

        int add(int pVal, QSetRef qs, int parentId, int act, int dep) {
            int id = size++;
            if (id == p.length) grow();
            p[id] = pVal;
            qOff[id] = qs.off;
            qLen[id] = qs.len;
            qHash[id] = qs.hash;
            parent[id] = parentId;
            parentAct[id] = act;
            depth[id] = dep;
            return id;
        }

        private void grow() {
            int nc = p.length << 1;
            p = Arrays.copyOf(p, nc);
            qOff = Arrays.copyOf(qOff, nc);
            qLen = Arrays.copyOf(qLen, nc);
            qHash = Arrays.copyOf(qHash, nc);
            parent = Arrays.copyOf(parent, nc);
            parentAct = Arrays.copyOf(parentAct, nc);
            depth = Arrays.copyOf(depth, nc);
        }
    }

    private static final class VisitedMap {
        int[] tab;
        int mask;
        int size;

        VisitedMap(int initCapPow2) {
            int cap = 1;
            while (cap < initCapPow2) cap <<= 1;
            tab = new int[cap];
            mask = cap - 1;
        }

        int getOrAdd(int p, QSetRef qs, CEIntArena arena, NodeStore ns,
                     int parentId, int act, int depth, boolean[] isNew) {
            if ((size * 100) >= (tab.length * 70)) rehash(arena, ns);

            long h = splitmix64(qs.hash ^ (((long) p) * 0xD6E8FEB86659FD93L) ^ (qs.len * 0x9e3779b97f4a7c15L));
            int idx = (int) h & mask;

            while (true) {
                int v = tab[idx];
                if (v == 0) {
                    int nodeId = ns.add(p, qs, parentId, act, depth);
                    tab[idx] = nodeId + 1;
                    size++;
                    isNew[0] = true;
                    return nodeId;
                }
                int nodeId = v - 1;
                if (ns.p[nodeId] == p &&
                    ns.qLen[nodeId] == qs.len &&
                    ns.qHash[nodeId] == qs.hash &&
                    equalSortedSlice(arena.data, ns.qOff[nodeId], qs.off, qs.len)) {
                    isNew[0] = false;
                    return nodeId;
                }
                idx = (idx + 1) & mask;
            }
        }

        private void rehash(CEIntArena arena, NodeStore ns) {
            int[] old = tab;
            int newCap = old.length << 1;
            tab = new int[newCap];
            mask = newCap - 1;
            size = 0;

            for (int i = 0; i < old.length; i++) {
                int v = old[i];
                if (v == 0) continue;
                int nodeId = v - 1;

                long qsHash = ns.qHash[nodeId];
                int p = ns.p[nodeId];
                int qLen = ns.qLen[nodeId];

                long h = splitmix64(qsHash ^ (((long) p) * 0xD6E8FEB86659FD93L) ^ (qLen * 0x9e3779b97f4a7c15L));
                int idx = (int) h & mask;
                while (tab[idx] != 0) idx = (idx + 1) & mask;
                tab[idx] = nodeId + 1;
                size++;
            }
        }
    }

    private static final class CEWorkspace {
        final CEIntArena arena = new CEIntArena();
        final CEStampSet stateSet;
        final CEStampSet enabledLbl;
        final CEStampSet weakLbl;

        int[] stack = new int[128];
        int[] tmpA = new int[128];
        int[] tmpB = new int[128];

        CEWorkspace(int nStates, int labelUniverse) {
            stateSet = new CEStampSet(nStates);
            enabledLbl = new CEStampSet(labelUniverse);
            weakLbl = new CEStampSet(labelUniverse);
        }

        void ensureStack(int need) {
            if (need <= stack.length) return;
            int nc = stack.length;
            while (nc < need) nc <<= 1;
            stack = Arrays.copyOf(stack, nc);
        }

        void ensureTmpA(int need) {
            if (need <= tmpA.length) return;
            int nc = tmpA.length;
            while (nc < need) nc <<= 1;
            tmpA = Arrays.copyOf(tmpA, nc);
        }

        void ensureTmpB(int need) {
            if (need <= tmpB.length) return;
            int nc = tmpB.length;
            while (nc < need) nc <<= 1;
            tmpB = Arrays.copyOf(tmpB, nc);
        }
    }

    private static int tauClosureFromSeedList(LTS lts, CEWorkspace wk, int[] seed, int seedLen) {
        wk.stateSet.reset();
        wk.ensureStack(Math.max(8, seedLen));

        int sp = 0;
        for (int i = 0; i < seedLen; i++) {
            int s = seed[i];
            if (wk.stateSet.add(s)) wk.stack[sp++] = s;
        }

        final int[] outOff = lts.outOff, outTo = lts.outTo, outLbl = lts.outLbl;

        while (sp > 0) {
            int u = wk.stack[--sp];
            int b = outOff[u], e = outOff[u + 1];
            for (int i = b; i < e; i++) {
                if (outLbl[i] != TAU_ID) continue;
                int v = outTo[i];
                if (wk.stateSet.add(v)) {
                    if (sp == wk.stack.length) wk.ensureStack(sp + 1);
                    wk.stack[sp++] = v;
                }
            }
        }
        return wk.stateSet.size;
    }

    private static QSetRef makeQSetRefSortedFromStateSet(CEWorkspace wk) {
        int sz = wk.stateSet.size;
        if (sz == 0) return new QSetRef(-1, 0, 0L);
        Arrays.sort(wk.stateSet.list, 0, sz);
        int off = wk.arena.allocCopy(wk.stateSet.list, 0, sz);
        long h = hashSortedSlice(wk.arena.data, off, sz);
        return new QSetRef(off, sz, h);
    }

    private static QSetRef weakPost(LTS lts, CEWorkspace wk, QSetRef qset, int actId) {
        if (qset.len == 0) return new QSetRef(-1, 0, 0L);

        wk.ensureTmpA(qset.len);
        System.arraycopy(wk.arena.data, qset.off, wk.tmpA, 0, qset.len);

        int closSz = tauClosureFromSeedList(lts, wk, wk.tmpA, qset.len);
        wk.ensureTmpA(closSz);
        System.arraycopy(wk.stateSet.list, 0, wk.tmpA, 0, closSz);

        wk.stateSet.reset();
        final int[] outOff = lts.outOff, outTo = lts.outTo, outLbl = lts.outLbl;
        for (int i = 0; i < closSz; i++) {
            int q1 = wk.tmpA[i];
            int b = outOff[q1], e = outOff[q1 + 1];
            for (int k = b; k < e; k++) {
                if (outLbl[k] != actId) continue;
                wk.stateSet.add(outTo[k]);
            }
        }
        int midSz = wk.stateSet.size;
        if (midSz == 0) return new QSetRef(-1, 0, 0L);

        wk.ensureTmpB(midSz);
        System.arraycopy(wk.stateSet.list, 0, wk.tmpB, 0, midSz);

        tauClosureFromSeedList(lts, wk, wk.tmpB, midSz);
        return makeQSetRefSortedFromStateSet(wk);
    }

    private static final class DiffFResult {
        int[] F;
        int Flen;

        static DiffFResult empty() {
            DiffFResult r = new DiffFResult();
            r.F = null;
            r.Flen = 0;
            return r;
        }
    }

    private static DiffFResult diffF(LTS lts, CEWorkspace wk, int p, QSetRef qset) {
        final int[] outOff = lts.outOff, outLbl = lts.outLbl;

        wk.enabledLbl.reset();
        int bP = outOff[p], eP = outOff[p + 1];
        for (int i = bP; i < eP; i++) {
            int a = outLbl[i];
            if (a == TAU_ID) continue;
            wk.enabledLbl.add(a);
        }
        if (wk.enabledLbl.size == 0) return DiffFResult.empty();

        int[] F = Arrays.copyOf(wk.enabledLbl.list, wk.enabledLbl.size);
        Arrays.sort(F);
        int Flen = F.length;

        if (qset.len == 0) {
            DiffFResult r = new DiffFResult();
            r.F = F;
            r.Flen = Flen;
            return r;
        }

        wk.ensureTmpA(1);
        for (int qi = 0; qi < qset.len; qi++) {
            int q = wk.arena.data[qset.off + qi];

            wk.tmpA[0] = q;
            int reachSz = tauClosureFromSeedList(lts, wk, wk.tmpA, 1);

            wk.weakLbl.reset();
            for (int i = 0; i < reachSz; i++) {
                int q1 = wk.stateSet.list[i];
                int b = outOff[q1], e = outOff[q1 + 1];
                for (int k = b; k < e; k++) {
                    int a = outLbl[k];
                    if (a == TAU_ID) continue;
                    if (wk.enabledLbl.contains(a)) wk.weakLbl.add(a);
                }
            }

            boolean hasMissing = false;
            for (int i = 0; i < Flen; i++) {
                int a = F[i];
                if (!wk.weakLbl.contains(a)) {
                    hasMissing = true;
                    break;
                }
            }
            if (!hasMissing) return DiffFResult.empty();
        }

        DiffFResult r = new DiffFResult();
        r.F = F;
        r.Flen = Flen;
        return r;
    }

    private static OneSideResult oneSide(LTS lts,
                                         int originP, int originQ,
                                         int labelUniverse,
                                         int nodeLimit) {
        int n = lts.n;
        if (originP < 0 || originP >= n || originQ < 0 || originQ >= n)
            throw new IllegalArgumentException("State out of range.");

        CEWorkspace wk = new CEWorkspace(n, labelUniverse);

        wk.ensureTmpA(1);
        wk.tmpA[0] = originQ;
        tauClosureFromSeedList(lts, wk, wk.tmpA, 1);
        QSetRef q0 = makeQSetRefSortedFromStateSet(wk);

        NodeStore ns = new NodeStore();
        VisitedMap vis = new VisitedMap(1024);
        boolean[] isNew = new boolean[1];

        int root = vis.getOrAdd(originP, q0, wk.arena, ns, -1, -1, 0, isNew);

        Deque<Integer> queue = new ArrayDeque<>();
        queue.addLast(root);

        int expanded = 0;

        while (!queue.isEmpty()) {
            int id = queue.removeFirst();

            expanded++;
            if (nodeLimit > 0 && expanded > nodeLimit) {
                return OneSideResult.NodeLimit();
            }

            int p = ns.p[id];
            QSetRef qset = new QSetRef(ns.qOff[id], ns.qLen[id], ns.qHash[id]);

            DiffFResult df = diffF(lts, wk, p, qset);
            if (df.Flen > 0) {
                int plen = ns.depth[id];
                int[] path = new int[plen];
                int cur = id;
                for (int k = plen - 1; k >= 0; k--) {
                    path[k] = ns.parentAct[cur];
                    cur = ns.parent[cur];
                }
                return OneSideResult.CE(new Counterexample(originP, originQ, p, path, plen, df.F, df.Flen));
            }

            int b = lts.outOff[p], e = lts.outOff[p + 1];
            for (int i = b; i < e; i++) {
                int a = lts.outLbl[i];
                int p2 = lts.outTo[i];

                QSetRef q2 = weakPost(lts, wk, qset, a);

                int dep2 = ns.depth[id] + 1;
                int nid = vis.getOrAdd(p2, q2, wk.arena, ns, id, a, dep2, isNew);
                if (isNew[0]) queue.addLast(nid);
            }
        }

        return OneSideResult.Exhausted();
    }

    public static BrCEResult brce(LTS lts,
                                  int[] block,
                                  int x, int y,
                                  int labelUniverse,
                                  int nodeLimit) {
        if (block[x] == block[y]) return BrCEResult.True();

        OneSideResult r1 = oneSide(lts, x, y, labelUniverse, nodeLimit);
        OneSideResult r2 = oneSide(lts, y, x, labelUniverse, nodeLimit);

        if (r1.kind == OneSideKind.COUNTEREXAMPLE && r2.kind == OneSideKind.COUNTEREXAMPLE) {
            return (r1.ce.pathLen <= r2.ce.pathLen) ? BrCEResult.CE(r1.ce) : BrCEResult.CE(r2.ce);
        }
        if (r1.kind == OneSideKind.COUNTEREXAMPLE) return BrCEResult.CE(r1.ce);
        if (r2.kind == OneSideKind.COUNTEREXAMPLE) return BrCEResult.CE(r2.ce);

        if (r1.kind == OneSideKind.NODE_LIMIT || r2.kind == OneSideKind.NODE_LIMIT) {
            return BrCEResult.BotNodeLimit();
        }

        return BrCEResult.BotSearchExhausted();
    }

    // ============================================================
    // GenV helpers
    // ============================================================

    private static String joinWithColon(Set<String> V) {
        if (V.isEmpty()) return "";
        String[] arr = V.toArray(new String[0]);
        Arrays.sort(arr);
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < arr.length; i++) {
            if (i > 0) sb.append(':');
            sb.append(arr[i]);
        }
        return sb.toString();
    }

    private static Set<String> parseVertexSetToSet(String vertexSetArg) {
        Set<String> V = new HashSet<>();
        if (vertexSetArg == null) return V;
        String arg = trim(vertexSetArg);
        if (arg.isEmpty()) return V;

        // IMPORTANT: parse initial V by ":" only
        String[] parts = arg.split(":");
        for (String p : parts) {
            String a = normalizeActionText(p);
            if (!a.isEmpty()) V.add(a);
        }
        return V;
    }

    private static String formatStringSet(Set<String> set) {
        if (set == null || set.isEmpty()) return "{}";
        String[] arr = set.toArray(new String[0]);
        Arrays.sort(arr);
        StringBuilder sb = new StringBuilder();
        sb.append('{');
        for (int i = 0; i < arr.length; i++) {
            if (i > 0) sb.append(':');
            sb.append(arr[i]);
        }
        sb.append('}');
        return sb.toString();
    }

    private static String[] labelIdsToTexts(LabelInterner interner, int[] ids, int len) {
        String[] a = new String[len];
        for (int i = 0; i < len; i++) {
            String t = interner.getText(ids[i]);
            if (t == null) t = "#" + ids[i];
            a[i] = normalizeActionText(t);
        }
        return a;
    }

    private static String formatTrace(LabelInterner interner, int[] pathActs, int len) {
        if (len == 0) return "ε";
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < len; i++) {
            String t = interner.getText(pathActs[i]);
            if (t == null) t = "#" + idsafe(pathActs[i]);
            if (i > 0) sb.append(' ');
            sb.append(t);
        }
        return sb.toString();
    }

    private static String idsafe(int id) {
        return String.valueOf(id);
    }

    private static String formatSet(LabelInterner interner, int[] labels, int len) {
        StringBuilder sb = new StringBuilder();
        sb.append('{');
        for (int i = 0; i < len; i++) {
            String t = interner.getText(labels[i]);
            if (t == null) t = "#" + idsafe(labels[i]);
            if (i > 0) sb.append(',');
            sb.append(t);
        }
        sb.append('}');
        return sb.toString();
    }

    private static void printGenVRoundCE(int round, Counterexample ce, LabelInterner interner) {
        String s = formatTrace(interner, ce.pathActs, ce.pathLen);
        String F = formatSet(interner, ce.F, ce.Flen);
        int ceLen = ce.pathLen + 1;
        System.out.printf("[GenV round %d] (s,F)=(%s,%s) [pathLen=%d ceLen=%d]%n",
                round, s, F, ce.pathLen, ceLen);
        System.out.flush();
    }

    private static void printGenVRoundTrue(int round) {
        System.out.printf("[GenV round %d] TRUE%n", round);
        System.out.flush();
    }

    private static void printGenVRoundBotSearchExhausted(int round) {
        System.out.printf("[GenV round %d] BOT_SEARCH_EXHAUSTED%n", round);
        System.out.flush();
    }

    private static void printGenVRoundBotNodeLimit(int round) {
        System.out.printf("[GenV round %d] BOT_NODE_LIMIT%n", round);
        System.out.flush();
    }

    private static void printGenVRoundUpdate(int round, Set<String> V) {
        System.out.printf("[GenV round %d] update V=%s%n", round, formatStringSet(V));
        System.out.flush();
    }

    // ============================================================
    // GenV result
    // ============================================================

    private static final class GenVResult {
        final Set<String> V;
        final String status;
        final int firstCeLen;
        final int updateCount;
        final int trueRound;
        final int roundsExecuted;
        final long totalNs;
        final boolean finalSameBlock;
        final int finalBlockX;
        final int finalBlockY;

        GenVResult(Set<String> V,
                   String status,
                   int firstCeLen,
                   int updateCount,
                   int trueRound,
                   int roundsExecuted,
                   long totalNs,
                   boolean finalSameBlock,
                   int finalBlockX,
                   int finalBlockY) {
            this.V = V;
            this.status = status;
            this.firstCeLen = firstCeLen;
            this.updateCount = updateCount;
            this.trueRound = trueRound;
            this.roundsExecuted = roundsExecuted;
            this.totalNs = totalNs;
            this.finalSameBlock = finalSameBlock;
            this.finalBlockX = finalBlockX;
            this.finalBlockY = finalBlockY;
        }

        double totalMs() {
            return totalNs / 1_000_000.0;
        }
    }

    // ============================================================
    // GenV
    // ============================================================

    public static GenVResult genV(String autPath,
                                  String initialVertexSetArg,
                                  String phiText,
                                  int x, int y,
                                  int maxRounds,
                                  int brceNodeLimit,
                                  boolean printCEEachRound) throws IOException {
        final long t0 = System.nanoTime();

        IRChecker checker = new ModalFormulaIR(phiText);
        Set<String> V = parseVertexSetToSet(initialVertexSetArg);

        int rounds = 0;
        int firstCeLen = -1;
        int updateCount = 0;
        int trueRound = -1;

        int lastBlockX = -1;
        int lastBlockY = -1;
        boolean lastSameBlock = false;

        while (true) {
            if (maxRounds > 0 && rounds >= maxRounds) {
                long totalNs = System.nanoTime() - t0;
                if (firstCeLen < 0) firstCeLen = 0;
                return new GenVResult(V, "MAX_ROUNDS", firstCeLen, updateCount, trueRound, rounds, totalNs,
                        lastSameBlock, lastBlockX, lastBlockY);
            }

            rounds++;

            String vertexSetArg = joinWithColon(V);
            AutLoader.Loaded loaded = AutLoader.loadStrict(autPath, vertexSetArg);

            ReduceResult rr = reduce(loaded.lts);
            int[] Block = rr.pi;

            lastBlockX = Block[x];
            lastBlockY = Block[y];
            lastSameBlock = (lastBlockX == lastBlockY);

            int labelUniverse = Math.max(16, loaded.interner.maxId() + 1);
            BrCEResult r = brce(loaded.lts, Block, x, y, labelUniverse, brceNodeLimit);

            if (r.kind == BrCEKind.TRUE) {
                if (firstCeLen < 0) firstCeLen = 0;
                trueRound = rounds;
                printGenVRoundTrue(rounds);
                long totalNs = System.nanoTime() - t0;
                return new GenVResult(V, "TRUE", firstCeLen, updateCount, trueRound, rounds, totalNs,
                        lastSameBlock, lastBlockX, lastBlockY);
            }

            if (r.kind == BrCEKind.BOT_SEARCH_EXHAUSTED) {
                if (firstCeLen < 0) firstCeLen = 0;
                printGenVRoundBotSearchExhausted(rounds);
                long totalNs = System.nanoTime() - t0;
                return new GenVResult(V, "BOT_SEARCH_EXHAUSTED", firstCeLen, updateCount, trueRound, rounds, totalNs,
                        lastSameBlock, lastBlockX, lastBlockY);
            }

            if (r.kind == BrCEKind.BOT_NODE_LIMIT) {
                if (firstCeLen < 0) firstCeLen = 0;
                printGenVRoundBotNodeLimit(rounds);
                long totalNs = System.nanoTime() - t0;
                return new GenVResult(V, "BOT_NODE_LIMIT", firstCeLen, updateCount, trueRound, rounds, totalNs,
                        lastSameBlock, lastBlockX, lastBlockY);
            }

            Counterexample ce = r.ce;

            if (firstCeLen < 0) {
                firstCeLen = ce.pathLen + 1;
            }

            if (printCEEachRound) {
                printGenVRoundCE(rounds, ce, loaded.interner);
            }

            String[] Ftxt = labelIdsToTexts(loaded.interner, ce.F, ce.Flen);

            if (checker.IR(phiText, Ftxt, Ftxt.length)) {
                for (String a : Ftxt) V.add(a);
                updateCount++;
                printGenVRoundUpdate(rounds, V);
                continue;
            }

            V.add(Ftxt[0]);
            updateCount++;
            printGenVRoundUpdate(rounds, V);
        }
    }

    // ============================================================
    // main
    // ============================================================

    public static void main(String[] args) throws Exception {
        if (args.length < 1) {
            System.out.println("Usage:");
            System.out.println("  java BranchingBisimAutReducer <inputFile> [vertexSet]");
            System.out.println("  java BranchingBisimAutReducer <inputFile> [vertexSet] --genV x y");
            System.out.println("  java BranchingBisimAutReducer <inputFile> [vertexSet] --genV \"phiText\" x y");
            return;
        }

        int genIdx = findFlagIndex(args, "--genV");

        if (genIdx >= 0) {
            String inputFile = args[0];
            String initialVertexSetArg = (genIdx >= 2) ? args[1] : "";

            int remain = args.length - (genIdx + 1);
            String phiText = "";
            int x, y;

            if (remain == 2) {
                x = Integer.parseInt(args[genIdx + 1]);
                y = Integer.parseInt(args[genIdx + 2]);
            } else if (remain >= 3) {
                phiText = args[genIdx + 1];
                x = Integer.parseInt(args[genIdx + 2]);
                y = Integer.parseInt(args[genIdx + 3]);
            } else {
                System.out.println("GenV usage:");
                System.out.println("  java BranchingBisimAutReducer <inputFile> [vertexSet] --genV x y");
                System.out.println("  java BranchingBisimAutReducer <inputFile> [vertexSet] --genV \"phiText\" x y");
                System.out.println("Actual args(" + args.length + "): " + Arrays.toString(args));
                throw new IllegalArgumentException("GenV missing parameters after --genV");
            }

            GenVResult g = genV(inputFile, initialVertexSetArg, phiText, x, y, 200, 2_000_000, true);
            int itToTrue = "TRUE".equals(g.status) ? g.updateCount : -1;

            System.out.printf(
                    "[GenV stats] status=%s total_time_ms=%.3f first_ce_len=%d it_to_true=%d true_round=%d update_count=%d rounds_executed=%d final_same_block=%s final_block_x=%d final_block_y=%d%n",
                    g.status, g.totalMs(), g.firstCeLen, itToTrue, g.trueRound, g.updateCount, g.roundsExecuted,
                    String.valueOf(g.finalSameBlock), g.finalBlockX, g.finalBlockY
            );
            System.out.println("[GenV done] V = " + formatStringSet(g.V));
            return;
        }

        String inputFile = args[0];
        String vertexSetArg = (args.length >= 2) ? args[1] : "";

        AutLoader.Loaded loaded = AutLoader.loadStrict(inputFile, vertexSetArg);
        ReduceResult rr = reduce(loaded.lts);

        int blocks = blocksOf(rr.pi);
        double vMs = loaded.vProcessNs / 1_000_000.0;
        double bisimMs = rr.bisimNs / 1_000_000.0;

        System.out.println("Done: states=" + loaded.lts.n
                + ", transitions(orig)=" + loaded.header.m
                + ", transitions(kept)=" + loaded.keptM
                + ", transitions(droppedByV)=" + loaded.droppedM
                + ", blocks=" + blocks
                + ", iterations=" + rr.iterations
                + String.format(", V_time_ms=%.3f", vMs)
                + String.format(", bisim_time_ms=%.3f", bisimMs)
        );
    }
}