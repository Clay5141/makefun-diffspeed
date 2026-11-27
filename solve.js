// diffspeed: a fast, exact reimplementation of makefun-diff 1.0.0's patch.
//
// Written from the rule as the kit states it (RULES.txt, and the header of the
// house baseline's index.js): lines cut after every "\n", longest common prefix
// then suffix, Myers's greedy search keeping on each diagonal the path furthest
// into the old text with the deletion winning a tie, no edge pruning, snakes
// followed to their end, and hunks of up to 3 kept lines around each change run
// with runs at most 6 kept lines apart sharing a hunk. The speed comes from
// hashing each distinct line to a small integer once, driving Myers over
// integer arrays, and keeping the search history in typed arrays instead of
// linked path objects. No baseline code is copied here.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

/** Split a text into lines (each keeping its "\n", the last one without when the
 *  text does not end in one) and map every distinct line to a small integer id
 *  shared by both texts, so line equality is one integer compare. */
function tokenize(text, table) {
  const lines = [];
  const ids = [];
  let start = 0;
  const len = text.length;
  while (start < len) {
    const nl = text.indexOf('\n', start);
    const end = nl < 0 ? len : nl + 1;
    const line = text.slice(start, end);
    lines.push(line);
    let id = table.get(line);
    if (id === undefined) {
      id = table.size;
      table.set(line, id);
    }
    ids.push(id);
    start = end;
  }
  return { ids: Int32Array.from(ids), lines };
}

/** The edit script of two line-id slices as runs [kind, count] in order, kind 0
 *  keep, 1 delete, 2 insert. X is old lines consumed; k = X - Y is the diagonal.
 *  For each d the furthest X per diagonal is kept in padded scratch arrays (a
 *  -1 sentinel past each end, so the edge candidates need no index guards),
 *  and the whole search history lives in one flat triangular Int32Array of X
 *  values, grown by doubling from a 4096-deep start so the practice-sized
 *  searches never copy it; the final path is then walked back from the first
 *  (d, k) that reaches both ends, which is exactly the search the rule
 *  describes. The step kind at each (d, k) is not stored: the rule takes the
 *  candidate whose pre-snake X is furthest into the old text, the deletion on
 *  a tie, so the walk back recomputes both candidates from the stored X
 *  values and takes the further valid one, which is the same choice. */
function editRuns(a, b, n, m) {
  const maxD = n + m;
  let capD = 4096;
  let capN = (capD + 1) * (capD + 2) / 2;
  let histV = new Int32Array(capN);
  const grow = (needD) => {
    while (capD < needD) capD *= 2;
    const newN = (capD + 1) * (capD + 2) / 2;
    if (newN === capN) return;
    const nv = new Int32Array(newN);
    nv.set(histV);
    histV = nv;
    capN = newN;
  };
  let prevPad = new Int32Array(maxD + 3).fill(-1);
  let curPad = new Int32Array(maxD + 3).fill(-1);
  let x = 0;
  let y = 0;
  while (x < n && y < m && a[x] === b[y]) {
    x++;
    y++;
  }
  prevPad[1] = x;
  histV[0] = x;
  let foundD = 0;
  let foundK = 0;
  if (x < n || y < m) {
    foundD = -1;
    for (let d = 1; d <= maxD; d++) {
      if (d > capD) grow(d);
      const base = (d * (d + 1)) / 2;
      let done = false;
      let k = -d;
      for (let i = 0; i <= d; i++, k += 2) {
        const remX = prevPad[i];
        const addX = prevPad[i + 1];
        const canRem = (remX >>> 0) < n;
        const canAdd = (addX >>> 0) < m + k + 1;
        if (!canRem && !canAdd) {
          curPad[i + 1] = -1;
          continue;
        }
        const byDel = canRem ? remX : -2;
        const byIns = canAdd ? addX - 1 : -2;
        let nx;
        let ny;
        if (byDel >= byIns) {
          nx = remX + 1;
          ny = remX + 1 - k;
        } else {
          nx = addX;
          ny = addX - k;
        }
        while (nx < n && ny < m && a[nx] === b[ny]) {
          nx++;
          ny++;
        }
        curPad[i + 1] = nx;
        histV[base + i] = nx;
        if (nx >= n && ny >= m) {
          foundD = d;
          foundK = k;
          done = true;
          break;
        }
      }
      if (done) break;
      const tmp = prevPad;
      prevPad = curPad;
      curPad = tmp;
    }
    if (foundD < 0) throw new Error('diffspeed: the search ended without reaching both ends');
  }
  const off = (dd) => (dd * (dd + 1)) / 2;
  const rev = [];
  let d = foundD;
  let k = foundK;
  while (d > 0) {
    const i = (k + d) / 2;
    const remX = i > 0 ? histV[off(d - 1) + i - 1] : -1;
    const addX = i < d ? histV[off(d - 1) + i] : -1;
    // The step the search took: the candidate further into the old text, the
    // deletion when both reach one point. A candidate counts only when the
    // search could take it: a deletion needs an old line left, an insertion
    // needs a new line left on its diagonal.
    const delPre = remX >= 0 && remX < n ? remX + 1 : -1;
    const insPre = addX >= 0 && addX - (k + 1) < m ? addX : -1;
    const isDel = delPre >= insPre;
    const editX = isDel ? delPre : insPre;
    const snake = histV[off(d) + i] - editX;
    if (snake > 0) rev.push([0, snake]);
    rev.push([isDel ? 1 : 2, 1]);
    d--;
    k = isDel ? k - 1 : k + 1;
  }
  if (histV[0] > 0) rev.push([0, histV[0]]);
  rev.reverse();
  const runs = [];
  for (const r of rev) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last[0] === r[0]) last[1] += r[1];
    else runs.push([r[0], r[1]]);
  }
  return runs;
}

/** makefun-diff 1.0.0's patch of input { old, new }, as one string. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('diffspeed: the input is { old, new }, two strings');
  }
  const table = new Map();
  const ta = tokenize(input.old, table);
  const tb = tokenize(input.new, table);
  const a = ta.ids;
  const b = tb.ids;
  const aLines = ta.lines;
  const bLines = tb.lines;
  const n = a.length;
  const m = b.length;
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const last = runs[runs.length - 1];
    if (last !== undefined && last[0] === kind) last[1] += count;
    else runs.push([kind, count]);
  };
  if (prefix > 0) pushRun(0, prefix);
  const mid = editRuns(a.subarray(prefix, n - suffix), b.subarray(prefix, m - suffix), n - prefix - suffix, m - prefix - suffix);
  for (const r of mid) pushRun(r[0], r[1]);
  if (suffix > 0) pushRun(0, suffix);
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r[0] === 0) {
      o += r[1];
      p += r[1];
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r[0] === 1) {
      c.dels += r[1];
      o += r[1];
      deleted += r[1];
    } else {
      c.ins += r[1];
      p += r[1];
      inserted += r[1];
    }
  }
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const written = (op, line) => (line.endsWith('\n') ? op + line : op + line + '\n%\n');
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', aLines[at]));
      for (let j = 0; j < c.dels; j++) out.push(written('-', aLines[c.o + j]));
      for (let j = 0; j < c.ins; j++) out.push(written('+', bLines[c.p + j]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', aLines[at]));
  }
  return out.join('');
}
