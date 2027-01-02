/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.ReadingOrder
public import TauCeti.Combinatorics.Young.Schensted.WordShape
public import TauCeti.Combinatorics.Young.SkewTableau.Restrict

/-!
# The Knuth reading word of a skew tableau

The **Knuth reading word** of a semistandard tableau of skew shape `outer / inner` reads its rows
from the bottom row up, each from left to right. It is the word meant when a skew tableau is said to
be Knuth equivalent to a word or to another tableau. The word
`TauCeti.SkewSemistandardYoungTableau.readingWord`, on which the ballot condition of the
Littlewood--Richardson rule is imposed, reads the rows from the top row down, each from right to
left. Each of the two words is the reverse of the other
(`TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_eq_reverse_readingWord`).

For example, the tableau of shape `(4, 4, 3) / (2)` with rows `1 2`, `3 5 6 8` and `4 7 9` has the
Knuth reading word `4 7 9 3 5 6 8 1 2`.

The letters of the word are the entries of the tableau, with multiplicity
(`TauCeti.SkewSemistandardYoungTableau.coe_knuthReadingWord`), so the words of two tableaux are
rearrangements of each other exactly when the tableaux have the same content
(`TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_perm_iff`), and a tableau of a given skew
shape is determined by its word
(`TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_injective`). The word is that of the list of
rows of the tableau, in the sense of `List.rowsKnuthReadingWord`
(`TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_eq_rowsKnuthReadingWord`).

The word of a row (`TauCeti.SkewSemistandardYoungTableau.rowKnuthReadingWord`) can be split into
segments of the row (`TauCeti.SkewSemistandardYoungTableau.rowSegment`), and the word of the tableau
can be split at a row
(`TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_eq_append`). The word lists the entries
along the cells of the shape in reading order, `YoungDiagram.skewReadingCells`
(`TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_eq_map_skewReadingCells`).

The word of the restriction of a tableau to an interval of letters is obtained by deleting the other
letters (`TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_restrict`), which is compatible with
Knuth equivalence (`List.KnuthEquiv.filter`). The word of each row restricts in the same way
(`TauCeti.SkewSemistandardYoungTableau.rowKnuthReadingWord_restrict`).

For a tableau of straight shape, the insertion tableau of the word has the rows of the tableau
(`TauCeti.SkewSemistandardYoungTableau.robinsonSchensted_knuthReadingWord_fst`). So two tableaux of
straight shape whose words are Knuth equivalent are equal, their shapes included
(`TauCeti.SkewSemistandardYoungTableau.knuthEquiv_knuthReadingWord_iff_eq`).

## Main definitions

* `TauCeti.SkewSemistandardYoungTableau.rowSegment`: the entries of a row in an interval of
  columns.
* `TauCeti.SkewSemistandardYoungTableau.rowKnuthReadingWord`: the entries of a row, read from left
  to right.
* `TauCeti.SkewSemistandardYoungTableau.knuthReadingWord`: the Knuth reading word of a skew
  semistandard tableau.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 2.1.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1, Definition A1.1.5.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The word is
  `EnumerativeCombinatorics.SkewFilling.readingWord` in `EnumerativeCombinatorics/Definitions.lean`,
  there for a filling of any finite set of cells;
  `TauCeti.SkewSemistandardYoungTableau.knuthReadingWord_restrict` is
  `EnumerativeCombinatorics.readingWord_restrictEntries` in
  `EnumerativeCombinatorics/YoungTableau/Evacuation/PermSharp.lean`;
  `TauCeti.SkewSemistandardYoungTableau.knuthEquiv_knuthReadingWord_iff_eq` is
  `EnumerativeCombinatorics.SkewFilling.eq_of_isStraight_of_knuthEquiv` in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/OfRows.lean`, there for distinct entries; and
  `SemistandardYoungTableau.knuthReadingWord_symm_botEquiv` is
  `EnumerativeCombinatorics.SkewFilling.readingWord_ofSSYT` in
  `EnumerativeCombinatorics/YoungTableau/Knuth/KnuthReadingWord.lean`.
-/

public section

namespace TauCeti.SkewSemistandardYoungTableau

open List

variable {inner outer : YoungDiagram}

/-! ### Words of rows -/

/-- The entries in the columns `m ≤ j < n` of row `i`, read from left to right. -/
def rowSegment (T : SkewSemistandardYoungTableau inner outer) (i m n : ℕ) : List ℕ :=
  (Ico m n).map (T i)

/-- Unfolds `TauCeti.SkewSemistandardYoungTableau.rowSegment`. -/
theorem rowSegment_def (T : SkewSemistandardYoungTableau inner outer) (i m n : ℕ) :
    T.rowSegment i m n = (Ico m n).map (T i) := (rfl)

/-- A segment without columns is empty. -/
@[simp]
theorem rowSegment_self (T : SkewSemistandardYoungTableau inner outer) (i m : ℕ) :
    T.rowSegment i m m = [] := by
  simp [rowSegment_def]

/-- A segment is empty exactly when it has no columns. -/
@[simp]
theorem rowSegment_eq_nil_iff (T : SkewSemistandardYoungTableau inner outer) {i m n : ℕ} :
    T.rowSegment i m n = [] ↔ n ≤ m := by
  simp [rowSegment_def]

/-- A segment has one letter for each of its columns. -/
@[simp]
theorem length_rowSegment (T : SkewSemistandardYoungTableau inner outer) (i m n : ℕ) :
    (T.rowSegment i m n).length = n - m := by
  simp [rowSegment_def]

/-- The letters of a segment are the entries of its columns, in order. -/
@[simp]
theorem getElem_rowSegment (T : SkewSemistandardYoungTableau inner outer) {i m n k : ℕ}
    (hk : k < (T.rowSegment i m n).length) : (T.rowSegment i m n)[k] = T i (m + k) := by
  simp [rowSegment_def, Ico]

/-- The letters of a segment are the entries in its columns. -/
@[simp]
theorem mem_rowSegment (T : SkewSemistandardYoungTableau inner outer) {i m n k : ℕ} :
    k ∈ T.rowSegment i m n ↔ ∃ j, (m ≤ j ∧ j < n) ∧ T i j = k := by
  simp [rowSegment_def]

/-- Two consecutive segments of a row form a segment. -/
theorem rowSegment_append (T : SkewSemistandardYoungTableau inner outer) {i m n k : ℕ}
    (hmn : m ≤ n) (hnk : n ≤ k) :
    T.rowSegment i m n ++ T.rowSegment i n k = T.rowSegment i m k := by
  simp only [rowSegment_def, ← map_append, Ico.append_consecutive hmn hnk]

/-- A segment, split at the entry in one of its columns. -/
theorem rowSegment_eq_append_cons (T : SkewSemistandardYoungTableau inner outer) {i m j k : ℕ}
    (hmj : m ≤ j) (hjk : j < k) :
    T.rowSegment i m k = T.rowSegment i m j ++ T i j :: T.rowSegment i (j + 1) k := by
  rw [← T.rowSegment_append hmj hjk.le]
  simp only [rowSegment_def, Ico.eq_cons hjk, map_cons]

/-- A segment that ends in the outer diagram is weakly increasing. -/
theorem sortedLE_rowSegment (T : SkewSemistandardYoungTableau inner outer) {i m n : ℕ}
    (hn : n ≤ outer.rowLen i) : (T.rowSegment i m n).SortedLE := by
  rw [rowSegment_def, sortedLE_iff_pairwise, pairwise_map]
  refine (Ico.pairwise_lt m n).imp_of_mem fun _ hk hjk => T.row_weak hjk ?_
  exact YoungDiagram.mem_iff_lt_rowLen.mpr ((Ico.mem.mp hk).2.trans_le hn)

/-- Segments of rows of two skew tableaux in the same columns are compared column by column. -/
theorem forall₂_rowSegment_iff {inner' outer' : YoungDiagram} {R : ℕ → ℕ → Prop}
    (T : SkewSemistandardYoungTableau inner outer)
    (T' : SkewSemistandardYoungTableau inner' outer') {i i' m n : ℕ} :
    Forall₂ R (T.rowSegment i m n) (T'.rowSegment i' m n) ↔
      ∀ j, m ≤ j → j < n → R (T i j) (T' i' j) := by
  simp [rowSegment_def, forall₂_map_left_iff, forall₂_map_right_iff, forall₂_same]

/-- The entries of row `i` of a skew tableau, read from left to right. -/
def rowKnuthReadingWord (T : SkewSemistandardYoungTableau inner outer) (i : ℕ) : List ℕ :=
  T.rowSegment i (inner.rowLen i) (outer.rowLen i)

/-- Unfolds `TauCeti.SkewSemistandardYoungTableau.rowKnuthReadingWord`. -/
theorem rowKnuthReadingWord_def (T : SkewSemistandardYoungTableau inner outer) (i : ℕ) :
    T.rowKnuthReadingWord i = T.rowSegment i (inner.rowLen i) (outer.rowLen i) := (rfl)

/-- The word of a row has one letter for each cell of the skew shape in the row. -/
@[simp]
theorem length_rowKnuthReadingWord (T : SkewSemistandardYoungTableau inner outer) (i : ℕ) :
    (T.rowKnuthReadingWord i).length = outer.rowLen i - inner.rowLen i := by
  simp [rowKnuthReadingWord_def]

/-- The letters of the word of a row are the entries of the row, in order. -/
@[simp]
theorem getElem_rowKnuthReadingWord (T : SkewSemistandardYoungTableau inner outer) {i k : ℕ}
    (hk : k < (T.rowKnuthReadingWord i).length) :
    (T.rowKnuthReadingWord i)[k] = T i (inner.rowLen i + k) := by
  simp [rowKnuthReadingWord_def]

/-- The letters of the word of a row are the entries of the row, in order, and both are `0` beyond
the end of the row. -/
@[simp]
theorem getD_getElem?_rowKnuthReadingWord (T : SkewSemistandardYoungTableau inner outer)
    (i k : ℕ) : (T.rowKnuthReadingWord i)[k]?.getD 0 = T i (inner.rowLen i + k) := by
  obtain hk | hk := lt_or_ge k (T.rowKnuthReadingWord i).length
  · rw [getElem?_eq_getElem hk, Option.getD_some, getElem_rowKnuthReadingWord]
  · rw [getElem?_eq_none hk, Option.getD_none, T.zeros]
    rw [length_rowKnuthReadingWord] at hk
    rw [YoungDiagram.mem_iff_lt_rowLen]
    omega

/-- The letters of the word of a row are the entries of that row of the skew shape. -/
@[simp]
theorem mem_rowKnuthReadingWord (T : SkewSemistandardYoungTableau inner outer) {i k : ℕ} :
    k ∈ T.rowKnuthReadingWord i ↔ ∃ j, (i, j) ∉ inner ∧ (i, j) ∈ outer ∧ T i j = k := by
  simp [rowKnuthReadingWord_def, YoungDiagram.mem_iff_lt_rowLen, and_assoc]

/-- A row read from left to right is the reverse of the row read from right to left. -/
@[simp]
theorem reverse_rowKnuthReadingWord (T : SkewSemistandardYoungTableau inner outer) (i : ℕ) :
    (T.rowKnuthReadingWord i).reverse = T.rowReadingWord i := by
  rw [rowKnuthReadingWord_def, rowSegment_def, rowReadingWord_def, Ico]

/-- A row read from right to left is the reverse of the row read from left to right. -/
@[simp]
theorem reverse_rowReadingWord (T : SkewSemistandardYoungTableau inner outer) (i : ℕ) :
    (T.rowReadingWord i).reverse = T.rowKnuthReadingWord i := by
  rw [← reverse_rowKnuthReadingWord, reverse_reverse]

/-- The word of a row contains each letter as often as the row does. -/
@[simp]
theorem count_rowKnuthReadingWord (T : SkewSemistandardYoungTableau inner outer) (i k : ℕ) :
    (T.rowKnuthReadingWord i).count k = T.rowCount i k := by
  rw [← count_reverse, reverse_rowKnuthReadingWord, count_rowReadingWord]

/-- The word of a row is weakly increasing. -/
theorem sortedLE_rowKnuthReadingWord (T : SkewSemistandardYoungTableau inner outer) (i : ℕ) :
    (T.rowKnuthReadingWord i).SortedLE := by
  rw [rowKnuthReadingWord_def]
  exact T.sortedLE_rowSegment le_rfl

/-! ### The word of a tableau -/

/-- The **Knuth reading word** of a skew semistandard tableau: its rows from the bottom row up, each
from left to right. -/
def knuthReadingWord (T : SkewSemistandardYoungTableau inner outer) : List ℕ :=
  (range (outer.colLen 0)).reverse.flatMap T.rowKnuthReadingWord

/-- Unfolds `TauCeti.SkewSemistandardYoungTableau.knuthReadingWord`. -/
theorem knuthReadingWord_def (T : SkewSemistandardYoungTableau inner outer) :
    T.knuthReadingWord = (range (outer.colLen 0)).reverse.flatMap T.rowKnuthReadingWord := (rfl)

/-- **The two reading words of a skew tableau are the reverses of each other**: the Knuth reading
word is the Littlewood--Richardson reading word read backwards. -/
theorem knuthReadingWord_eq_reverse_readingWord (T : SkewSemistandardYoungTableau inner outer) :
    T.knuthReadingWord = T.readingWord.reverse := by
  simp [knuthReadingWord_def, readingWord_def, reverse_flatMap, Function.comp_def]

/-- The Knuth reading word read backwards is the Littlewood--Richardson reading word. -/
@[simp]
theorem reverse_knuthReadingWord (T : SkewSemistandardYoungTableau inner outer) :
    T.knuthReadingWord.reverse = T.readingWord := by
  rw [knuthReadingWord_eq_reverse_readingWord, reverse_reverse]

/-- The Knuth reading word may be read starting from any row weakly below the last row of the outer
diagram, since the rows in between are empty. -/
theorem flatMap_reverse_range_eq_knuthReadingWord (T : SkewSemistandardYoungTableau inner outer)
    {n : ℕ} (hn : outer.colLen 0 ≤ n) :
    (range n).reverse.flatMap T.rowKnuthReadingWord = T.knuthReadingWord := by
  rw [knuthReadingWord_eq_reverse_readingWord, ← T.flatMap_range_rowReadingWord hn]
  simp [reverse_flatMap, Function.comp_def]

/-- The Knuth reading word of a skew tableau whose outer diagram has at most one row is the word of
that row. -/
theorem knuthReadingWord_eq_rowKnuthReadingWord_zero
    (T : SkewSemistandardYoungTableau inner outer) (h : outer.colLen 0 ≤ 1) :
    T.knuthReadingWord = T.rowKnuthReadingWord 0 := by
  simp [← T.flatMap_reverse_range_eq_knuthReadingWord h]

/-- The Knuth reading word, split at row `i`: the rows below row `i`, row `i`, and the rows above
it. The rows from `n` on are empty. -/
theorem knuthReadingWord_eq_append (T : SkewSemistandardYoungTableau inner outer) (i : ℕ) {n : ℕ}
    (hn : outer.colLen 0 ≤ n) :
    T.knuthReadingWord = (Ico (i + 1) n).reverse.flatMap T.rowKnuthReadingWord ++
      T.rowKnuthReadingWord i ++ (range i).reverse.flatMap T.rowKnuthReadingWord := by
  -- Rows from `n` on are empty, so `n` may be replaced by a number greater than `i`.
  have hi : i < max (i + 1) n := by omega
  have hIco : Ico (i + 1) n = Ico (i + 1) (max (i + 1) n) := by
    rw [Ico, Ico, show max (i + 1) n - (i + 1) = n - (i + 1) by omega]
  rw [← T.flatMap_reverse_range_eq_knuthReadingWord (hn.trans (le_max_right (i + 1) n)), hIco,
    ← Ico.zero_bot, ← Ico.append_consecutive i.zero_le hi.le, Ico.eq_cons hi]
  simp [Ico.zero_bot]

/-- The Knuth reading word of a skew tableau is that of its list of rows, listed from top to
bottom. -/
theorem knuthReadingWord_eq_rowsKnuthReadingWord (T : SkewSemistandardYoungTableau inner outer) :
    T.knuthReadingWord =
      rowsKnuthReadingWord ((range (outer.colLen 0)).map T.rowKnuthReadingWord) := by
  rw [knuthReadingWord_def, rowsKnuthReadingWord_def, ← map_reverse, flatMap_def]

/-- The Knuth reading word lists the entries of the cells of the skew shape in reading order. -/
theorem knuthReadingWord_eq_map_skewReadingCells (T : SkewSemistandardYoungTableau inner outer) :
    T.knuthReadingWord = (inner.skewReadingCells outer).map fun c => T c.1 c.2 := by
  simp [YoungDiagram.skewReadingCells_def, knuthReadingWord_def,
    funext (rowKnuthReadingWord_def T), rowSegment_def, map_flatMap, Function.comp_def]

/-- The Knuth reading word contains each letter as often as the tableau does. -/
@[simp]
theorem count_knuthReadingWord (T : SkewSemistandardYoungTableau inner outer) (k : ℕ) :
    T.knuthReadingWord.count k = T.content k := by
  rw [knuthReadingWord_eq_reverse_readingWord, count_reverse, count_readingWord]

/-- **The letters of the Knuth reading word are the entries of the tableau**, with multiplicity. -/
@[simp]
theorem coe_knuthReadingWord (T : SkewSemistandardYoungTableau inner outer) :
    (T.knuthReadingWord : Multiset ℕ) = Finsupp.toMultiset T.content := by
  ext k
  rw [Multiset.coe_count, count_knuthReadingWord, Finsupp.count_toMultiset]

/-- **The Knuth reading words of two tableaux have the same letters exactly when the tableaux have
the same content.** -/
@[simp]
theorem knuthReadingWord_perm_iff {inner' outer' : YoungDiagram}
    {S : SkewSemistandardYoungTableau inner outer}
    {T : SkewSemistandardYoungTableau inner' outer'} :
    S.knuthReadingWord.Perm T.knuthReadingWord ↔ S.content = T.content := by
  simp only [perm_iff_count, count_knuthReadingWord, DFunLike.ext_iff]

/-- The Knuth reading word has as many letters as the skew shape has cells. -/
@[simp]
theorem length_knuthReadingWord (T : SkewSemistandardYoungTableau inner outer) :
    T.knuthReadingWord.length = outer.card - inner.card := by
  rw [← Multiset.coe_card, coe_knuthReadingWord, Finsupp.card_toMultiset, Function.id_def,
    sum_content]

/-- The letters of the Knuth reading word are the entries of the cells of the skew shape. -/
@[simp]
theorem mem_knuthReadingWord (T : SkewSemistandardYoungTableau inner outer) {k : ℕ} :
    k ∈ T.knuthReadingWord ↔ ∃ i j, (i, j) ∉ inner ∧ (i, j) ∈ outer ∧ T i j = k := by
  rw [← count_pos_iff, count_knuthReadingWord, content_apply, Finset.card_pos]
  simp [Finset.Nonempty, and_assoc, and_left_comm]

/-- Two entries of a skew tableau occur in the Knuth reading word in the order in which their cells
are read: first the one in the lower row, and in the same row the left one. -/
theorem pair_sublist_knuthReadingWord (T : SkewSemistandardYoungTableau inner outer) {c d : ℕ × ℕ}
    (hc : c ∈ outer.cells \ inner.cells) (hd : d ∈ outer.cells \ inner.cells)
    (h : d.1 < c.1 ∨ d.1 = c.1 ∧ c.2 < d.2) :
    [T c.1 c.2, T d.1 d.2] <+ T.knuthReadingWord := by
  have hmem : T d.1 d.2 ∈ T.rowSegment c.1 (c.2 + 1) (outer.rowLen c.1) ++
      (range c.1).reverse.flatMap T.rowKnuthReadingWord := by
    obtain ⟨hdo, hdi⟩ := Finset.mem_sdiff.mp hd
    obtain h | ⟨h, hlt⟩ := h
    · exact mem_append_right _ <| mem_flatMap.mpr
        ⟨d.1, by simpa using h, T.mem_rowKnuthReadingWord.mpr ⟨d.2, hdi, hdo, rfl⟩⟩
    · rw [← h]
      exact mem_append_left _ <|
        T.mem_rowSegment.mpr ⟨d.2, ⟨hlt, YoungDiagram.mem_iff_lt_rowLen.mp hdo⟩, rfl⟩
  obtain ⟨hco, hci⟩ := Finset.mem_sdiff.mp hc
  rw [T.knuthReadingWord_eq_append c.1 le_rfl, rowKnuthReadingWord_def,
    T.rowSegment_eq_append_cons (not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hci))
      (YoungDiagram.mem_iff_lt_rowLen.mp hco)]
  simpa using (((singleton_sublist.mpr hmem).cons_cons (T c.1 c.2)).trans
    (sublist_append_right _ _)).trans (sublist_append_right _ _)

/-- **A tableau of a given skew shape is determined by its Knuth reading word.** -/
theorem knuthReadingWord_injective :
    Function.Injective (knuthReadingWord (inner := inner) (outer := outer)) := by
  intro T U h
  -- The rows of the two tableaux have the same lengths, so equal words have equal rows.
  rw [knuthReadingWord_def, knuthReadingWord_def, flatMap_def, flatMap_def] at h
  have hrows := map_inj_left.mp (eq_iff_flatten_eq.mpr ⟨h, by simp [Function.comp_def]⟩)
  refine eq_of_rowCount_eq fun i k => ?_
  obtain hi | hi := lt_or_ge i (outer.colLen 0)
  · rw [← count_rowKnuthReadingWord, ← count_rowKnuthReadingWord, hrows i (by simpa using hi)]
  · rw [rowCount_eq_zero_of_colLen_le _ hi, rowCount_eq_zero_of_colLen_le _ hi]

/-- Two tableaux of the same skew shape have the same Knuth reading word exactly when they are
equal. -/
@[simp]
theorem knuthReadingWord_inj {T U : SkewSemistandardYoungTableau inner outer} :
    T.knuthReadingWord = U.knuthReadingWord ↔ T = U :=
  knuthReadingWord_injective.eq_iff

/-- **Relabelling the entries relabels the Knuth reading word**: if on every cell of the skew shape
the entry of `U` is the image under `f` of the entry of `V`, then the Knuth reading word of `U` is
the image under `f` of that of `V`. -/
theorem knuthReadingWord_eq_map_of_forall {U V : SkewSemistandardYoungTableau inner outer}
    {f : ℕ → ℕ} (h : ∀ i j, (i, j) ∉ inner → (i, j) ∈ outer → U i j = f (V i j)) :
    U.knuthReadingWord = V.knuthReadingWord.map f := by
  rw [knuthReadingWord_def, knuthReadingWord_def, map_flatMap]
  refine congrArg (flatMap · _) (funext fun i => ?_)
  rw [rowKnuthReadingWord_def, rowKnuthReadingWord_def, rowSegment_def, rowSegment_def, map_map]
  refine map_congr_left fun j hj => ?_
  rw [Ico.mem] at hj
  exact h i j (by rw [YoungDiagram.mem_iff_lt_rowLen]; omega)
    (YoungDiagram.mem_iff_lt_rowLen.mpr hj.2)

/-- **The Knuth reading word reads the lower rows first**: if a relation holds between any two
letters of the Knuth reading word of `T` in the order in which they are read, then it holds from the
entry of a cell of the skew shape to the entry of any cell of the skew shape in a higher row. -/
theorem rel_of_pairwise_knuthReadingWord {R : ℕ → ℕ → Prop}
    {T : SkewSemistandardYoungTableau inner outer} (h : T.knuthReadingWord.Pairwise R)
    {a b : ℕ × ℕ} (ha : a ∈ outer.cells \ inner.cells) (hb : b ∈ outer.cells \ inner.cells)
    (hab : b.1 < a.1) : R (T a.1 a.2) (T b.1 b.2) := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at ha hb
  rw [T.knuthReadingWord_eq_append b.1 le_rfl, pairwise_append, pairwise_append] at h
  refine h.1.2.2 _ (mem_flatMap.mpr ⟨a.1, ?_, T.mem_rowKnuthReadingWord.mpr ⟨a.2, ha.2, ha.1, rfl⟩⟩)
    _ (T.mem_rowKnuthReadingWord.mpr ⟨b.2, hb.2, hb.1, rfl⟩)
  rw [mem_reverse, Ico.mem]
  exact ⟨hab, YoungDiagram.lt_colLen_zero_of_mem ha.1⟩

/-- A row of the Knuth reading word of a restriction to the letters in `[k, l)` consists of the
letters of that row of the Knuth reading word in this interval. -/
@[simp]
theorem rowKnuthReadingWord_restrict (T : SkewSemistandardYoungTableau inner outer)
    {μ ν : YoungDiagram} {k l : ℕ} (hkl : k ≤ l) (hμ : T.splitShape k = μ)
    (hν : T.splitShape l = ν) (i : ℕ) :
    (T.restrict hkl hμ hν).rowKnuthReadingWord i =
      (T.rowKnuthReadingWord i).filter (· ∈ Set.Ico k l) := by
  simp only [← reverse_rowReadingWord, rowReadingWord_restrict, filter_reverse]

/-- **The Knuth reading word of a restriction** to the letters in `[k, l)` consists of the letters
of the Knuth reading word in this interval. -/
@[simp]
theorem knuthReadingWord_restrict (T : SkewSemistandardYoungTableau inner outer)
    {μ ν : YoungDiagram} {k l : ℕ} (hkl : k ≤ l) (hμ : T.splitShape k = μ)
    (hν : T.splitShape l = ν) :
    (T.restrict hkl hμ hν).knuthReadingWord = T.knuthReadingWord.filter (· ∈ Set.Ico k l) := by
  simp only [knuthReadingWord_eq_reverse_readingWord, readingWord_restrict, filter_reverse]

/-! ### Straight shapes -/

/-- **The rows of a skew tableau of straight shape form a tableau**: they are nonempty and weakly
increasing, and the columns are strictly increasing. -/
theorem isTableauRows_map_rowKnuthReadingWord {μ : YoungDiagram}
    (T : SkewSemistandardYoungTableau ⊥ μ) :
    ((range (μ.colLen 0)).map T.rowKnuthReadingWord).IsTableauRows := by
  refine ⟨?_, by simp [sortedLE_rowKnuthReadingWord], Pairwise.isChain ?_⟩
  · simp [← length_eq_zero_iff, YoungDiagram.rowLen_eq_zero_iff]
  · refine pairwise_map.mpr ((pairwise_lt_range (n := μ.colLen 0)).imp fun {i k} hik => ?_)
    refine ⟨by simpa using μ.rowLen_anti i k hik.le, fun j _ hj => ?_⟩
    have hmem : (k, j) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by simpa using hj)
    simpa using T.col_strict hik (YoungDiagram.notMem_bot _) hmem

/-- **Inserting the Knuth reading word of a tableau of straight shape gives back its rows.** -/
@[simp]
theorem robinsonSchensted_knuthReadingWord_fst {μ : YoungDiagram}
    (T : SkewSemistandardYoungTableau ⊥ μ) :
    (robinsonSchensted T.knuthReadingWord).1 = (range (μ.colLen 0)).map T.rowKnuthReadingWord := by
  rw [knuthReadingWord_eq_rowsKnuthReadingWord,
    T.isTableauRows_map_rowKnuthReadingWord.robinsonSchensted_rowsKnuthReadingWord]

/-- The shape of the Knuth reading word of a tableau of straight shape is the shape of the
tableau. -/
@[simp]
theorem wordShape_knuthReadingWord {μ : YoungDiagram} (T : SkewSemistandardYoungTableau ⊥ μ) :
    T.knuthReadingWord.wordShape = μ := by
  have h : T.knuthReadingWord.wordShape.rowLens = μ.rowLens := by
    rw [rowLens_wordShape, robinsonSchensted_knuthReadingWord_fst]
    simp [YoungDiagram.rowLens, Function.comp_def]
  exact YoungDiagram.equivListRowLens.injective (Subtype.ext h)

/-- **Tableaux of straight shape with Knuth equivalent reading words are equal**, their shapes
included. -/
@[simp]
theorem knuthEquiv_knuthReadingWord_iff_eq {μ ν : YoungDiagram}
    {U : SkewSemistandardYoungTableau ⊥ μ} {V : SkewSemistandardYoungTableau ⊥ ν} :
    KnuthEquiv U.knuthReadingWord V.knuthReadingWord ↔
      (⟨μ, U⟩ : Σ μ, SkewSemistandardYoungTableau ⊥ μ) = ⟨ν, V⟩ := by
  refine ⟨fun h => ?_, fun h => by cases h; exact .refl _⟩
  obtain rfl : μ = ν := by simpa using h.wordShape_eq
  have hrows := h.robinsonSchensted_fst_eq
  rw [robinsonSchensted_knuthReadingWord_fst, robinsonSchensted_knuthReadingWord_fst] at hrows
  refine congrArg (Sigma.mk μ) (knuthReadingWord_inj.mp ?_)
  rw [knuthReadingWord_eq_rowsKnuthReadingWord, knuthReadingWord_eq_rowsKnuthReadingWord, hrows]

end TauCeti.SkewSemistandardYoungTableau

namespace SemistandardYoungTableau

open List TauCeti.SkewSemistandardYoungTableau

/-- The Knuth reading word of a semistandard tableau of straight shape `μ`, as a skew tableau of
shape `μ / ⊥`, is that of its list of rows. -/
theorem knuthReadingWord_symm_botEquiv {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    ((botEquiv μ).symm T).knuthReadingWord =
      rowsKnuthReadingWord ((range (μ.colLen 0)).map fun i => (range (μ.rowLen i)).map (T i)) := by
  rw [knuthReadingWord_eq_rowsKnuthReadingWord]
  refine congrArg _ (map_congr_left fun i _ => ?_)
  simp [rowKnuthReadingWord_def, rowSegment_def, Ico.zero_bot, funext (botEquiv_symm_apply T i)]

end SemistandardYoungTableau
