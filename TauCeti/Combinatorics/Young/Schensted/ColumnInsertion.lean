/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.KnuthEquiv
public import TauCeti.Combinatorics.Young.Schensted.Transpose

/-!
# Column insertion

**Column insertion** `x → T` puts a letter `x` into the first column of a tableau `T`, where it
replaces the topmost entry at least `x`; the replaced entry goes into the next column, and so on,
until a letter is put at the foot of a column, possibly a new last one. In other words, it is dual
row insertion `TauCeti.dualRowInsert` into the list of columns of `T`. The comparison is weak, so
that equal letters never meet in a column: `1 → (1 2)` is the row `1 1 2`.

Since transposing exchanges tableaux and dual tableaux, `x → T` is a tableau
(`List.IsTableauRows.colInsert`), and its columns are those given by dual row insertion
(`List.IsTableauRows.transpose_colInsert`). In particular, one column gains one cell and the others
keep their lengths (`List.IsTableauRows.length_getD_transpose_colInsert`). These two statements
about the columns only need that each list of entries in a column sits on top of the next one, for
the comparison `≤`, and not that the columns strictly increase (`List.IsChain.transpose_colInsert`,
`List.IsChain.length_getD_transpose_colInsert`).

Column insertion puts a letter in front of a word, as row insertion appends one: the reading word of
`x → T` is Knuth equivalent to `x` followed by the reading word of `T`
(`List.IsTableauRows.knuthEquiv_rowsKnuthReadingWord_colInsert`). Hence `P(x w) = x → P(w)`
(`TauCeti.robinsonSchensted_cons_fst`), the insertion tableau of a word is also obtained by column
inserting its letters from the last to the first
(`List.robinsonSchensted_fst_eq_foldr_colInsert`), and column insertion commutes with row insertion
(`List.IsTableauRows.rowInsert_colInsert`). On the columns, column inserting these letters is dual
row insertion, so the transpose of the insertion tableau is obtained from the empty one by dual row
insertion of the letters from the last to the first
(`List.transpose_robinsonSchensted_fst_eq_foldr_dualRowInsert`). In the plactic monoid, column
insertion is multiplication by a letter on the left (`TauCeti.Plactic.coe_equivTableauRows_of_mul`),
and a product of two tableaux is obtained by column inserting the reading word of the first into the
second (`TauCeti.Plactic.coe_equivTableauRows_mul_eq_foldr_colInsert`).

These results compare the reading word of a tableau with its *column word*, which reads the columns
from left to right, each from the bottom up. The column word is
`T.transpose.rowsKnuthReadingWord.reverse`. Inserting it gives back the tableau
(`List.IsTableauRows.robinsonSchensted_reverse_rowsKnuthReadingWord_transpose`), so it is Knuth
equivalent to the reading word
(`List.IsTableauRows.knuthEquiv_reverse_rowsKnuthReadingWord_transpose`). In particular every word
is Knuth equivalent to the column word of its insertion tableau
(`List.knuthEquiv_reverse_rowsKnuthReadingWord_transpose_robinsonSchensted`).

## Main definitions

* `TauCeti.colInsert`: column insertion of a letter into a list of rows.

## References

* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Appendix A.2.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Section 7.23, for tableaux with distinct entries: Lemma 7.23.14 is
  `List.IsTableauRows.rowInsert_colInsert`, and Lemma 7.23.15 is
  `List.robinsonSchensted_fst_eq_foldr_colInsert`.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. For a tableau with distinct
  entries and a letter that is not one of them, where dual row insertion is row insertion,
  `TauCeti.colInsert` is its `EnumerativeCombinatorics.colInsert` in
  `EnumerativeCombinatorics/Definitions.lean`, and `List.IsTableauRows.colInsert` and
  `TauCeti.flatten_colInsert_perm` are its `EnumerativeCombinatorics.isDistinctTableau_colInsert`
  and `EnumerativeCombinatorics.perm_flatten_colInsert` in
  `EnumerativeCombinatorics/YoungTableau/RowColumnInsertion.lean`. The comparison of row and column
  insertion adapts, from words and tableaux with distinct entries to repeated entries, the following
  theorems of namespace `EnumerativeCombinatorics` in the same file:
  `insertWord_reverse_readingWord_transpose`, `knuthEquiv_reverse_readingWord_transpose`,
  `knuthEquiv_readingWord_colInsert`, `colInsert_rowInsert_comm` and
  `foldl_rowInsert_eq_foldr_colInsert`. There, column insertion is a sequence of Knuth relations
  because reversing words with distinct letters preserves Knuth equivalence, which fails for
  repeated letters; `TauCeti.knuthEquiv_reverse_rowsKnuthReadingWord_dualRowInsert` replaces that
  step. The insertion of the column word is by induction on the rows here, and on the columns there.
-/

public section

namespace TauCeti

open List

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- **Column insertion** `x → T` of a letter `x` into a tableau `T`, given by its rows: dual row
insertion of `x` into the list of columns of `T`. The letter `x` replaces the topmost entry at least
`x` of the first column, the replaced entry goes into the next column, and so on, until a letter is
put at the foot of a column, possibly a new last one. -/
def colInsert (x : α) (rows : List (List α)) : List (List α) :=
  (dualRowInsert x rows.transpose).transpose

/-- Column insertion is dual row insertion into the list of columns. -/
theorem colInsert_def (x : α) (rows : List (List α)) :
    colInsert x rows = (dualRowInsert x rows.transpose).transpose := (rfl)

/-- Column insertion into the empty tableau gives a one-cell tableau. -/
@[simp]
theorem colInsert_nil (x : α) : colInsert x [] = [[x]] := by
  simp [colInsert_def, transpose_cons]

/-- **Column insertion conserves the letters**: `x → T` has the letters of `T` together with
`x`. -/
theorem flatten_colInsert_perm (x : α) (rows : List (List α)) :
    (colInsert x rows).flatten.Perm (x :: rows.flatten) :=
  (flatten_transpose_perm _).trans
    ((flatten_dualRowInsert_perm x _).trans ((flatten_transpose_perm rows).cons x))

/-- **Column insertion commutes with a monotone relabelling** `f` of the entries, provided that
within each fibre of `f` the entries of a column are at least those of the columns to its left, and
the inserted letter is at most every entry in its fibre. For a strictly monotone `f` there is no
condition, by injectivity. -/
theorem colInsert_map {f : α → β} (hf : Monotone f) {x : α} {rows : List (List α)}
    (hpw : rows.transpose.Pairwise fun left right =>
      ∀ a ∈ right, ∀ b ∈ left, f a = f b → b ≤ a)
    (hx : ∀ col ∈ rows.transpose, ∀ a ∈ col, f a = f x → x ≤ a) :
    colInsert (f x) (rows.map (map f)) = (colInsert x rows).map (map f) := by
  rw [colInsert_def, colInsert_def, transpose_map, (dualRowInsert_map hf hpw hx).1, transpose_map]

/-- If each column, as a row of the transpose, sits on top of the next one for the comparison `≤`,
then the columns after column insertion are obtained from the given ones by dual row insertion. No
ordering hypothesis on the columns is needed. -/
theorem _root_.List.IsChain.transpose_colInsert {rows : List (List α)}
    (h : rows.transpose.IsChain IsRowWeaklyAbove) (x : α) :
    (colInsert x rows).transpose = dualRowInsert x rows.transpose :=
  transpose_transpose (nil_notMem_dualRowInsert x (nil_notMem_transpose rows))
    (h.dualRowInsert x).sortedGE_map_length_of_isRowAboveBy

/-- The columns of `x → T` are obtained from those of `T` by dual row insertion. -/
theorem _root_.List.IsTableauRows.transpose_colInsert {rows : List (List α)}
    (h : rows.IsTableauRows) (x : α) :
    (colInsert x rows).transpose = dualRowInsert x rows.transpose :=
  h.transpose.isChain.transpose_colInsert x

/-- If each column, as a row of the transpose, sits on top of the next one for the comparison `≤`,
then column insertion adds one cell to one column, the one in which dual row insertion into the list
of columns adds its cell, and every other column keeps its length. Columns beyond the last one are
read as empty. -/
theorem _root_.List.IsChain.length_getD_transpose_colInsert {rows : List (List α)}
    (h : rows.transpose.IsChain IsRowWeaklyAbove) (x : α) (j : ℕ) :
    ((colInsert x rows).transpose.getD j []).length =
      (rows.transpose.getD j []).length +
        if j = dualRowInsertIndex x rows.transpose then 1 else 0 := by
  rw [h.transpose_colInsert, length_getD_dualRowInsert]

/-- **The shape after column insertion**: one column gains one cell, the one in which dual row
insertion into the list of columns adds its cell, and every other column keeps its length. Columns
beyond the last one are read as empty. -/
theorem _root_.List.IsTableauRows.length_getD_transpose_colInsert {rows : List (List α)}
    (h : rows.IsTableauRows) (x : α) (j : ℕ) :
    ((colInsert x rows).transpose.getD j []).length =
      (rows.transpose.getD j []).length +
        if j = dualRowInsertIndex x rows.transpose then 1 else 0 :=
  h.transpose.isChain.length_getD_transpose_colInsert x j

/-- **Column insertion into a tableau gives a tableau.** -/
theorem _root_.List.IsTableauRows.colInsert {rows : List (List α)} (h : rows.IsTableauRows)
    (x : α) : (colInsert x rows).IsTableauRows :=
  (h.transpose.dualRowInsert x).transpose

/-! ### The column word of a tableau -/

/-- Inserting a strictly increasing column `a :: c`, from the bottom up, into rows whose first row
has no entry greater than `a` appends `a` to the first row, and inserts `c`, from the bottom up,
into the remaining rows. -/
private theorem foldr_rowInsert_cons {a : α} {c row : List α} (rows : List (List α))
    (hc : (a :: c).SortedLT) (hrow : ∀ z ∈ row, z ≤ a) :
    (a :: c).foldr rowInsert (row :: rows) = (row ++ [a]) :: c.foldr rowInsert rows := by
  induction c generalizing a with
  | nil => simp [rowInsert_cons, rowBump_of_forall_le a row hrow]
  | cons b c ih =>
    obtain ⟨ha, hc⟩ := sortedLT_cons.mp hc
    have hab : a < b := ha b mem_cons_self
    have hbump : rowBump a (row ++ [b]) = (row ++ [a], some b) :=
      (rowBump_eq_some_iff a b _ _).mpr ⟨row, [], rfl, rfl, hrow, hab⟩
    rw [foldr_cons, ih hc fun z hz => (hrow z hz).trans hab.le]
    simp [rowInsert_cons, hbump]

/-- Let the columns `cols` be lengthened at the top by the entries of a row `r`. If this gives
strictly increasing columns, then inserting them, from left to right and each from the bottom up,
into rows with first row `row`, where `row ++ r` weakly increases, appends `r` to the first row, and
inserts the columns `cols` into the remaining rows. -/
private theorem foldr_rowInsert_zipWithAll {row r : List α} {cols : List (List α)}
    (rows : List (List α)) (hlen : cols.length ≤ r.length) (hrow : (row ++ r).SortedLE)
    (hcols : ∀ c ∈ zipWithAll (fun a c => a.toList ++ c.getD []) r cols, c.SortedLT) :
    (zipWithAll (fun a c => a.toList ++ c.getD []) r cols).rowsKnuthReadingWord.foldr rowInsert
        (row :: rows) = (row ++ r) :: cols.rowsKnuthReadingWord.foldr rowInsert rows := by
  induction r generalizing row cols rows with
  | nil => simp_all
  | cons a r ih =>
    have hle : ∀ z ∈ row, z ≤ a := fun z hz =>
      (sortedLE_append.mp hrow).2.2 z hz a mem_cons_self
    have hrow' : (row ++ [a] ++ r).SortedLE := by simpa using hrow
    have step {c : List α} {cols : List (List α)} (hlen : cols.length ≤ r.length)
        (hc : (a :: c).SortedLT)
        (hcols : ∀ c ∈ zipWithAll (fun a c => a.toList ++ c.getD []) r cols, c.SortedLT) :
        ((a :: c) :: zipWithAll (fun a c => a.toList ++ c.getD []) r
          cols).rowsKnuthReadingWord.foldr rowInsert (row :: rows) =
        (row ++ a :: r) :: (c :: cols).rowsKnuthReadingWord.foldr rowInsert rows := by
      rw [rowsKnuthReadingWord_cons, foldr_append, foldr_rowInsert_cons rows hc hle,
        ih _ hlen hrow' hcols]
      simp
    cases cols with
    | nil =>
      have hr : ∀ c ∈ r.map ([·]), c.SortedLT := by simp [(pairwise_singleton _ _).sortedLT]
      simpa using step (c := []) (cols := []) (by simp) (pairwise_singleton _ a).sortedLT
        (by simpa using hr)
    | cons c cols =>
      rw [zipWithAll_cons_cons] at hcols ⊢
      obtain ⟨hc, hcols⟩ := forall_mem_cons.mp hcols
      exact step (by simpa using hlen) hc hcols

/-- **Inserting the column word of a tableau gives back the tableau.** The column word reads the
columns from left to right, each from the bottom up. -/
theorem _root_.List.IsTableauRows.robinsonSchensted_reverse_rowsKnuthReadingWord_transpose
    {rows : List (List α)} (h : rows.IsTableauRows) :
    (robinsonSchensted rows.transpose.rowsKnuthReadingWord.reverse).1 = rows := by
  have hword (w : List α) : (robinsonSchensted w.reverse).1 = w.foldr rowInsert [] := by
    simpa using robinsonSchensted_append_fst [] w.reverse
  rw [hword]
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have hcols := h.transpose.sortedLT
    obtain ⟨hne, hrow, habove, hrows⟩ := isTableauRows_cons.mp h
    have hlen : rows.transpose.length ≤ row.length := by
      rw [length_transpose hrows.sortedGE_map_length]
      exact habove.length_le
    rw [transpose_cons] at hcols ⊢
    have hins := foldr_rowInsert_zipWithAll (row := []) [] hlen hrow hcols
    rw [ih hrows, nil_append] at hins
    rw [← hins]
    -- The first letter inserted turns the empty tableau and a single empty row into the same row.
    cases hw : (zipWithAll (fun a c => a.toList ++ c.getD []) row
        rows.transpose).rowsKnuthReadingWord using reverseRecOn with
    | nil => simp [hw, hne.symm] at hins
    | append_singleton w x => simp [rowInsert_cons]

/-- The column word of a tableau is Knuth equivalent to its reading word. -/
theorem _root_.List.IsTableauRows.knuthEquiv_reverse_rowsKnuthReadingWord_transpose
    {rows : List (List α)} (h : rows.IsTableauRows) :
    KnuthEquiv rows.transpose.rowsKnuthReadingWord.reverse rows.rowsKnuthReadingWord :=
  h.knuthEquiv_rowsKnuthReadingWord_iff.mpr
    h.robinsonSchensted_reverse_rowsKnuthReadingWord_transpose

/-- **Every word is Knuth equivalent to the column word of its insertion tableau**, which reads the
columns from left to right, each from the bottom up. -/
theorem _root_.List.knuthEquiv_reverse_rowsKnuthReadingWord_transpose_robinsonSchensted
    (w : List α) :
    KnuthEquiv w (robinsonSchensted w).1.transpose.rowsKnuthReadingWord.reverse :=
  (knuthEquiv_rowsKnuthReadingWord_robinsonSchensted w).trans
    (isTableauRows_robinsonSchensted_fst w).knuthEquiv_reverse_rowsKnuthReadingWord_transpose.symm

/-! ### Column insertion puts a letter in front of a word -/

/-- **Column insertion by Knuth relations**: putting a letter `x` in front of the reading word of a
tableau `T` gives a word Knuth equivalent to the reading word of `x → T`. -/
theorem _root_.List.IsTableauRows.knuthEquiv_rowsKnuthReadingWord_colInsert {rows : List (List α)}
    (h : rows.IsTableauRows) (x : α) :
    KnuthEquiv (x :: rows.rowsKnuthReadingWord) (colInsert x rows).rowsKnuthReadingWord := by
  have h₁ := h.knuthEquiv_reverse_rowsKnuthReadingWord_transpose.symm.cons x
  have h₂ := knuthEquiv_reverse_rowsKnuthReadingWord_dualRowInsert x h.transpose.sortedLT
  rw [← h.transpose_colInsert] at h₂
  exact (h₁.trans h₂).trans (h.colInsert x).knuthEquiv_reverse_rowsKnuthReadingWord_transpose

/-- **Putting a letter in front of a word column inserts it into the insertion tableau**:
`P(x w) = x → P(w)`. -/
@[simp]
theorem robinsonSchensted_cons_fst (x : α) (w : List α) :
    (robinsonSchensted (x :: w)).1 = colInsert x (robinsonSchensted w).1 := by
  have h := isTableauRows_robinsonSchensted_fst w
  exact (h.colInsert x).knuthEquiv_rowsKnuthReadingWord_iff.mp
    (((knuthEquiv_rowsKnuthReadingWord_robinsonSchensted w).cons x).trans
      (h.knuthEquiv_rowsKnuthReadingWord_colInsert x))

/-- Putting a word `u` in front of a word column inserts the letters of `u`, from the last to the
first, into the insertion tableau. -/
theorem _root_.List.robinsonSchensted_append_fst_eq_foldr_colInsert (u v : List α) :
    (robinsonSchensted (u ++ v)).1 = u.foldr colInsert (robinsonSchensted v).1 := by
  simpa using (foldr_hom (fun w => (robinsonSchensted w).1) (g₁ := cons) (l := u) (init := v)
    fun x w => (robinsonSchensted_cons_fst x w).symm).symm

/-- **The insertion tableau by column insertion**: column inserting the letters of a word into the
empty tableau, from the last letter to the first, gives its insertion tableau. -/
theorem _root_.List.robinsonSchensted_fst_eq_foldr_colInsert (w : List α) :
    (robinsonSchensted w).1 = w.foldr colInsert [] := by
  simpa using robinsonSchensted_append_fst_eq_foldr_colInsert w []

/-- Putting a word `u` in front of a word `v` inserts the letters of `u`, from the last to the
first, into the transpose of the insertion tableau of `v` by dual row insertion. -/
theorem _root_.List.transpose_robinsonSchensted_append_fst_eq_foldr_dualRowInsert (u v : List α) :
    (robinsonSchensted (u ++ v)).1.transpose =
      u.foldr dualRowInsert (robinsonSchensted v).1.transpose := by
  simpa using (foldr_hom (fun w => (robinsonSchensted w).1.transpose) (g₁ := cons) (l := u)
    (init := v) fun x w => by
      rw [robinsonSchensted_cons_fst,
        (isTableauRows_robinsonSchensted_fst w).transpose_colInsert]).symm

/-- **The transpose of the insertion tableau by dual row insertion**: dual row inserting the letters
of a word into the empty tableau, from the last letter to the first, gives the transpose of its
insertion tableau. -/
theorem _root_.List.transpose_robinsonSchensted_fst_eq_foldr_dualRowInsert (w : List α) :
    (robinsonSchensted w).1.transpose = w.foldr dualRowInsert [] := by
  simpa using transpose_robinsonSchensted_append_fst_eq_foldr_dualRowInsert w []

/-- **Row and column insertion commute**: `(x → T) ← y = x → (T ← y)`. -/
theorem _root_.List.IsTableauRows.rowInsert_colInsert {rows : List (List α)}
    (h : rows.IsTableauRows) (x y : α) :
    rowInsert y (colInsert x rows) = colInsert x (rowInsert y rows) := by
  -- Both sides are the insertion tableau of `x w y`, for `w` the reading word of the tableau.
  have hw := h.robinsonSchensted_rowsKnuthReadingWord
  have hxwy := robinsonSchensted_append_singleton (x :: rows.rowsKnuthReadingWord) y
  rw [cons_append] at hxwy
  simpa [hw] using (congrArg Prod.fst hxwy).symm

/-- Multiplying by the class of a word on the left in the plactic monoid column inserts the letters
of the word, from the last to the first, into the tableau. -/
@[simp]
theorem Plactic.coe_equivTableauRows_mk_mul (a : Plactic α) (w : FreeMonoid α) :
    (Plactic.equivTableauRows (PresentedMonoid.mk _ w * a) : List (List α)) =
      w.toList.foldr colInsert (Plactic.equivTableauRows a) := by
  refine PresentedMonoid.inductionOn a fun v => ?_
  simp [← map_mul, robinsonSchensted_append_fst_eq_foldr_colInsert]

/-- **The product of tableaux by column insertion**: the tableau of a product in the plactic monoid
is obtained by column inserting the letters of the reading word of the first tableau, from the last
to the first, into the second. -/
theorem Plactic.coe_equivTableauRows_mul_eq_foldr_colInsert (a b : Plactic α) :
    (Plactic.equivTableauRows (a * b) : List (List α)) =
      (Plactic.equivTableauRows a).val.rowsKnuthReadingWord.foldr colInsert
        (Plactic.equivTableauRows b) := by
  conv_lhs => rw [← Plactic.equivTableauRows.symm_apply_apply a,
    Plactic.equivTableauRows_symm_apply, Plactic.coe_equivTableauRows_mk_mul,
    FreeMonoid.toList_ofList]

/-- **Column insertion is multiplication by a generator**: multiplying by a letter on the left in
the plactic monoid column inserts the letter into the tableau. -/
@[simp]
theorem Plactic.coe_equivTableauRows_of_mul (a : Plactic α) (x : α) :
    (Plactic.equivTableauRows (PresentedMonoid.of _ x * a) : List (List α)) =
      colInsert x (Plactic.equivTableauRows a) := by
  simp [PresentedMonoid.of]

end TauCeti
