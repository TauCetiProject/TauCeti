/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

## Main definitions

* `TauCeti.colInsert`: column insertion of a letter into a list of rows.

## References

* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Appendix A.2.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Section 7.23, for tableaux with distinct entries.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. For a tableau with distinct
  entries and a letter that is not one of them, where dual row insertion is row insertion,
  `TauCeti.colInsert` is its `EnumerativeCombinatorics.colInsert` in
  `EnumerativeCombinatorics/Definitions.lean`, and `List.IsTableauRows.colInsert` and
  `TauCeti.flatten_colInsert_perm` are its `EnumerativeCombinatorics.isDistinctTableau_colInsert`
  and `EnumerativeCombinatorics.perm_flatten_colInsert` in
  `EnumerativeCombinatorics/YoungTableau/RowColumnInsertion.lean`.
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

end TauCeti
