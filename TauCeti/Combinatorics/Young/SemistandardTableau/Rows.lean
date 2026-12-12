/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.Schensted.Basic

/-!
# Semistandard tableaux as lists of rows

A semistandard tableau of shape `μ` in the alphabet `{0, …, n - 1}` (`TauCeti.BoundedSSYT n μ`)
is a function on the cells of `μ`. Schensted insertion and the Robinson–Schensted–Knuth
correspondence work instead with the list of its rows, read from top to bottom and each from left
to right, subject to `List.IsTableauRows`: the rows are nonempty and weakly increasing, and each
row sits on top of the next one. This file proves that the two descriptions agree.

`TauCeti.BoundedSSYT.toRows` lists the rows of a bounded tableau, with entries in `Fin n`. The
lists obtained this way are exactly the lists satisfying `List.IsTableauRows` whose row lengths are
those of `μ`, and the tableau can be read back from its rows. Forgetting the shape, every list of
rows satisfying `List.IsTableauRows` with letters in `Fin n` comes from exactly one bounded
tableau of exactly one shape, its row lengths. The content of a tableau, the number of cells
carrying each letter, is the number of occurrences of the letter in its rows. So a sum over bounded
tableaux, such as a Schur polynomial, can be rewritten as a sum over lists of rows, the form in
which Schensted insertion produces tableaux. For standard tableaux the corresponding statement is
`TauCeti.StandardYoungTableau.rowsEquiv`.

## Main definitions

* `TauCeti.BoundedSSYT.toRows`: the rows of a bounded tableau.
* `TauCeti.BoundedSSYT.rowsEquiv`: bounded tableaux of shape `μ` correspond to semistandard lists
  of rows with the row lengths of `μ`.
* `TauCeti.BoundedSSYT.sigmaRowsEquiv`: bounded tableaux of all shapes correspond to all
  semistandard lists of rows.
* `TauCeti.BoundedSSYT.rowInsert`: Schensted insertion of a letter into a bounded tableau,
  carried out on its rows.

## Main statements

* `TauCeti.BoundedSSYT.isTableauRows_toRows`: the rows of a tableau satisfy `List.IsTableauRows`.
* `TauCeti.BoundedSSYT.getD_map_val_getD_toRows`: the entries of a tableau are read off its rows.
* `TauCeti.BoundedSSYT.count_flatten_toRows`: the content of a tableau counts the letters of its
  rows.
* `TauCeti.BoundedSSYT.exists_toRows_eq_iff`: the image of `TauCeti.BoundedSSYT.toRows`.
* `TauCeti.BoundedSSYT.rowLen_rowInsert_fst` and `TauCeti.BoundedSSYT.content_rowInsert_snd`:
  insertion adds one cell to the shape and one occurrence of the inserted letter to the content.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Sections 1.1 and 4.1.
-/

public section

namespace TauCeti.BoundedSSYT

open List

variable {n : ℕ} {μ : YoungDiagram}

/-- The rows of a bounded semistandard tableau, listed from top to bottom and each from left to
right, with the entries read as letters of the alphabet `Fin n`. -/
def toRows (T : BoundedSSYT n μ) : List (List (Fin n)) :=
  ofFn fun i : Fin (μ.colLen 0) => ofFn fun j : Fin (μ.rowLen i) =>
    ⟨T.val i j, T.entry_lt (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)⟩

/-- The defining formula of `TauCeti.BoundedSSYT.toRows`. -/
theorem toRows_def (T : BoundedSSYT n μ) :
    T.toRows = ofFn fun i : Fin (μ.colLen 0) => ofFn fun j : Fin (μ.rowLen i) =>
      ⟨T.val i j, T.entry_lt (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)⟩ := (rfl)

/-- The number of rows is the height of the first column. -/
@[simp]
theorem length_toRows (T : BoundedSSYT n μ) : T.toRows.length = μ.colLen 0 := by
  simp [toRows]

/-- The row lengths of a tableau are those of its shape. -/
@[simp]
theorem map_length_toRows (T : BoundedSSYT n μ) : T.toRows.map length = μ.rowLens := by
  simp [toRows, YoungDiagram.rowLens, ← ofFn_getElem_eq_map]

/-- A row of a tableau lists the entries of the corresponding row of cells. -/
@[simp]
theorem getElem_toRows (T : BoundedSSYT n μ) (i : ℕ) (hi : i < T.toRows.length) :
    T.toRows[i] = ofFn fun j : Fin (μ.rowLen i) =>
      ⟨T.val i j, T.entry_lt (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)⟩ := by
  simp [toRows]

/-- Each row has the length of the corresponding row of the shape; rows beyond the last one are
read as empty. -/
theorem length_getD_toRows (T : BoundedSSYT n μ) (i : ℕ) :
    (T.toRows.getD i []).length = μ.rowLen i :=
  YoungDiagram.length_getD_of_map_length_eq_rowLens T.map_length_toRows i

/-- **The entries of a tableau are read off its rows**: the entry in row `i` and column `j` is the
`j`-th letter of the `i`-th row. Outside the shape both sides vanish. -/
theorem getD_map_val_getD_toRows (T : BoundedSSYT n μ) (i j : ℕ) :
    ((T.toRows.getD i []).map Fin.val).getD j 0 = T.val i j := by
  by_cases h : (i, j) ∈ μ
  · have hi : i < T.toRows.length := by simpa using YoungDiagram.lt_colLen_zero_of_mem h
    have hj : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp h
    rw [getD_eq_getElem _ _ hi, getD_eq_getElem _ _ (by simpa using hj), getElem_map]
    simp only [getElem_toRows, List.getElem_ofFn]
  · rw [T.val.zeros h, getD_eq_default _ _ (by
      rw [length_map, length_getD_toRows]
      exact not_lt.mp (YoungDiagram.mem_iff_lt_rowLen.not.mp h))]

/-- The rows of a bounded tableau form a semistandard list of rows. -/
theorem isTableauRows_toRows (T : BoundedSSYT n μ) : T.toRows.IsTableauRows := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [toRows, mem_ofFn]
    rintro ⟨i, hi⟩
    have hpos : 0 < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)
    have := congrArg length hi
    simp only [length_ofFn, length_nil] at this
    omega
  · simp only [toRows, forall_mem_ofFn_iff]
    intro i
    refine sortedLE_iff_pairwise.mpr (pairwise_ofFn.mpr fun j k hjk => ?_)
    exact Fin.mk_le_mk.mpr (T.val.row_weak (Fin.lt_def.mp hjk)
      (YoungDiagram.mem_iff_lt_rowLen.mpr k.isLt))
  · refine Pairwise.isChain ?_
    simp only [toRows, pairwise_ofFn]
    intro i k hik
    refine ⟨by simpa using μ.rowLen_anti i k (Fin.le_def.mp hik.le), fun j hu hl => ?_⟩
    simp only [length_ofFn] at hu hl
    simpa using T.val.col_strict (Fin.lt_def.mp hik) (YoungDiagram.mem_iff_lt_rowLen.mpr hl)

/-- **The content of a tableau counts the letters of its rows.** -/
theorem count_flatten_toRows (T : BoundedSSYT n μ) (a : Fin n) :
    T.toRows.flatten.count a = SemistandardYoungTableau.content T.val a := by
  rw [count_flatten, SemistandardYoungTableau.content_apply,
    YoungDiagram.card_filter_cells μ _ le_rfl, toRows, map_ofFn, sum_ofFn]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, count_ofFn, Finset.card_filter, Finset.card_filter,
    ← Fin.sum_univ_eq_sum_range]
  simp [Fin.ext_iff]

/-- A bounded tableau is determined by its rows. -/
theorem toRows_injective : Function.Injective (toRows (n := n) (μ := μ)) := by
  intro T U h
  refine Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_)
  rw [← getD_map_val_getD_toRows, h, getD_map_val_getD_toRows]

/-! ### Decoding a list of rows -/

section ofRows

variable {rows : List (List (Fin n))}

/-- The `j`-th letter of the `i`-th row, for a cell `(i, j)` of `μ`, as a natural number. -/
private theorem getD_map_val_getD_eq (hshape : rows.map length = μ.rowLens) {i j : ℕ}
    (h : (i, j) ∈ μ) :
    ((rows.getD i []).map Fin.val).getD j 0 =
      ((rows.getD i [])[j]'(by
        rw [YoungDiagram.length_getD_of_map_length_eq_rowLens hshape]
        exact YoungDiagram.mem_iff_lt_rowLen.mp h)).val := by
  rw [getD_eq_getElem _ _ (by
    rw [length_map, YoungDiagram.length_getD_of_map_length_eq_rowLens hshape]
    exact YoungDiagram.mem_iff_lt_rowLen.mp h), getElem_map]

/-- The semistandard tableau whose rows are a semistandard list of rows with the row lengths of
`μ`: its entry in row `i` and column `j` is the `j`-th letter of the `i`-th row. -/
private def ofRowsSSYT (htab : rows.IsTableauRows) (hshape : rows.map length = μ.rowLens) :
    SemistandardYoungTableau μ where
  entry i j := ((rows.getD i []).map Fin.val).getD j 0
  row_weak' {i j₁ j₂} hj h := by
    have hi := YoungDiagram.lt_length_of_map_length_eq_rowLens hshape h
    have hs := pairwise_iff_getElem.mp (sortedLE_iff_pairwise.mp
      (htab.sortedLE _ (getD_eq_getElem rows [] hi ▸ getElem_mem hi)))
    rw [getD_map_val_getD_eq hshape h, getD_map_val_getD_eq hshape (μ.up_left_mem le_rfl hj.le h)]
    exact hs j₁ j₂ _ _ hj
  col_strict' {i₁ i₂ j} hi h := by
    have hi₂ := YoungDiagram.lt_length_of_map_length_eq_rowLens hshape h
    have habove := (pairwise_iff_getElem.mp htab.isChain.pairwise) i₁ i₂ (hi.trans hi₂) hi₂ hi
    rw [getD_map_val_getD_eq hshape h, getD_map_val_getD_eq hshape (μ.up_left_mem hi.le le_rfl h)]
    simp only [getD_eq_getElem _ _ hi₂, getD_eq_getElem _ _ (hi.trans hi₂)]
    exact habove.getElem_lt j _ _
  zeros' {i j} h := getD_eq_default _ _ (by
    rw [length_map, YoungDiagram.length_getD_of_map_length_eq_rowLens hshape]
    exact not_lt.mp (YoungDiagram.mem_iff_lt_rowLen.not.mp h))

private theorem ofRowsSSYT_apply (htab : rows.IsTableauRows)
    (hshape : rows.map length = μ.rowLens) (i j : ℕ) :
    ofRowsSSYT htab hshape i j = ((rows.getD i []).map Fin.val).getD j 0 := (rfl)

/-- The bounded tableau whose rows are a semistandard list of rows with the row lengths of `μ`. -/
private def ofRows (htab : rows.IsTableauRows) (hshape : rows.map length = μ.rowLens) :
    BoundedSSYT n μ :=
  ⟨ofRowsSSYT htab hshape, fun i j h => by
    rw [ofRowsSSYT_apply, getD_map_val_getD_eq hshape h]
    exact Fin.isLt _⟩

private theorem val_ofRows (htab : rows.IsTableauRows) (hshape : rows.map length = μ.rowLens) :
    (ofRows htab hshape).val = ofRowsSSYT htab hshape := (rfl)

/-- Reading the rows of a decoded tableau recovers the list of rows. -/
private theorem toRows_ofRows (htab : rows.IsTableauRows) (hshape : rows.map length = μ.rowLens) :
    (ofRows htab hshape).toRows = rows := by
  have hlen : rows.length = μ.colLen 0 := by simpa using congrArg length hshape
  refine ext_getElem (by simp [hlen]) fun i hi hi' => ?_
  have hrow := YoungDiagram.length_getD_of_map_length_eq_rowLens hshape i
  rw [getD_eq_getElem _ _ hi'] at hrow
  rw [getElem_toRows]
  refine ext_getElem (by simp [hrow]) fun j hj hj' => Fin.ext ?_
  have hcell : (i, j) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by simpa using hj)
  simp only [List.getElem_ofFn, val_ofRows, ofRowsSSYT_apply]
  rw [getD_map_val_getD_eq hshape hcell]
  simp only [getD_eq_getElem _ _ hi']

end ofRows

/-- A list of rows comes from a bounded tableau of shape `μ` exactly when it is a semistandard list
of rows with the row lengths of `μ`. -/
theorem exists_toRows_eq_iff {rows : List (List (Fin n))} :
    (∃ T : BoundedSSYT n μ, T.toRows = rows) ↔
      rows.IsTableauRows ∧ rows.map length = μ.rowLens := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T.isTableauRows_toRows, T.map_length_toRows⟩
  · rintro ⟨htab, hshape⟩
    exact ⟨ofRows htab hshape, toRows_ofRows htab hshape⟩

/-- Bounded tableaux of shape `μ` in the alphabet `Fin n` correspond to semistandard lists of rows
with letters in `Fin n` and the row lengths of `μ`. -/
noncomputable def rowsEquiv (n : ℕ) (μ : YoungDiagram) :
    BoundedSSYT n μ ≃
      {rows : List (List (Fin n)) // rows.IsTableauRows ∧ rows.map length = μ.rowLens} :=
  Equiv.ofBijective (fun T => ⟨T.toRows, exists_toRows_eq_iff.mp ⟨T, rfl⟩⟩)
    ⟨fun _ _ h => toRows_injective (congrArg Subtype.val h), fun rows =>
      (exists_toRows_eq_iff.mpr rows.property).imp fun _ h => Subtype.ext h⟩

/-- The forward row equivalence lists the rows of the tableau. -/
@[simp]
theorem rowsEquiv_apply_coe (T : BoundedSSYT n μ) :
    (rowsEquiv n μ T : List (List (Fin n))) = T.toRows := (rfl)

/-- Decoding a list of rows and reading its rows back recovers the list. -/
@[simp]
theorem toRows_rowsEquiv_symm
    (rows : {rows : List (List (Fin n)) // rows.IsTableauRows ∧ rows.map length = μ.rowLens}) :
    ((rowsEquiv n μ).symm rows).toRows = rows.val :=
  congrArg Subtype.val ((rowsEquiv n μ).apply_symm_apply rows)

/-- The tableau decoded from a list of rows has, in row `i` and column `j`, the `j`-th letter of
the `i`-th row. -/
theorem val_rowsEquiv_symm_apply
    (rows : {rows : List (List (Fin n)) // rows.IsTableauRows ∧ rows.map length = μ.rowLens})
    (i j : ℕ) :
    ((rowsEquiv n μ).symm rows).val i j = ((rows.val.getD i []).map Fin.val).getD j 0 := by
  rw [← getD_map_val_getD_toRows, toRows_rowsEquiv_symm]

/-! ### Tableaux of every shape -/

/-- Bounded tableaux of all shapes in the alphabet `Fin n` correspond to all semistandard lists of
rows with letters in `Fin n`; the shape of a tableau is given by the lengths of its rows. -/
noncomputable def sigmaRowsEquiv (n : ℕ) :
    (Σ μ : YoungDiagram, BoundedSSYT n μ) ≃
      {rows : List (List (Fin n)) // rows.IsTableauRows} :=
  Equiv.ofBijective (fun T => ⟨T.2.toRows, T.2.isTableauRows_toRows⟩)
    ⟨fun ⟨μ, T⟩ ⟨ν, U⟩ h => by
      have hrows : T.toRows = U.toRows := congrArg Subtype.val h
      obtain rfl : μ = ν := YoungDiagram.rowLen_injective <| funext fun i => by
        rw [← length_getD_toRows T, hrows, length_getD_toRows]
      rw [toRows_injective hrows],
    fun rows => by
      obtain ⟨T, hT⟩ := exists_toRows_eq_iff.mpr ⟨rows.property,
        (YoungDiagram.rowLens_ofRowLens_eq_self (hw := rows.property.sortedGE_map_length)
          fun x hx => by
            obtain ⟨row, hrow, rfl⟩ := mem_map.mp hx
            exact length_pos_iff.mpr fun h => rows.property.nil_notMem (h ▸ hrow)).symm⟩
      exact ⟨⟨_, T⟩, Subtype.ext hT⟩⟩

/-- The forward equivalence lists the rows of the tableau. -/
@[simp]
theorem sigmaRowsEquiv_apply_coe (T : Σ μ : YoungDiagram, BoundedSSYT n μ) :
    (sigmaRowsEquiv n T : List (List (Fin n))) = T.2.toRows := (rfl)

/-- Decoding a semistandard list of rows and reading its rows back recovers the list. -/
@[simp]
theorem toRows_sigmaRowsEquiv_symm (rows : {rows : List (List (Fin n)) // rows.IsTableauRows}) :
    ((sigmaRowsEquiv n).symm rows).2.toRows = rows.val :=
  congrArg Subtype.val ((sigmaRowsEquiv n).apply_symm_apply rows)

/-- The shape of the tableau decoded from a semistandard list of rows has the lengths of these
rows as its row lengths. -/
@[simp]
theorem rowLens_sigmaRowsEquiv_symm_fst
    (rows : {rows : List (List (Fin n)) // rows.IsTableauRows}) :
    ((sigmaRowsEquiv n).symm rows).1.rowLens = rows.val.map length := by
  rw [← map_length_toRows, toRows_sigmaRowsEquiv_symm]

/-! ### Schensted insertion -/

/-- **Schensted row insertion** `T ← x` of a letter into a bounded tableau, carried out on the
rows of the tableau by `TauCeti.rowInsert`: a bounded tableau whose shape is that of `T` with one
more cell. -/
noncomputable def rowInsert (T : BoundedSSYT n μ) (x : Fin n) :
    Σ ν : YoungDiagram, BoundedSSYT n ν :=
  (sigmaRowsEquiv n).symm ⟨TauCeti.rowInsert x T.toRows, T.isTableauRows_toRows.rowInsert x⟩

/-- The rows of `T ← x` are obtained from those of `T` by row insertion. -/
@[simp]
theorem toRows_rowInsert (T : BoundedSSYT n μ) (x : Fin n) :
    (T.rowInsert x).2.toRows = TauCeti.rowInsert x T.toRows :=
  toRows_sigmaRowsEquiv_symm _

/-- **The shape of `T ← x`**: the row `TauCeti.rowInsertIndex x T.toRows` gains one cell and every
other row keeps its length. -/
theorem rowLen_rowInsert_fst (T : BoundedSSYT n μ) (x : Fin n) (i : ℕ) :
    (T.rowInsert x).1.rowLen i =
      μ.rowLen i + if i = TauCeti.rowInsertIndex x T.toRows then 1 else 0 := by
  rw [← length_getD_toRows, toRows_rowInsert, length_getD_rowInsert, length_getD_toRows]

/-- **The content of `T ← x`** is the content of `T` with one more occurrence of the letter `x`. -/
theorem content_rowInsert_snd (T : BoundedSSYT n μ) (x : Fin n) (a : Fin n) :
    SemistandardYoungTableau.content (T.rowInsert x).2.val a =
      SemistandardYoungTableau.content T.val a + if x = a then 1 else 0 := by
  rw [← count_flatten_toRows, ← count_flatten_toRows, toRows_rowInsert,
    (flatten_rowInsert_perm x T.toRows).count_eq, count_cons]
  simp

end TauCeti.BoundedSSYT
