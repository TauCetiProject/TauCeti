/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.Schensted.FillingRows
import TauCeti.Combinatorics.Young.Schensted.Shape

/-!
# Semistandard tableaux as lists of rows

`TauCeti.BoundedSSYT.toRows` lists the entries of a semistandard tableau in the alphabet
`{0, …, n - 1}` row by row, from top to bottom and from left to right. These lists of rows are the
ones on which row insertion acts, those satisfying `List.IsTableauRows`, with letters in `Fin n`;
the tableaux of shape `μ` correspond to those with the row lengths of `μ`
(`TauCeti.BoundedSSYT.rowsEquiv`). For standard tableaux see
`TauCeti.StandardYoungTableau.rowsEquiv`.

## Main definitions

* `TauCeti.BoundedSSYT.toRows`: the rows of a semistandard tableau.
* `TauCeti.BoundedSSYT.rowsEquiv`: semistandard tableaux of shape `μ` correspond to the lists of
  tableau rows with the row lengths of `μ`.

## Main results

* `TauCeti.BoundedSSYT.exists_toRows_eq_iff`: the lists of rows of semistandard tableaux of any
  shape are the lists of tableau rows.
* `TauCeti.BoundedSSYT.count_flatten_toRows`: the number of occurrences of a letter in the rows is
  its multiplicity in the content of the tableau.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 1.1.
-/

public section

namespace TauCeti.BoundedSSYT

open List YoungDiagram

variable {n : ℕ} {μ : YoungDiagram}

/-- The rows of a semistandard tableau in the alphabet `{0, …, n - 1}`, listed from top to bottom,
each read from left to right. -/
def toRows (T : BoundedSSYT n μ) : List (List (Fin n)) :=
  fillingRows fun c => ⟨T.val c.val.1 c.val.2, T.entry_lt c.property⟩

/-- The rows of a semistandard tableau are those of the filling of the cells by its entries. -/
theorem toRows_def (T : BoundedSSYT n μ) :
    T.toRows = fillingRows fun c => ⟨T.val c.val.1 c.val.2, T.entry_lt c.property⟩ := (rfl)

/-- The number of rows is the height of the first column. -/
@[simp]
theorem length_toRows (T : BoundedSSYT n μ) : T.toRows.length = μ.colLen 0 :=
  length_fillingRows _

/-- The row lengths of a semistandard tableau are those of its shape. -/
@[simp]
theorem map_length_toRows (T : BoundedSSYT n μ) : T.toRows.map length = μ.rowLens :=
  map_length_fillingRows _

/-- Row `i` lists the entries of the cells `(i, j)` in the order of the columns. -/
@[simp]
theorem getElem_toRows (T : BoundedSSYT n μ) (i : ℕ) (hi : i < T.toRows.length) :
    T.toRows[i] = ofFn fun j : Fin (μ.rowLen i) =>
      ⟨T.val i j, T.entry_lt (mem_iff_lt_rowLen.mpr j.isLt)⟩ :=
  getElem_fillingRows _ i hi

/-- The row of index `i`, read as empty beyond the last row, has as many entries as the row of the
shape. -/
@[simp]
theorem length_getD_getElem?_toRows (T : BoundedSSYT n μ) (i : ℕ) :
    (T.toRows[i]?.getD []).length = μ.rowLen i :=
  length_getD_getElem?_fillingRows _ i

/-- The entry at position `(i, j)` in the rows of a semistandard tableau is its entry in the cell
`(i, j)`. -/
@[simp]
theorem getElem?_getD_getElem?_toRows (T : BoundedSSYT n μ) (c : ↥μ.cells) :
    (T.toRows[c.val.1]?.getD [])[c.val.2]? = some ⟨T.val c.val.1 c.val.2, T.entry_lt c.property⟩ :=
  getElem?_getD_getElem?_fillingRows _ c

/-- **Semistandard tableaux of shape `μ` are the lists of tableau rows with the row lengths of
`μ`.** -/
def rowsEquiv (n : ℕ) (μ : YoungDiagram) :
    BoundedSSYT n μ ≃
      {rows : List (List (Fin n)) // rows.IsTableauRows ∧ rows.map length = μ.rowLens} :=
  (pPartitionEquiv (fun _ _ => bottomUpLabel_lt_of_row)
    fun _ _ _ => bottomUpLabel_lt_of_lt).trans <|
  ((fillingRowsEquiv μ (Fin n)).subtypeEquiv fun f => by
    rw [fillingRowsEquiv_apply_coe, isTableauRows_fillingRows_iff]).trans <|
  (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans <| Equiv.subtypeEquivRight fun _ => and_comm

/-- `TauCeti.BoundedSSYT.rowsEquiv` sends a tableau to its rows. -/
@[simp]
theorem rowsEquiv_apply_coe (T : BoundedSSYT n μ) :
    (rowsEquiv n μ T : List (List (Fin n))) = T.toRows :=
  (fillingRowsEquiv_apply_coe _).trans <|
    congrArg fillingRows (funext (coe_pPartitionEquiv_apply _ _ T))

/-- The rows of a semistandard tableau are weakly increasing, with strictly increasing columns. -/
theorem isTableauRows_toRows (T : BoundedSSYT n μ) : T.toRows.IsTableauRows :=
  rowsEquiv_apply_coe T ▸ (rowsEquiv n μ T).property.1

/-- The rows of the tableau with given rows are these rows. -/
@[simp]
theorem toRows_rowsEquiv_symm
    (rows : {rows : List (List (Fin n)) // rows.IsTableauRows ∧ rows.map length = μ.rowLens}) :
    ((rowsEquiv n μ).symm rows).toRows = rows.val := by
  rw [← rowsEquiv_apply_coe, Equiv.apply_symm_apply]

/-- Two semistandard tableaux have the same rows if and only if they are equal. -/
@[simp]
theorem toRows_inj {T U : BoundedSSYT n μ} : T.toRows = U.toRows ↔ T = U := by
  rw [← rowsEquiv_apply_coe, ← rowsEquiv_apply_coe, Subtype.val_inj, Equiv.apply_eq_iff_eq]

/-- A semistandard tableau is determined by its rows. -/
theorem toRows_injective : Function.Injective (toRows (n := n) (μ := μ)) :=
  fun _ _ => toRows_inj.mp

/-- **A list of rows comes from a semistandard tableau** of some shape if and only if it is a list
of tableau rows. -/
theorem exists_toRows_eq_iff {rows : List (List (Fin n))} :
    (∃ (μ : YoungDiagram) (T : BoundedSSYT n μ), T.toRows = rows) ↔ rows.IsTableauRows :=
  ⟨fun ⟨_, T, h⟩ => h ▸ T.isTableauRows_toRows, fun h =>
    ⟨_, _, toRows_rowsEquiv_symm ⟨rows, h, (rowLens_tableauShape rows h).symm⟩⟩⟩

/-- The tableau with given rows has the entry `rows[i][j]` in the cell `(i, j)`. -/
@[simp]
theorem val_rowsEquiv_symm_apply
    (rows : {rows : List (List (Fin n)) // rows.IsTableauRows ∧ rows.map length = μ.rowLens})
    {i j : ℕ} (h : (i, j) ∈ μ) :
    ((rowsEquiv n μ).symm rows).val i j =
      (rows.val[i]'(lt_length_of_map_length_eq_rowLens rows.property.2 h))[j]'
        (lt_length_getElem_of_map_length_eq_rowLens rows.property.2 h) :=
  (coe_pPartitionEquiv_symm_apply _ _ _ ⟨(i, j), h⟩).trans <|
    congrArg Fin.val (fillingRowsEquiv_symm_apply ⟨rows.val, rows.property.2⟩ ⟨(i, j), h⟩)

/-- The number of occurrences of a letter in the rows of a semistandard tableau is its multiplicity
in the content of the tableau. -/
@[simp]
theorem count_flatten_toRows (T : BoundedSSYT n μ) (a : Fin n) :
    T.toRows.flatten.count a = T.val.content a := by
  rw [← Multiset.coe_count, toRows, coe_flatten_fillingRows, Multiset.count_map,
    SemistandardYoungTableau.content_apply, ← Finset.filter_val, Finset.card_val,
    Finset.univ_eq_attach]
  simp only [Fin.ext_iff, eq_comm (a := (a : ℕ)), Finset.card_map, Finset.card_attach,
    Finset.filter_attach (fun c : ℕ × ℕ => T.val c.1 c.2 = a)]

end TauCeti.BoundedSSYT
