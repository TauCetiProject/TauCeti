/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.CellPoset
public import TauCeti.Combinatorics.Young.Schensted.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Fillings of a Young diagram as lists of rows

A filling of the cells of a Young diagram `μ` with entries in a type `α` is a function
`↥μ.cells → α`. Its rows, listed from top to bottom and each read from left to right, form a list
of lists whose lengths are the row lengths of `μ`, and every such list of lists comes from exactly
one filling. The rows are those of a semistandard tableau, in the sense of `List.IsTableauRows`,
exactly when the filling increases weakly along the rows and strictly down the columns, which is to
say that it is a P-partition of the poset of cells (`TauCeti.IsPPartition`).

Row insertion acts on lists of rows, whereas standard and semistandard Young tableaux are functions
on cells; this file is the common part of the translation between the two.

## Main definitions

* `YoungDiagram.fillingRows`: the rows of a filling.
* `YoungDiagram.fillingRowsEquiv`: fillings of `μ` correspond to the lists of rows with the row
  lengths of `μ`.

## Main results

* `YoungDiagram.isTableauRows_fillingRows_iff`: the rows form a semistandard tableau if and only if
  the filling is a P-partition for the labelling `YoungDiagram.bottomUpLabel`.
* `YoungDiagram.coe_flatten_fillingRows`: the entries of the rows are the values of the filling.
-/

public section

namespace YoungDiagram

open List

variable {μ : YoungDiagram} {α : Type*}

/-- The rows of a filling of a Young diagram, listed from top to bottom, each read from left to
right. -/
def fillingRows (f : ↥μ.cells → α) : List (List α) :=
  ofFn fun i : Fin (μ.colLen 0) => ofFn fun j : Fin (μ.rowLen i) =>
    f ⟨(i, j), mem_iff_lt_rowLen.mpr j.isLt⟩

/-- Row `i` of a filling lists its values on the cells `(i, j)`, for `j < μ.rowLen i`. -/
theorem fillingRows_def (f : ↥μ.cells → α) :
    fillingRows f = ofFn fun i : Fin (μ.colLen 0) => ofFn fun j : Fin (μ.rowLen i) =>
      f ⟨(i, j), mem_iff_lt_rowLen.mpr j.isLt⟩ := (rfl)

/-- The number of rows is the height of the first column. -/
@[simp]
theorem length_fillingRows (f : ↥μ.cells → α) : (fillingRows f).length = μ.colLen 0 := by
  simp [fillingRows]

/-- The row lengths of a filling are those of its shape. -/
@[simp]
theorem map_length_fillingRows (f : ↥μ.cells → α) : (fillingRows f).map length = μ.rowLens := by
  simp [fillingRows, rowLens, ← ofFn_getElem_eq_map]

/-- Row `i` of a filling lists its values on the cells `(i, j)` in the order of the columns. -/
@[simp]
theorem getElem_fillingRows (f : ↥μ.cells → α) (i : ℕ) (hi : i < (fillingRows f).length) :
    (fillingRows f)[i] = ofFn fun j : Fin (μ.rowLen i) =>
      f ⟨(i, j), mem_iff_lt_rowLen.mpr j.isLt⟩ := by
  simp [fillingRows]

/-- The row of index `i`, read as empty beyond the last row, has as many entries as the row of the
shape. -/
@[simp]
theorem length_getD_getElem?_fillingRows (f : ↥μ.cells → α) (i : ℕ) :
    ((fillingRows f)[i]?.getD []).length = μ.rowLen i := by
  rw [← getD_eq_getElem?_getD, ← getD_map (fillingRows f) [] length, map_length_fillingRows]
  exact getD_rowLens μ i

/-- Looking up the coordinates of a cell in the rows of a filling recovers its value there. -/
@[simp]
theorem getElem?_getD_getElem?_fillingRows (f : ↥μ.cells → α) (c : ↥μ.cells) :
    ((fillingRows f)[c.val.1]?.getD [])[c.val.2]? = some (f c) := by
  have hi : c.val.1 < (fillingRows f).length := by simpa using μ.lt_colLen_zero_of_mem c.property
  have hj : c.val.2 < μ.rowLen c.val.1 := mem_iff_lt_rowLen.mp c.property
  rw [getElem?_eq_getElem hi]
  simp [hj]

/-- A list of rows with the row lengths of `μ` has a row for the row of every cell of `μ`. -/
theorem lt_length_of_map_length_eq_rowLens {rows : List (List α)}
    (h : rows.map length = μ.rowLens) {i j : ℕ} (hc : (i, j) ∈ μ) : i < rows.length := by
  simpa [← length_map (f := length), h] using μ.lt_colLen_zero_of_mem hc

/-- In a list of rows with the row lengths of `μ`, each row has the length of that row of `μ`. -/
theorem length_getElem_of_map_length_eq_rowLens {rows : List (List α)}
    (h : rows.map length = μ.rowLens) {i : ℕ} (hi : i < rows.length) :
    rows[i].length = μ.rowLen i := by
  rw [← getElem_map length (h := by simpa using hi), getElem_of_eq h, get_rowLens]

/-- In a list of rows with the row lengths of `μ`, the row of a cell of `μ` reaches that cell. -/
theorem lt_length_getElem_of_map_length_eq_rowLens {rows : List (List α)}
    (h : rows.map length = μ.rowLens) {i j : ℕ} (hc : (i, j) ∈ μ) :
    j < (rows[i]'(lt_length_of_map_length_eq_rowLens h hc)).length := by
  rw [length_getElem_of_map_length_eq_rowLens h]
  exact mem_iff_lt_rowLen.mp hc

/-- **Fillings of `μ` are the lists of rows with the row lengths of `μ`.** The filling with a given
list of rows has the entry `rows[i][j]` in the cell `(i, j)`. -/
def fillingRowsEquiv (μ : YoungDiagram) (α : Type*) :
    (↥μ.cells → α) ≃ {rows : List (List α) // rows.map length = μ.rowLens} where
  toFun f := ⟨fillingRows f, map_length_fillingRows f⟩
  invFun rows c :=
    (rows.val[c.val.1]'(lt_length_of_map_length_eq_rowLens rows.property c.property))[c.val.2]'
      (lt_length_getElem_of_map_length_eq_rowLens rows.property c.property)
  left_inv f := funext fun c => by simp
  right_inv rows := Subtype.ext <| by
    have hlen : rows.val.length = μ.colLen 0 := by simpa using congrArg length rows.property
    refine ext_getElem (by simp [hlen]) fun i _ hi => ?_
    rw [getElem_fillingRows]
    exact ext_getElem (by simp [length_getElem_of_map_length_eq_rowLens rows.property hi])
      fun j _ _ => by rw [List.getElem_ofFn]

/-- `YoungDiagram.fillingRowsEquiv` sends a filling to its rows. -/
@[simp]
theorem fillingRowsEquiv_apply_coe (f : ↥μ.cells → α) :
    (fillingRowsEquiv μ α f : List (List α)) = fillingRows f := (rfl)

/-- The filling with given rows has the entry `rows[i][j]` in the cell `(i, j)`. -/
@[simp]
theorem fillingRowsEquiv_symm_apply (rows : {rows : List (List α) // rows.map length = μ.rowLens})
    (c : ↥μ.cells) : (fillingRowsEquiv μ α).symm rows c =
      (rows.val[c.val.1]'(lt_length_of_map_length_eq_rowLens rows.property c.property))[c.val.2]'
        (lt_length_getElem_of_map_length_eq_rowLens rows.property c.property) := (rfl)

/-- The rows of the filling with given rows are these rows. -/
@[simp]
theorem fillingRows_fillingRowsEquiv_symm
    (rows : {rows : List (List α) // rows.map length = μ.rowLens}) :
    fillingRows ((fillingRowsEquiv μ α).symm rows) = rows.val :=
  congrArg Subtype.val ((fillingRowsEquiv μ α).apply_symm_apply rows)

/-- A filling is determined by its rows. -/
theorem fillingRows_injective : Function.Injective (fillingRows (μ := μ) (α := α)) :=
  Subtype.val_injective.comp (fillingRowsEquiv μ α).injective

/-- Two fillings have the same rows if and only if they are equal. -/
@[simp]
theorem fillingRows_inj {f g : ↥μ.cells → α} : fillingRows f = fillingRows g ↔ f = g :=
  fillingRows_injective.eq_iff

/-- **The rows of a filling form a semistandard tableau** if and only if the filling is a
P-partition of the cells for the bottom-up labelling, that is, if and only if it increases weakly
along the rows and strictly down the columns. -/
theorem isTableauRows_fillingRows_iff [Preorder α] {f : ↥μ.cells → α} :
    (fillingRows f).IsTableauRows ↔ TauCeti.IsPPartition bottomUpLabel f := by
  refine ⟨fun h => ?_, fun h => ⟨?_, ?_, Pairwise.isChain ?_⟩⟩
  · refine isPPartition_of_rows_cols (fun _ _ => bottomUpLabel_lt_of_row) ?_ ?_
    · rintro ⟨⟨i, j⟩, hc⟩ ⟨⟨_, k⟩, hd⟩ rfl hjk
      have hi : i < (fillingRows f).length := by simpa using μ.lt_colLen_zero_of_mem hc
      have hs := h.sortedLE _ (getElem_mem hi)
      rw [getElem_fillingRows, sortedLE_ofFn_iff] at hs
      exact hs (a := ⟨j, mem_iff_lt_rowLen.mp hc⟩) (b := ⟨k, mem_iff_lt_rowLen.mp hd⟩) hjk.le
    · rintro ⟨⟨i, j⟩, hc⟩ ⟨⟨k, _⟩, hd⟩ rfl hik
      have hk : k < (fillingRows f).length := by simpa using μ.lt_colLen_zero_of_mem hd
      have habove := pairwise_iff_getElem.mp h.isChain.pairwise i k (hik.trans hk) hk hik
      simpa using habove.getElem_rel j (by simpa using mem_iff_lt_rowLen.mp hc)
        (by simpa using mem_iff_lt_rowLen.mp hd)
  · simp only [fillingRows, mem_ofFn, not_exists]
    intro i hi
    have := congrArg length hi
    rw [length_ofFn, length_nil, rowLen_eq_zero_iff] at this
    omega
  · simp only [fillingRows, forall_mem_ofFn_iff, sortedLE_ofFn_iff]
    exact fun i j k hjk => h.monotone (Subtype.mk_le_mk.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, hjk⟩))
  · rw [fillingRows, pairwise_ofFn]
    refine fun i k hik => ⟨by simpa using μ.rowLen_anti i k hik.le, fun j _ _ => ?_⟩
    simpa using h.lt (Subtype.mk_lt_mk.mpr (Prod.mk_lt_mk_iff_left.mpr hik))
      (bottomUpLabel_lt_of_lt hik)

/-- The entries in the rows of a filling are its values on the cells, with multiplicity. -/
theorem coe_flatten_fillingRows (f : ↥μ.cells → α) :
    ((fillingRows f).flatten : Multiset α) = Finset.univ.val.map f := by
  let e : (Σ i : Fin (μ.colLen 0), Fin (μ.rowLen i)) ≃ ↥μ.cells :=
    { toFun x := ⟨(x.1, x.2), mem_iff_lt_rowLen.mpr x.2.isLt⟩
      invFun c := ⟨⟨c.val.1, μ.lt_colLen_zero_of_mem c.property⟩,
        ⟨c.val.2, mem_iff_lt_rowLen.mp c.property⟩⟩ }
  have hsum {ι : Type} [Fintype ι] (g : ι → α) : ∑ x, {g x} = Finset.univ.val.map g :=
    Multiset.bind_singleton _ g
  rw [← hsum, ← e.sum_comp, Fintype.sum_sigma, ← Multiset.coe_join, fillingRows]
  simp [hsum, Multiset.join, List.sum_ofFn, List.map_ofFn, e, Function.comp_def, Fin.univ_val_map]

end YoungDiagram
