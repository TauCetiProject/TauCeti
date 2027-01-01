/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.FillingRows
import TauCeti.Combinatorics.Young.StandardTableau.Order

/-!
# Standard tableaux as lists of rows

`StandardYoungTableau.toRows` lists the entries of a standard tableau from left to right in each
row, with the rows ordered from top to bottom. These rows satisfy `List.IsTableauRows`, have the
prescribed shape, and contain every label exactly once. Conversely, these three properties
characterize the lists arising from standard tableaux, giving `StandardYoungTableau.rowsEquiv`.
The rows of a tableau `T` are the rows `YoungDiagram.fillingRows T` of its labeling of the cells.

This connects bijective cell labelings with the list representation used by Schensted insertion.
In particular, an insertion tableau containing each label once can be read as a standard tableau
without changing its entries or its shape. Empty shapes are included.

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Sections 1.1 and 4.1.
* B. E. Sagan, *The Symmetric Group*, second edition, Springer GTM 203 (2001), Section 3.1.
-/

public section

namespace TauCeti.StandardYoungTableau

open List

variable {μ : YoungDiagram}

/-- The rows of a standard tableau, listed from top to bottom and left to right. -/
def toRows (T : StandardYoungTableau μ) : List (List (Fin μ.card)) :=
  YoungDiagram.fillingRows T

/-- The row representation of a standard tableau lists the rows of its labeling of the cells. -/
theorem toRows_def (T : StandardYoungTableau μ) : T.toRows = YoungDiagram.fillingRows T := (rfl)

/-- The number of rows is the height of the first column. -/
@[simp]
theorem length_toRows (T : StandardYoungTableau μ) : T.toRows.length = μ.colLen 0 := by
  simp [toRows]

/-- The row lengths of a standard tableau agree with its shape. -/
@[simp]
theorem map_length_toRows (T : StandardYoungTableau μ) : T.toRows.map length = μ.rowLens :=
  YoungDiagram.map_length_fillingRows T

/-- Reading a row in its natural column order recovers its entries. -/
@[simp]
theorem getElem_toRows (T : StandardYoungTableau μ) (i : ℕ) (hi : i < T.toRows.length) :
    T.toRows[i] = ofFn fun j : Fin (μ.rowLen i) =>
      T ⟨(i, j), YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt⟩ := by
  simp [toRows]

/-- Reading a row beyond the shape gives length zero; otherwise it has the shape's row length. -/
@[simp]
theorem length_getD_getElem?_toRows (T : StandardYoungTableau μ) (i : ℕ) :
    (T.toRows[i]?.getD []).length = μ.rowLen i :=
  YoungDiagram.length_getD_getElem?_fillingRows T i

/-- Looking up the coordinates of a cell in the row representation recovers its label. -/
@[simp]
theorem getElem?_getD_getElem?_toRows (T : StandardYoungTableau μ) (c : ↥μ.cells) :
    (T.toRows[c.val.1]?.getD [])[c.val.2]? = some (T c) :=
  YoungDiagram.getElem?_getD_getElem?_fillingRows T c

/-- A standard tableau's row representation is a semistandard tableau. -/
theorem isTableauRows_toRows (T : StandardYoungTableau μ) : T.toRows.IsTableauRows := by
  have hT : StrictMono T := fun c d h => by
    simpa only [toTableau_apply] using T.strictMono_toTableau h
  exact YoungDiagram.isTableauRows_fillingRows_iff.mpr ⟨hT.monotone, fun _ _ h _ => hT h⟩

/-- The rows contain each label exactly once. -/
theorem flatten_toRows_perm (T : StandardYoungTableau μ) :
    T.toRows.flatten.Perm (finRange μ.card) := by
  rw [← Multiset.coe_eq_coe, toRows, YoungDiagram.coe_flatten_fillingRows, ← Finset.val_univ_fin]
  exact (Multiset.bijective_iff_map_univ_eq_univ T).mp T.bijective

/-- The first row of the row representation containing a label is the row of that label. -/
@[simp]
theorem findIdx?_mem_toRows (T : StandardYoungTableau μ) (l : Fin μ.card) :
    T.toRows.findIdx? (fun row => l ∈ row) = some (YoungTableau.rowIndex T.toTableau l) := by
  obtain ⟨c, rfl⟩ := T.surjective l
  have hmem (i : ℕ) (hi : i < T.toRows.length) : T c ∈ T.toRows[i] ↔ i = c.val.1 := by
    rw [getElem_toRows, mem_ofFn]
    constructor
    · rintro ⟨j, hj⟩
      exact congrArg (fun d : ↥μ.cells => d.val.1) (T.injective hj)
    · rintro rfl
      exact ⟨⟨c.val.2, YoungDiagram.mem_iff_lt_rowLen.mp c.property⟩, rfl⟩
  have hlt : c.val.1 < T.toRows.length := by simpa using μ.lt_colLen_zero_of_mem c.property
  rw [findIdx?_eq_some_iff_getElem, show YoungTableau.rowIndex T.toTableau (T c) = c.val.1 from
    YoungTableau.rowIndex_apply T.toTableau c]
  exact ⟨hlt, by simpa using (hmem _ hlt).mpr rfl,
    fun j hj => by
      rw [decide_eq_true_iff, hmem j (hj.trans hlt)]
      omega⟩

/-- The row representation determines a standard tableau. -/
theorem toRows_injective : Function.Injective (toRows (μ := μ)) :=
  YoungDiagram.fillingRows_injective.comp DFunLike.coe_injective

/-- A list of rows comes from a standard tableau exactly when it is a semistandard tableau
of the given shape containing each label exactly once. -/
theorem exists_toRows_eq_iff {rows : List (List (Fin μ.card))} :
    (∃ T : StandardYoungTableau μ, T.toRows = rows) ↔
      rows.IsTableauRows ∧ rows.map length = μ.rowLens ∧
        rows.flatten.Perm (finRange μ.card) := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T.isTableauRows_toRows, T.map_length_toRows, T.flatten_toRows_perm⟩
  · rintro ⟨htab, hshape, hcontent⟩
    obtain ⟨f, rfl⟩ : ∃ f : ↥μ.cells → Fin μ.card, YoungDiagram.fillingRows f = rows :=
      ⟨_, YoungDiagram.fillingRows_fillingRowsEquiv_symm ⟨rows, hshape⟩⟩
    rw [← Multiset.coe_eq_coe, YoungDiagram.coe_flatten_fillingRows, ← Finset.val_univ_fin]
      at hcontent
    have hbij := (Multiset.bijective_iff_map_univ_eq_univ f).mpr hcontent
    -- A bijective P-partition of the cells is the inverse of a linear extension.
    have hmono : StrictMono (Equiv.ofBijective f hbij).symm.symm := by
      rw [Equiv.symm_symm, Equiv.coe_ofBijective]
      exact (YoungDiagram.isTableauRows_fillingRows_iff.mp htab).monotone.strictMono_of_injective
        hbij.injective
    refine ⟨linearExtensionEquiv.symm ⟨(Equiv.ofBijective f hbij).symm, hmono⟩, ?_⟩
    refine congrArg YoungDiagram.fillingRows (funext fun c => ?_)
    rw [← toTableau_apply, toTableau_linearExtensionEquiv_symm_apply, Equiv.symm_symm,
      Equiv.ofBijective_apply]

/-- Standard tableaux of shape `μ` correspond to semistandard lists of rows of that shape
containing every label exactly once. -/
noncomputable def rowsEquiv (μ : YoungDiagram) :
    StandardYoungTableau μ ≃ {rows : List (List (Fin μ.card)) //
      rows.IsTableauRows ∧ rows.map length = μ.rowLens ∧
        rows.flatten.Perm (finRange μ.card)} :=
  Equiv.ofBijective
    (fun T => ⟨T.toRows, exists_toRows_eq_iff.mp ⟨T, rfl⟩⟩)
    ⟨fun _ _ h => toRows_injective (congrArg Subtype.val h), fun rows =>
      (exists_toRows_eq_iff.mpr rows.property).imp fun _ h => Subtype.ext h⟩

/-- The forward row equivalence lists the entries of the tableau by rows. -/
@[simp]
theorem rowsEquiv_apply_coe (T : StandardYoungTableau μ) :
    (rowsEquiv μ T : List (List (Fin μ.card))) = T.toRows := (rfl)

/-- Decoding a valid row list and reading it back recovers that list. -/
@[simp]
theorem toRows_rowsEquiv_symm (rows : {rows : List (List (Fin μ.card)) //
    rows.IsTableauRows ∧ rows.map length = μ.rowLens ∧
      rows.flatten.Perm (finRange μ.card)}) :
    ((rowsEquiv μ).symm rows).toRows = rows.val :=
  congrArg Subtype.val ((rowsEquiv μ).apply_symm_apply rows)

/-- The tableau decoded from a valid row list labels each cell by the entry in its row and
column. -/
@[simp]
theorem rowsEquiv_symm_apply (rows : {rows : List (List (Fin μ.card)) //
    rows.IsTableauRows ∧ rows.map length = μ.rowLens ∧
      rows.flatten.Perm (finRange μ.card)}) (c : ↥μ.cells) :
    (rowsEquiv μ).symm rows c =
      (rows.val[c.val.1]'(YoungDiagram.lt_length_of_map_length_eq_rowLens rows.property.2.1
        c.property))[c.val.2]'(YoungDiagram.lt_length_getElem_of_map_length_eq_rowLens
          rows.property.2.1 c.property) := by
  rw [← YoungDiagram.fillingRowsEquiv_symm_apply ⟨rows.val, rows.property.2.1⟩ c]
  refine congrFun ((Equiv.eq_symm_apply _).mpr (Subtype.ext ?_)) c
  rw [YoungDiagram.fillingRowsEquiv_apply_coe, ← toRows_def, toRows_rowsEquiv_symm]

end TauCeti.StandardYoungTableau
