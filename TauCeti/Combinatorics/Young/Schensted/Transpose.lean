/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.DualRowInsertion
public import TauCeti.Data.List.Transpose

/-!
# Transposing tableaux given by their rows

For a list of rows of weakly decreasing lengths, `List.transpose` exchanges two conditions: that
consecutive entries of each row are related by `r`, and that every row sits on top of the next one
when columns are compared by `r` (`List.isChain_isRowAboveBy_transpose`,
`List.isChain_of_mem_transpose`). So the transpose of a tableau, whose rows weakly increase and
whose columns strictly increase, is a dual tableau, whose rows strictly increase and whose columns
weakly increase (`List.IsTableauRows.transpose`), and conversely
(`List.IsDualTableauRows.transpose`). Transposing twice gives back the tableau, so the dual tableaux
are exactly the transposes of the tableaux (`List.isDualTableauRows_iff_exists_transpose_eq`).

## References

* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. `List.IsTableauRows.transpose` and
  `List.IsTableauRows.transpose_transpose` are, for tableaux with distinct entries, its
  `EnumerativeCombinatorics.isDistinctTableau_transpose` and
  `EnumerativeCombinatorics.transpose_transpose_of_isDistinctTableau` in
  `EnumerativeCombinatorics/YoungTableau/RowColumnInsertion.lean`.
-/

public section

namespace List

variable {α : Type*} {r : α → α → Prop} {L : List (List α)}

/-- If consecutive entries of each row are related by `r`, and the row lengths weakly decrease, then
in the transpose every row sits on top of the next one, for the comparison `r`. -/
theorem isChain_isRowAboveBy_transpose (hlen : (L.map length).SortedGE)
    (h : ∀ row ∈ L, row.IsChain r) : L.transpose.IsChain (IsRowAboveBy r) := by
  refine isChain_isRowAboveBy_iff_getD.mpr fun j => isRowAboveBy_iff_getElem?.mpr fun i b hb => ?_
  rw [getElem?_getD_transpose hlen] at hb ⊢
  obtain ⟨hj, rfl⟩ := getElem?_eq_some_iff.mp hb
  exact ⟨_, getElem?_eq_getElem (Nat.lt_of_succ_lt hj),
    isChain_iff_getElem.mp (getD_of_forall_mem .nil h i) j hj⟩

/-- If every row sits on top of the next one, for the comparison `r`, then consecutive entries of
each row of the transpose are related by `r`. -/
theorem isChain_of_mem_transpose (h : L.IsChain (IsRowAboveBy r)) {row : List α}
    (hrow : row ∈ L.transpose) : row.IsChain r := by
  obtain ⟨j, hj, rfl⟩ := getElem_of_mem hrow
  refine isChain_iff_getElem.mpr fun i hi => ?_
  have hentry (i : ℕ) : L.transpose[j][i]? = (L.getD i [])[j]? := by
    rw [← getD_eq_getElem _ [] hj, getElem?_getD_transpose h.sortedGE_map_length_of_isRowAboveBy]
  obtain ⟨a, ha, hab⟩ := isRowAboveBy_iff_getElem?.mp (h.isRowAboveBy_getD i) j _
    ((hentry (i + 1)).symm.trans (getElem?_eq_getElem hi))
  obtain ⟨_, rfl⟩ := getElem?_eq_some_iff.mp ((hentry i).trans ha)
  exact hab

variable [Preorder α]

/-- **The transpose of a tableau is a dual tableau.** -/
theorem IsTableauRows.transpose (h : L.IsTableauRows) : L.transpose.IsDualTableauRows where
  nil_notMem := nil_notMem_transpose L
  sortedLT _ hrow := (isChain_of_mem_transpose h.isChain hrow).sortedLT
  isChain := isChain_isRowAboveBy_transpose h.sortedGE_map_length
    fun row hrow => (h.sortedLE row hrow).isChain

/-- **The transpose of a dual tableau is a tableau.** -/
theorem IsDualTableauRows.transpose (h : L.IsDualTableauRows) : L.transpose.IsTableauRows where
  nil_notMem := nil_notMem_transpose L
  sortedLE _ hrow := (isChain_of_mem_transpose h.isChain hrow).sortedLE
  isChain := isChain_isRowAboveBy_transpose h.sortedGE_map_length
    fun row hrow => (h.sortedLT row hrow).isChain

/-- Transposing a tableau twice gives it back. -/
theorem IsTableauRows.transpose_transpose (h : L.IsTableauRows) : L.transpose.transpose = L :=
  List.transpose_transpose h.nil_notMem h.sortedGE_map_length

/-- Transposing a dual tableau twice gives it back. -/
theorem IsDualTableauRows.transpose_transpose (h : L.IsDualTableauRows) :
    L.transpose.transpose = L :=
  List.transpose_transpose h.nil_notMem h.sortedGE_map_length

/-- **The tableaux are the transposes of the dual tableaux.** -/
theorem isTableauRows_iff_exists_transpose_eq :
    L.IsTableauRows ↔ ∃ T : List (List α), T.IsDualTableauRows ∧ T.transpose = L :=
  ⟨fun h => ⟨L.transpose, h.transpose, h.transpose_transpose⟩, fun ⟨_, hT, h⟩ => h ▸ hT.transpose⟩

/-- **The dual tableaux are the transposes of the tableaux.** -/
theorem isDualTableauRows_iff_exists_transpose_eq :
    L.IsDualTableauRows ↔ ∃ T : List (List α), T.IsTableauRows ∧ T.transpose = L :=
  ⟨fun h => ⟨L.transpose, h.transpose, h.transpose_transpose⟩, fun ⟨_, hT, h⟩ => h ▸ hT.transpose⟩

end List
