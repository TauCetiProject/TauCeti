/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Grade
public import TauCeti.Combinatorics.Young.Addable

import Mathlib.Data.Finset.Grade

/-!
# Covers in Young's lattice

*Young's lattice* is the set of all Young diagrams ordered by containment, Mathlib's order on
`YoungDiagram`. It is graded by the number of cells, and `ν` covers `μ` exactly when `ν` is `μ`
with one addable cell added. So a saturated chain in Young's lattice grows a diagram one cell at a
time, which is how standard tableaux enter.

## Main results

* `YoungDiagram.IsAddable.covBy_addCell`: adding an addable cell gives a cover.
* `YoungDiagram.IsCorner.erase_covBy`: a diagram covers each of its subdiagrams obtained by
  erasing a corner.
* `YoungDiagram.covBy_iff`, `YoungDiagram.covBy_iff_exists_isCorner`: every cover adds one addable
  cell or, read downwards, erases one corner.
* `YoungDiagram.IsAddable.covBy_and_covBy_addCell_addCell_iff`: the one or two diagrams between
  `μ` and the diagram obtained from it by adding two cells in succession.
* `YoungDiagram.instGradeMinOrder`: Young's lattice is graded by the number of cells.
* `YoungDiagram.encard_upperCovers`, `YoungDiagram.encard_lowerCovers`: a diagram is covered by as
  many diagrams as it has addable cells, and covers as many as it has corners.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd edition, Cambridge University Press
  (2012), Section 3.21, Example 3.21.2(2).
* Axiom Math, *Stanley's Enumerative Combinatorics formalized in Lean 4*
  (https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0), by Colin Defant, file
  `EnumerativeCombinatorics/YoungTableau/YoungDiagramCover.lean`. `YoungDiagram.covBy_iff` is
  adapted from its `YoungDiagram.covBy_iff_exists_insert`, restated with `YoungDiagram.IsAddable`
  and `YoungDiagram.addCell`. `YoungDiagram.IsAddable.covBy_and_covBy_addCell_addCell_iff`
  corresponds to `EnumerativeCombinatorics.cells_eq_or_eq_of_mem_Icc` and
  `EnumerativeCombinatorics.nonempty_orderIso_iff` in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/GrowthLocalRule.lean`.
-/

public section

namespace YoungDiagram

variable {μ ν : YoungDiagram}

/-- Adding an addable cell to a Young diagram gives a cover in Young's lattice. -/
theorem IsAddable.covBy_addCell {c : ℕ × ℕ} (h : IsAddable μ c) : μ ⋖ addCell μ c := by
  refine CovBy.of_image (OrderEmbedding.ofMapLEIff cells fun _ _ ↦ cells_subset_iff) ?_
  simpa [h.cells_addCell_eq_insert] using Finset.covBy_insert (by simpa using h.notMem)

/-- Erasing a corner of a Young diagram gives a diagram that it covers in Young's lattice. -/
theorem IsCorner.erase_covBy {c : ℕ × ℕ} (h : IsCorner μ c) : erase μ c ⋖ μ := by
  simpa [h.addCell_erase] using h.isAddable_erase.covBy_addCell

/-- **Covers in Young's lattice**: `ν` covers `μ` exactly when `ν` is `μ` with one addable cell
added. -/
theorem covBy_iff : μ ⋖ ν ↔ ∃ c, IsAddable μ c ∧ ν = addCell μ c := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, hν⟩ ↦ hν ▸ hc.covBy_addCell⟩
  obtain ⟨c, hcν, hc⟩ := exists_isAddable_of_not_le h.lt.not_ge
  exact ⟨c, hc, ((h.eq_or_eq hc.covBy_addCell.le (addCell_le_iff.mpr ⟨h.le, hcν⟩)).resolve_left
    hc.covBy_addCell.lt.ne').symm⟩

/-- **Covers in Young's lattice, read downwards**: `ν` covers `μ` exactly when `μ` is `ν` with one
corner erased. -/
theorem covBy_iff_exists_isCorner : μ ⋖ ν ↔ ∃ c, IsCorner ν c ∧ μ = erase ν c := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, hμ⟩ ↦ hμ ▸ hc.erase_covBy⟩
  obtain ⟨c, hc, rfl⟩ := covBy_iff.mp h
  exact ⟨c, hc.isCorner_addCell, hc.erase_addCell.symm⟩

/-- **Intervals of length two in Young's lattice**: the diagrams strictly between `μ` and the
diagram obtained from it by adding first the cell `c` and then the cell `d` are `addCell μ c` and,
if `d` can also be added first, `addCell μ d`. -/
theorem IsAddable.covBy_and_covBy_addCell_addCell_iff {κ : YoungDiagram} {c d : ℕ × ℕ}
    (hc : IsAddable μ c) (hd : IsAddable (addCell μ c) d) :
    μ ⋖ κ ∧ κ ⋖ addCell (addCell μ c) d ↔
      κ = addCell μ c ∨ IsAddable μ d ∧ κ = addCell μ d := by
  refine ⟨fun ⟨hμ, hν⟩ ↦ ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := covBy_iff.mp hμ
    obtain h | rfl := hd.mem_addCell_iff.mp (hν.le (mem_addCell_self μ e))
    · obtain rfl := (hc.mem_addCell_iff.mp h).resolve_left he.notMem
      exact .inl rfl
    · exact .inr ⟨he, rfl⟩
  · rintro (rfl | ⟨hd', rfl⟩)
    · exact ⟨hc.covBy_addCell, hd.covBy_addCell⟩
    · have hne : addCell μ c ≠ addCell μ d := fun h ↦ hd.notMem (h ▸ mem_addCell_self μ d)
      have hinf := hc.covBy_addCell.wcovBy.inf_eq hd'.covBy_addCell.wcovBy hne
      have h := covBy_sup_of_inf_covBy_left (hinf.symm ▸ hc.covBy_addCell :
        addCell μ c ⊓ addCell μ d ⋖ addCell μ c)
      rw [sup_comm, addCell_sup, sup_of_le_right (le_addCell μ c)] at h
      exact ⟨hd'.covBy_addCell, h⟩

/-- The diagrams covering `μ` in Young's lattice are the diagrams `addCell μ c`, one for each
addable cell `c` of `μ`. -/
theorem encard_upperCovers (μ : YoungDiagram) : {ν | μ ⋖ ν}.encard = μ.addables.card := by
  have h : {ν | μ ⋖ ν} = addCell μ '' μ.addables := by
    ext ν
    simp [covBy_iff, eq_comm]
  rw [h, Set.InjOn.encard_image, Set.encard_coe_eq_coe_finsetCard]
  intro c hc d hd hcd
  have hcd' : c ∈ addCell μ d := hcd ▸ mem_addCell_self μ c
  exact ((mem_addables.mp hd).mem_addCell_iff.mp hcd').resolve_left (mem_addables.mp hc).notMem

/-- The diagrams covered by `μ` in Young's lattice are the diagrams `erase μ c`, one for each
corner `c` of `μ`. -/
theorem encard_lowerCovers (μ : YoungDiagram) : {ν | ν ⋖ μ}.encard = μ.corners.card := by
  have h : {ν | ν ⋖ μ} = erase μ '' μ.corners := by
    ext ν
    simp [covBy_iff_exists_isCorner, eq_comm]
  rw [h, Set.InjOn.encard_image, Set.encard_coe_eq_coe_finsetCard]
  exact fun c hc _ _ hcd ↦ (erase_inj (mem_corners.mp hc).mem).mp hcd

/-- **Young's lattice is graded** by the number of cells of a diagram. -/
instance instGradeMinOrder : GradeMinOrder ℕ YoungDiagram where
  grade := YoungDiagram.card
  grade_strictMono _ _ h := Finset.card_lt_card (cells_ssubset_iff.mpr h)
  covBy_grade _ _ h := by
    obtain ⟨c, hc, rfl⟩ := covBy_iff.mp h
    rw [hc.card_addCell]
    exact Order.covBy_add_one _
  isMin_grade _ h := by
    rw [h.eq_bot, YoungDiagram.card, cells_bot, Finset.card_empty]
    exact isMin_bot

/-- The grade of a diagram in Young's lattice is its number of cells. -/
@[simp]
theorem grade_eq_card (μ : YoungDiagram) : grade ℕ μ = μ.card :=
  (rfl)

end YoungDiagram
