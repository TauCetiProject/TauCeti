/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
* `YoungDiagram.exists_isAddable_of_not_le`: a diagram not containing `ν` has an addable cell in
  `ν`.
* `YoungDiagram.covBy_iff`, `YoungDiagram.covBy_iff_exists_isCorner`: every cover adds one addable
  cell or, read downwards, erases one corner.
* `YoungDiagram.instGradeMinOrder`: Young's lattice is graded by the number of cells.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd edition, Cambridge University Press
  (2012), Section 3.21, Example 3.21.2(2).
* Axiom Math, *Stanley's Enumerative Combinatorics formalized in Lean 4*
  (https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0), by Colin Defant, file
  `EnumerativeCombinatorics/YoungTableau/YoungDiagramCover.lean`. The choice of a minimal cell of
  `ν` outside `μ` follows its `YoungDiagram.covBy_iff_exists_insert`.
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

/-- A Young diagram that does not contain `ν` has an addable cell lying in `ν`. -/
theorem exists_isAddable_of_not_le (h : ¬ ν ≤ μ) : ∃ c ∈ ν, IsAddable μ c := by
  obtain ⟨c, hc, hmin⟩ := (ν.cells \ μ.cells).exists_minimal
    (Finset.sdiff_nonempty.mpr (mt cells_subset_iff.mp h))
  simp only [Finset.mem_sdiff, mem_cells] at hc hmin
  refine ⟨c, hc.1, (isAddable_def _ _).mpr ⟨hc.2, fun d hd ↦ ?_⟩⟩
  by_contra hdμ
  exact hd.not_ge (hmin ⟨ν.isLowerSet hd.le hc.1, hdμ⟩ hd.le)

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
