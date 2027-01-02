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
* `YoungDiagram.covBy_and_covBy_iff_of_rowLen`: a local rule, in terms of the rows of the added
  cells.
* `YoungDiagram.IsCorner.covBy_and_covBy_erase_iff`: the same rule in terms of corners.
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
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/GrowthLocalRule.lean`, and
  `YoungDiagram.covBy_and_covBy_iff_of_rowLen` and
  `YoungDiagram.IsCorner.covBy_and_covBy_erase_iff` to
  `EnumerativeCombinatorics.localRule_of_cells` there, restated with row lengths and with corners
  and proved differently.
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

/-- **The local rule in terms of row lengths.** Let `ν` cover `μ`, let `ν'` arise from `μ` by adding
a cell in row `t`, and `ρ` from `ν` by adding a cell in row `s`. If `s = t`, or if the two cells lie
in the same column, then the diagrams strictly between `μ` and `ρ` are exactly `ν` and `ν'`, which
may coincide. -/
theorem covBy_and_covBy_iff_of_rowLen {ν' ρ : YoungDiagram} {s t : ℕ} (hν : μ ⋖ ν)
    (hρ : ∀ i, ρ.rowLen i = ν.rowLen i + if i = s then 1 else 0)
    (hν' : ∀ i, ν'.rowLen i = μ.rowLen i + if i = t then 1 else 0)
    (hst : t = s ∨ μ.rowLen t = ν.rowLen s) (κ : YoungDiagram) :
    μ ⋖ κ ∧ κ ⋖ ρ ↔ κ = ν ∨ κ = ν' := by
  obtain ⟨hd, rfl⟩ := isAddable_and_eq_addCell_iff.mpr hρ
  obtain ⟨hc, rfl⟩ := isAddable_and_eq_addCell_iff.mpr hν'
  obtain ⟨x, hx, rfl⟩ := covBy_iff.mp hν
  rw [hx.covBy_and_covBy_addCell_addCell_iff hd]
  -- Either the second cell can also be added to `μ` first, or it cannot be added before `x`.
  suffices IsAddable μ (s, (μ.addCell x).rowLen s) ∧
      (s, (μ.addCell x).rowLen s) = (t, μ.rowLen t) ∨
      ¬ IsAddable μ (s, (μ.addCell x).rowLen s) ∧ x = (t, μ.rowLen t) by
    grind
  obtain rfl | hts := eq_or_ne t s
  · by_cases hxt : x.1 = t
    · refine .inr ⟨fun h ↦ hd.notMem ?_, hx.eq_of_fst_eq hc hxt⟩
      rw [h.eq_of_fst_eq hx hxt.symm]
      exact mem_addCell_self μ x
    · have : (μ.addCell x).rowLen t = μ.rowLen t := by
        rw [hx.rowLen_addCell, ite_eq_right hxt]
      exact .inl (by simpa only [this, and_true] using hc)
  · rw [← hst.resolve_left hts] at hd ⊢
    have hlt : (t, μ.rowLen t) < (s, μ.rowLen t) := by
      refine Prod.mk_lt_mk_iff_left.mpr (hts.lt_of_le (not_lt.mp fun h ↦ hd.notMem ?_))
      exact le_addCell μ x (hc.mem_of_lt (Prod.mk_lt_mk_iff_left.mpr h))
    exact .inr ⟨fun h ↦ hc.notMem (h.mem_of_lt hlt),
      ((hx.mem_addCell_iff.mp (hd.mem_of_lt hlt)).resolve_left hc.notMem).symm⟩

/-- **The local rule in terms of corners.** Let `ρ` cover `μ`, and let `c` be a corner of `μ` and
`d` a corner of `ρ` weakly below and to the right of `c`. Then the diagrams strictly between
`erase μ c` and `ρ` are exactly `μ` and `erase ρ d`, which may coincide. -/
theorem IsCorner.covBy_and_covBy_erase_iff {ρ : YoungDiagram} {c d : ℕ × ℕ} (hc : IsCorner μ c)
    (hμρ : μ ⋖ ρ) (hd : IsCorner ρ d) (hcd : c ≤ d) (κ : YoungDiagram) :
    erase μ c ⋖ κ ∧ κ ⋖ ρ ↔ κ = μ ∨ κ = erase ρ d := by
  obtain ⟨a, ha, rfl⟩ := covBy_iff.mp hμρ
  obtain hdμ | rfl := ha.mem_addCell_iff.mp hd.mem
  · -- The corner `c` of `μ` is still a corner of `ρ`, so the two cells can be added in both orders.
    obtain rfl := hc.eq_of_le hdμ hcd
    refine covBy_and_covBy_iff_of_rowLen hc.erase_covBy (s := a.1) (t := a.1) (fun i => ?_)
      (fun i => ?_) (.inl rfl) κ
    · rw [ha.rowLen_addCell]
      grind
    · rw [hd.rowLen_erase, ha.rowLen_addCell, hc.rowLen_erase]
      grind [hc.rowLen_eq_snd_add_one]
  · -- The added cell lies ahead of `c`, so it cannot be added before `c`.
    have hlt : c < d := hcd.lt_of_ne fun h => ha.notMem (h ▸ hc.mem)
    have hnot : ¬ IsAddable (erase μ c) d := fun h => notMem_erase (h.mem_of_lt hlt)
    have h := hc.isAddable_erase.covBy_and_covBy_addCell_addCell_iff (κ := κ) (d := d)
      (by rwa [hc.addCell_erase])
    simpa [hc.addCell_erase, ha.erase_addCell, hnot] using h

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
