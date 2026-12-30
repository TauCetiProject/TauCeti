/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Disk.UpperHalf
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings

/-!
# Gluing two discs along their lower semicircles

A space covered by two closed unit discs glued pointwise along their lower semicircles
is homeomorphic to the closed unit disc. The two parametrizations are given by
`closedUnitDiscUpperHalfHomeomorph` and its complex conjugate. The real diameter of the
resulting disc is the image of the common lower semicircle, including its endpoints.

## Main declarations

* `TauCeti.closedUnitDiscSemicircleGluingHomeomorph` sends the glued space to the closed unit disc.
* `TauCeti.coe_closedUnitDiscSemicircleGluingHomeomorph_apply_left` and
  `TauCeti.coe_closedUnitDiscSemicircleGluingHomeomorph_apply_right` give its two parametrizations.

## References

The model with two half-discs follows the PaperLib contributors' two-disc gluing in
[DiskPolygon.lean](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/DiskPolygon.lean#L812-L887),
released under the [Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/LICENSE).
-/

public section

noncomputable section

open ComplexConjugate Metric Set Topology

namespace TauCeti

private def upperHalfDiscEmbedding : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 :=
  inclusion inter_subset_left ∘ closedUnitDiscUpperHalfHomeomorph

private theorem coe_upperHalfDiscEmbedding_apply (z : closedBall (0 : ℂ) 1) :
    (upperHalfDiscEmbedding z : ℂ) = (closedUnitDiscUpperHalfHomeomorph z : ℂ) :=
  coe_inclusion inter_subset_left (closedUnitDiscUpperHalfHomeomorph z)

private theorem isClosedEmbedding_upperHalfDiscEmbedding :
    IsClosedEmbedding upperHalfDiscEmbedding :=
  (IsClosedEmbedding.inclusion inter_subset_left
    ((isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im)).preimage
      continuous_subtypeVal)).comp closedUnitDiscUpperHalfHomeomorph.isClosedEmbedding

private def closedUnitDiscConj : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  Complex.conjLIE.toHomeomorph.sets (by
    rw [LinearIsometryEquiv.coe_toHomeomorph, LinearIsometryEquiv.preimage_closedBall, map_zero])

private theorem coe_closedUnitDiscConj_apply (z : closedBall (0 : ℂ) 1) :
    (closedUnitDiscConj z : ℂ) = conj (z : ℂ) := by
  rw [closedUnitDiscConj, Homeomorph.subtype_apply_coe, LinearIsometryEquiv.coe_toHomeomorph,
    Complex.conjLIE_apply]

private theorem range_upperHalfDiscEmbedding :
    range upperHalfDiscEmbedding = {z : closedBall (0 : ℂ) 1 | 0 ≤ (z : ℂ).im} := by
  rw [upperHalfDiscEmbedding, closedUnitDiscUpperHalfHomeomorph.surjective.range_comp,
    range_inclusion]
  ext z
  exact and_iff_right z.property

private theorem range_upperHalfDiscEmbedding_union_range_conj :
    range upperHalfDiscEmbedding ∪ range (closedUnitDiscConj ∘ upperHalfDiscEmbedding) = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  rw [mem_union, range_comp closedUnitDiscConj upperHalfDiscEmbedding, range_upperHalfDiscEmbedding]
  rcases le_total 0 (z : ℂ).im with hz | hz
  · exact Or.inl hz
  · refine Or.inr ⟨closedUnitDiscConj z, ?_, Subtype.ext ?_⟩
    · simpa only [mem_ofPred_eq, coe_closedUnitDiscConj_apply, Complex.conj_im, neg_nonneg] using hz
    · simp only [coe_closedUnitDiscConj_apply, Complex.conj_conj]

private theorem upperHalfDiscEmbedding_eq_conj_iff (z w : closedBall (0 : ℂ) 1) :
    upperHalfDiscEmbedding z = (closedUnitDiscConj ∘ upperHalfDiscEmbedding) w ↔
      z = w ∧ ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0 := by
  rw [Subtype.ext_iff]
  simp only [Function.comp_apply, coe_closedUnitDiscConj_apply, coe_upperHalfDiscEmbedding_apply]
  constructor
  · intro h
    have him := congrArg Complex.im h
    rw [Complex.conj_im, eq_neg_iff_add_eq_zero,
      add_eq_zero_iff_of_nonneg_left (closedUnitDiscUpperHalfHomeomorph z).property.2
        (closedUnitDiscUpperHalfHomeomorph w).property.2] at him
    rw [Complex.conj_eq_iff_im.mpr him.2] at h
    exact ⟨closedUnitDiscUpperHalfHomeomorph.injective (Subtype.ext h),
      (im_closedUnitDiscUpperHalfHomeomorph_apply_eq_zero_iff z).mp him.1⟩
  · rintro ⟨rfl, hz, him⟩
    exact (Complex.conj_eq_iff_im.mpr
      ((im_closedUnitDiscUpperHalfHomeomorph_apply_eq_zero_iff z).mpr ⟨hz, him⟩)).symm

variable {X : Type*} [TopologicalSpace X] {i j : closedBall (0 : ℂ) 1 → X}
  (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j) (hcover : range i ∪ range j = univ)
  (hglue : ∀ z w, i z = j w ↔ z = w ∧ ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0)

/-- If two closed embeddings of the closed unit disc cover a space and identify precisely the
corresponding points of the lower semicircles, the space is homeomorphic to the closed unit disc.
The homeomorphism sends the first copy onto the upper half-disc and the second copy onto the
lower half-disc. -/
def closedUnitDiscSemicircleGluingHomeomorph : X ≃ₜ closedBall (0 : ℂ) 1 :=
  Homeomorph.ofIsClosedEmbeddings hi hj hcover isClosedEmbedding_upperHalfDiscEmbedding
    (closedUnitDiscConj.isClosedEmbedding.comp isClosedEmbedding_upperHalfDiscEmbedding)
    range_upperHalfDiscEmbedding_union_range_conj
    (fun z w ↦ (hglue z w).trans (upperHalfDiscEmbedding_eq_conj_iff z w).symm)

/-- On the first copy, the gluing homeomorphism gives the upper half-disc parametrization. -/
@[simp]
theorem coe_closedUnitDiscSemicircleGluingHomeomorph_apply_left (z : closedBall (0 : ℂ) 1) :
    (closedUnitDiscSemicircleGluingHomeomorph hi hj hcover hglue (i z) : ℂ) =
      (closedUnitDiscUpperHalfHomeomorph z : ℂ) := by
  rw [closedUnitDiscSemicircleGluingHomeomorph, Homeomorph.ofIsClosedEmbeddings_apply_left,
    coe_upperHalfDiscEmbedding_apply]

/-- On the second copy, the gluing homeomorphism gives the conjugate of the upper half-disc
parametrization. -/
@[simp]
theorem coe_closedUnitDiscSemicircleGluingHomeomorph_apply_right (z : closedBall (0 : ℂ) 1) :
    (closedUnitDiscSemicircleGluingHomeomorph hi hj hcover hglue (j z) : ℂ) =
      conj (closedUnitDiscUpperHalfHomeomorph z : ℂ) := by
  rw [closedUnitDiscSemicircleGluingHomeomorph, Homeomorph.ofIsClosedEmbeddings_apply_right,
    Function.comp_apply, coe_closedUnitDiscConj_apply, coe_upperHalfDiscEmbedding_apply]

end TauCeti
