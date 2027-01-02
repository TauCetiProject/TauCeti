/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.Dihedral.Basic
import TauCeti.Topology.Algebra.GroupAction.LocallyFiniteQuotient
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The plane and centered discs modulo a dihedral action

For `n ≠ 0`, each orbit of `DihedralGroup n` on the complex plane has a unique representative in
`wedge (π / n)`. The orbit projection restricted to the closed wedge is continuous and closed,
so the equivalence given by the transversal is a homeomorphism. The representative has the same
norm as the original point, which identifies the quotient of every centered open disc with its
intersection with the wedge. For `n = 1` this is the upper half-disc.

## Main declarations

* `TauCeti.Billiard.dihedralQuotientHomeomorphWedge`: the dihedral orbit space of the plane is
  homeomorphic to the closed wedge of angle `π / n`.
* `TauCeti.Billiard.image_quotientMk_dihedralGroup_ball`: the image of a centered disc in the
  orbit space consists of the classes whose wedge representative belongs to that disc.
* `TauCeti.Billiard.dihedralBallQuotientHomeomorph`: the orbit space of an invariant centered open
  disc is homeomorphic to the part of the wedge inside the disc.
* `TauCeti.Billiard.dihedralBallQuotientHomeomorphHalfDisc`: the reflection quotient for `n = 1`
  is homeomorphic to the upper half-disc, including its diameter inside the open disc.

## References

The fundamental sector arguments for
[coverage](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Euclidean/Reflection/FiniteDihedralSectors.lean#L159-L181)
and
[uniqueness](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Euclidean/Reflection/FiniteDihedralChambers.lean#L93-L132)
are from `shuxuezhuyi/lean-low-dimensional-topology`, released under the
[Apache License, Version 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

noncomputable section

open Complex MulAction Set Topology
open TauCeti.Complex (coe_dihedralBall dihedralBall mem_dihedralBall)
open scoped ComplexConjugate

namespace TauCeti.Billiard

variable {n : ℕ} [NeZero n]

variable (n) in
/-- The dihedral orbit space of the complex plane is homeomorphic to the closed wedge of angle
`π / n`, by sending each orbit to its unique point in the wedge. -/
def dihedralQuotientHomeomorphWedge :
    orbitRel.Quotient (DihedralGroup n) ℂ ≃ₜ wedge (Real.pi / n) := by
  let e := MulAction.transversalEquivOrbitRelQuotient
    (Complex.exists_dihedralGroup_smul_mem_wedge (n := n)) fun _ hz _ hgz ↦
      (eq_of_dihedralGroup_smul_eq_of_mem_wedge hz hgz rfl).symm
  have he : (e : _ → _) = (wedge (Real.pi / n)).domRestrict Quotient.mk'' := by
    funext z
    simp only [e, MulAction.transversalEquivOrbitRelQuotient_apply, domRestrict_apply]
  refine (e.toHomeomorphOfContinuousClosed ?_ ?_).symm
  · rw [he, domRestrict_eq]
    exact continuous_quot_mk.comp continuous_subtypeVal
  · rw [he]
    exact isClosedMap_quotientMk_domRestrict_of_locallyFinite_smul (isClosed_wedge _)
      (locallyFinite_of_finite _)

/-- The inverse homeomorphism sends a point of the wedge to its orbit. -/
@[simp]
theorem dihedralQuotientHomeomorphWedge_symm_apply (z : wedge (Real.pi / n)) :
    (dihedralQuotientHomeomorphWedge n).symm z = Quotient.mk _ (z : ℂ) := by
  simp only [dihedralQuotientHomeomorphWedge, Homeomorph.symm_symm,
    Equiv.toHomeomorphOfContinuousClosed_apply, MulAction.transversalEquivOrbitRelQuotient_apply]

/-- The representative of a point already in the wedge is the point itself. -/
@[simp]
theorem dihedralQuotientHomeomorphWedge_mk (z : wedge (Real.pi / n)) :
    dihedralQuotientHomeomorphWedge n (Quotient.mk _ (z : ℂ)) = z := by
  rw [← dihedralQuotientHomeomorphWedge_symm_apply, Homeomorph.apply_symm_apply]

/-- A point of the wedge represents the orbit of `z` exactly when some group element sends `z`
to that point. -/
theorem dihedralQuotientHomeomorphWedge_mk_eq_iff {z : ℂ} {w : wedge (Real.pi / n)} :
    dihedralQuotientHomeomorphWedge n (Quotient.mk _ z) = w ↔
      ∃ g : DihedralGroup n, g • z = (w : ℂ) := by
  rw [← (dihedralQuotientHomeomorphWedge n).eq_symm_apply,
    dihedralQuotientHomeomorphWedge_symm_apply,
    MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]

/-- Taking the representative in the wedge preserves the norm. -/
@[simp]
theorem norm_dihedralQuotientHomeomorphWedge_mk (z : ℂ) :
    ‖(dihedralQuotientHomeomorphWedge n (Quotient.mk _ z) : ℂ)‖ = ‖z‖ := by
  obtain ⟨g, hg⟩ := (dihedralQuotientHomeomorphWedge_mk_eq_iff (n := n) (z := z)).mp rfl
  rw [← hg, DihedralGroup.norm_smul_complex]

variable (n) in
/-- The image of the centered open disc under the orbit projection consists of the orbits whose
representative in the wedge lies in that disc. -/
theorem image_quotientMk_dihedralGroup_ball (r : ℝ) :
    Quotient.mk (orbitRel (DihedralGroup n) ℂ) '' Metric.ball 0 r =
      (Subtype.val ∘ dihedralQuotientHomeomorphWedge n) ⁻¹' Metric.ball 0 r := by
  let p := Quotient.mk (orbitRel (DihedralGroup n) ℂ)
  let s := (Subtype.val ∘ dihedralQuotientHomeomorphWedge n) ⁻¹' Metric.ball 0 r
  have hs : p ⁻¹' s = Metric.ball 0 r := by
    ext z
    simp only [p, s, mem_preimage, Function.comp_apply, mem_ball_zero_iff,
      norm_dihedralQuotientHomeomorphWedge_mk]
  simpa only [hs] using (image_preimage_eq (f := p) s Quotient.mk_surjective)

variable (n) in
/-- The quotient of a centered open disc by the dihedral action is homeomorphic to its
intersection with the closed wedge of angle `π / n`. -/
def dihedralBallQuotientHomeomorph (r : ℝ) :
    orbitRel.Quotient (DihedralGroup n) (dihedralBall n r) ≃ₜ
      (wedge (Real.pi / n) ∩ Metric.ball 0 r : Set ℂ) := by
  let ι := (dihedralBall n r).subtype
  let e := dihedralQuotientHomeomorphWedge n
  have hι : IsEmbedding ι := by
    dsimp only [ι]
    rw [SubMulAction.subtype_eq_val]
    exact IsEmbedding.subtypeVal
  have h : IsEmbedding ((Subtype.val ∘ e) ∘ ι.orbitRelQuotientMap) :=
    (IsEmbedding.subtypeVal.comp e.isEmbedding).comp
      (ι.isEmbedding_orbitRelQuotientMap hι Function.surjective_id)
  have horbit : range ι.orbitRelQuotientMap = (Subtype.val ∘ e) ⁻¹' Metric.ball 0 r := by
    have hball : range ι = Metric.ball (0 : ℂ) r := by
      dsimp only [ι]
      rw [SubMulAction.subtype_eq_val, Subtype.range_coe, coe_dihedralBall]
    rw [ι.range_orbitRelQuotientMap, hball]
    exact image_quotientMk_dihedralGroup_ball n r
  refine h.toHomeomorph.trans (Homeomorph.setCongr ?_)
  calc
    range ((Subtype.val ∘ e) ∘ ι.orbitRelQuotientMap) =
        Subtype.val '' (e '' (e ⁻¹' (Subtype.val ⁻¹' Metric.ball 0 r))) := by
      simp only [range_comp, horbit, image_comp, preimage_comp]
    _ = _ := by rw [e.surjective.image_preimage, Subtype.image_preimage_val]

/-- The representative of a disc orbit agrees with its representative for the whole plane. -/
@[simp]
theorem coe_dihedralBallQuotientHomeomorph_mk {r : ℝ} (z : dihedralBall n r) :
    (dihedralBallQuotientHomeomorph n r (Quotient.mk _ z) : ℂ) =
      (dihedralQuotientHomeomorphWedge n (Quotient.mk _ (z : ℂ)) : ℂ) := by
  simp only [dihedralBallQuotientHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr_apply,
    IsEmbedding.toHomeomorph_apply_coe, Function.comp_apply, MulActionHom.orbitRelQuotientMap_mk,
    SubMulAction.subtype_apply]

/-- The inverse disc chart sends a point of the wedge in the disc to its orbit in the disc. -/
@[simp]
theorem dihedralBallQuotientHomeomorph_symm_apply {r : ℝ}
    (z : (wedge (Real.pi / n) ∩ Metric.ball 0 r : Set ℂ)) :
    (dihedralBallQuotientHomeomorph n r).symm z =
      Quotient.mk _ (⟨z, mem_dihedralBall.mpr (mem_ball_zero_iff.mp z.property.2)⟩ :
        dihedralBall n r) := by
  rw [eq_comm, (dihedralBallQuotientHomeomorph n r).eq_symm_apply]
  apply Subtype.ext
  rw [coe_dihedralBallQuotientHomeomorph_mk]
  exact congrArg Subtype.val (dihedralQuotientHomeomorphWedge_mk ⟨z, z.property.1⟩)

/-- The disc orbit of a point already in the wedge is represented by that point. -/
@[simp]
theorem dihedralBallQuotientHomeomorph_mk {r : ℝ}
    (z : (wedge (Real.pi / n) ∩ Metric.ball 0 r : Set ℂ)) :
    dihedralBallQuotientHomeomorph n r
        (Quotient.mk _ (⟨z, mem_dihedralBall.mpr (mem_ball_zero_iff.mp z.property.2)⟩ :
          dihedralBall n r)) = z := by
  rw [← dihedralBallQuotientHomeomorph_symm_apply z, Homeomorph.apply_symm_apply]

/-- The quotient of the centered open disc by the order-two reflection is homeomorphic to its
upper half, including the part of the real axis inside the disc. -/
def dihedralBallQuotientHomeomorphHalfDisc (r : ℝ) :
    orbitRel.Quotient (DihedralGroup 1) (dihedralBall 1 r) ≃ₜ
      ({z : ℂ | 0 ≤ z.im} ∩ Metric.ball 0 r : Set ℂ) :=
  (dihedralBallQuotientHomeomorph 1 r).trans (Homeomorph.setCongr (by ext z; simp))

/-- The half-disc representative of `z` is `z` in the upper half-plane and its conjugate in
the lower half-plane. -/
@[simp]
theorem coe_dihedralBallQuotientHomeomorphHalfDisc_mk {r : ℝ} (z : dihedralBall 1 r) :
    (dihedralBallQuotientHomeomorphHalfDisc r (Quotient.mk _ z) : ℂ) =
      if 0 ≤ (z : ℂ).im then (z : ℂ) else conj (z : ℂ) := by
  simp only [dihedralBallQuotientHomeomorphHalfDisc, Homeomorph.trans_apply,
    Homeomorph.setCongr_apply, coe_dihedralBallQuotientHomeomorph_mk]
  split_ifs with hz
  · have hw : (z : ℂ) ∈ wedge (Real.pi / (1 : ℕ)) := by simpa using hz
    exact congrArg Subtype.val (dihedralQuotientHomeomorphWedge_mk ⟨z, hw⟩)
  · have hw : conj (z : ℂ) ∈ wedge (Real.pi / (1 : ℕ)) := by
      simpa only [Nat.cast_one, div_one, mem_wedge_pi_iff, conj_im, neg_nonneg] using
        (lt_of_not_ge hz).le
    have hg : DihedralGroup.sr (0 : ZMod 1) • (z : ℂ) = conj (z : ℂ) := by
      rw [DihedralGroup.smul_complex_def, dihedralIsometry_sr_zero, sideReflection_one]
    exact congrArg Subtype.val
      ((dihedralQuotientHomeomorphWedge_mk_eq_iff (w := ⟨_, hw⟩)).mpr ⟨_, hg⟩)

/-- The inverse half-disc chart sends a point of the upper half-disc to its orbit in the disc. -/
@[simp]
theorem dihedralBallQuotientHomeomorphHalfDisc_symm_apply {r : ℝ}
    (z : ({z : ℂ | 0 ≤ z.im} ∩ Metric.ball 0 r : Set ℂ)) :
    (dihedralBallQuotientHomeomorphHalfDisc r).symm z =
      Quotient.mk _ (⟨z, mem_dihedralBall.mpr (mem_ball_zero_iff.mp z.property.2)⟩ :
        dihedralBall 1 r) := by
  simp only [dihedralBallQuotientHomeomorphHalfDisc, Homeomorph.symm_trans_apply,
    Homeomorph.setCongr_symm_apply, dihedralBallQuotientHomeomorph_symm_apply]

/-- The disc orbit of a point already in the upper half-disc is represented by that point. -/
@[simp]
theorem dihedralBallQuotientHomeomorphHalfDisc_mk {r : ℝ}
    (z : ({z : ℂ | 0 ≤ z.im} ∩ Metric.ball 0 r : Set ℂ)) :
    dihedralBallQuotientHomeomorphHalfDisc r
        (Quotient.mk _ (⟨z, mem_dihedralBall.mpr (mem_ball_zero_iff.mp z.property.2)⟩ :
          dihedralBall 1 r)) = z := by
  rw [← dihedralBallQuotientHomeomorphHalfDisc_symm_apply z, Homeomorph.apply_symm_apply]

end TauCeti.Billiard
