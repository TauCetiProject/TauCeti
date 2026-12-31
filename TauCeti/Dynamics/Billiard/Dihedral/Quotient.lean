/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.Dihedral
import TauCeti.Topology.Algebra.GroupAction.LocallyFiniteQuotient
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The plane and centered discs modulo a dihedral action

For `n ≠ 0`, each orbit of `DihedralGroup n` on the complex plane has a unique representative in
`wedge (π / n)`. The wedge is closed because its polar equation, with the radius fixed by the
norm, is a closed relation over the compact interval of angles. Its restriction of the orbit
projection is a quotient map, so the unique representative gives a homeomorphism. The
representative has the same norm as the original point, which identifies the quotient of every
centered open disc with its intersection with the wedge. For `n = 1` this is the upper half-disc.

## Main declarations

* `TauCeti.Billiard.isClosed_wedge`: the wedge of any real opening angle is closed.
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
open scoped ComplexConjugate Pointwise

namespace TauCeti.Billiard

/-- In the polar description of a wedge, the radius can be taken to be the norm of the point. -/
theorem mem_wedge_iff_exists_angle {α : ℝ} {z : ℂ} :
    z ∈ wedge α ↔ ∃ θ ∈ Icc 0 α, z = (‖z‖ : ℂ) * exp (θ * I) := by
  rw [mem_wedge_iff]
  constructor
  · rintro ⟨r, hr, θ, hθ, rfl⟩
    refine ⟨θ, hθ, ?_⟩
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr]
  · rintro ⟨θ, hθ, hz⟩
    exact ⟨‖z‖, norm_nonneg z, θ, hθ, hz⟩

/-- The wedge is closed for every real opening angle. -/
theorem isClosed_wedge (α : ℝ) : IsClosed (wedge α) := by
  have h : IsClosed {p : ℂ × Icc (0 : ℝ) α |
      p.1 = (‖p.1‖ : ℂ) * exp ((p.2 : ℝ) * I)} :=
    isClosed_eq continuous_fst (by fun_prop)
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext z
  rw [mem_wedge_iff_exists_angle, mem_image]
  constructor
  · rintro ⟨θ, hθ, hz⟩
    exact ⟨(z, ⟨θ, hθ⟩), hz, rfl⟩
  · rintro ⟨⟨z, θ⟩, hz, rfl⟩
    exact ⟨θ, θ.property, hz⟩

/-- The wedge of angle `π` is the closed upper half-plane. -/
@[simp]
theorem mem_wedge_pi_iff {z : ℂ} : z ∈ wedge Real.pi ↔ 0 ≤ z.im := by
  rw [mem_wedge_iff_exists_angle]
  constructor
  · rintro ⟨θ, hθ, hz⟩
    rw [hz, im_ofReal_mul, exp_ofReal_mul_I_im]
    exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  · intro hz
    exact ⟨arg z, ⟨arg_nonneg_iff.mpr hz, arg_le_pi z⟩, (norm_mul_exp_arg_mul_I z).symm⟩

variable {n : ℕ} [NeZero n]

local instance : ContinuousConstSMul (DihedralGroup n) ℂ where
  continuous_const_smul g := by
    simpa only [DihedralGroup.smul_complex_def] using
      (TauCeti.Complex.dihedralIsometry n g).continuous

variable (n) in
/-- The dihedral orbit space of the complex plane is homeomorphic to the closed wedge of angle
`π / n`, by sending each orbit to its unique point in the wedge. -/
def dihedralQuotientHomeomorphWedge :
    orbitRel.Quotient (DihedralGroup n) ℂ ≃ₜ wedge (Real.pi / n) := by
  let p := Quotient.mk (orbitRel (DihedralGroup n) ℂ)
  refine (IsHomeomorph.homeomorph ((wedge (Real.pi / n)).domRestrict p)
    (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨?_, ?_⟩)).symm
  · refine isQuotientMap_quotientMk_domRestrict_of_locallyFinite_smul (isClosed_wedge _) ?_
      (locallyFinite_of_finite _)
    refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨g, hg⟩ := z.exists_dihedralGroup_smul_mem_wedge (n := n)
    exact mem_iUnion.mpr ⟨g⁻¹, Set.mem_inv_smul_set_iff.mpr hg⟩
  · intro x y h
    simp only [Set.domRestrict_apply] at h
    obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact h)
    exact Subtype.ext (eq_of_dihedralGroup_smul_eq_of_mem_wedge y.property x.property hg).symm

/-- The inverse homeomorphism sends a point of the wedge to its orbit. -/
@[simp]
theorem dihedralQuotientHomeomorphWedge_symm_apply (z : wedge (Real.pi / n)) :
    (dihedralQuotientHomeomorphWedge n).symm z = Quotient.mk _ (z : ℂ) := by
  unfold dihedralQuotientHomeomorphWedge
  rfl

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
  rw [eq_comm, ← (dihedralQuotientHomeomorphWedge n).symm_apply_eq,
    dihedralQuotientHomeomorphWedge_symm_apply, Quotient.eq, orbitRel_apply, mem_orbit_iff]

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
/-- The open disc of radius `r` about zero, invariant under the dihedral action. -/
def dihedralBall (r : ℝ) : SubMulAction (DihedralGroup n) ℂ where
  carrier := Metric.ball 0 r
  smul_mem' g z hz := by
    rwa [mem_ball_zero_iff, DihedralGroup.norm_smul_complex, ← mem_ball_zero_iff]

@[simp]
theorem coe_dihedralBall (r : ℝ) : (dihedralBall n r : Set ℂ) = Metric.ball 0 r := by
  unfold dihedralBall
  rfl

@[simp]
theorem mem_dihedralBall {r : ℝ} {z : ℂ} : z ∈ dihedralBall n r ↔ ‖z‖ < r := by
  rw [← SetLike.mem_coe, coe_dihedralBall, mem_ball_zero_iff]

variable (n) in
/-- The quotient of a centered open disc by the dihedral action is homeomorphic to its
intersection with the closed wedge of angle `π / n`. -/
def dihedralBallQuotientHomeomorph (r : ℝ) :
    orbitRel.Quotient (DihedralGroup n) (dihedralBall n r) ≃ₜ
      (wedge (Real.pi / n) ∩ Metric.ball 0 r : Set ℂ) := by
  let ι := (dihedralBall n r).subtype
  let e := dihedralQuotientHomeomorphWedge n
  have h : IsEmbedding ((Subtype.val ∘ e) ∘ ι.orbitRelQuotientMap) :=
    (IsEmbedding.subtypeVal.comp e.isEmbedding).comp
      (ι.isEmbedding_orbitRelQuotientMap IsEmbedding.subtypeVal Function.surjective_id)
  refine h.toHomeomorph.trans (Homeomorph.setCongr ?_)
  have hι : range ι = Metric.ball (0 : ℂ) r := by
    dsimp only [ι]
    rw [SubMulAction.subtype_eq_val, Subtype.range_coe, coe_dihedralBall]
  rw [range_comp, ι.range_orbitRelQuotientMap, hι, image_quotientMk_dihedralGroup_ball,
    image_preimage_eq_range_inter, e.surjective.range_comp, Subtype.range_coe]

/-- The representative of a disc orbit agrees with its representative for the whole plane. -/
@[simp]
theorem coe_dihedralBallQuotientHomeomorph_mk {r : ℝ} (z : dihedralBall n r) :
    (dihedralBallQuotientHomeomorph n r (Quotient.mk _ z) : ℂ) =
      (dihedralQuotientHomeomorphWedge n (Quotient.mk _ (z : ℂ)) : ℂ) := by
  simp only [dihedralBallQuotientHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr_apply,
    IsEmbedding.toHomeomorph_apply_coe, Function.comp_apply, MulActionHom.orbitRelQuotientMap_mk,
    SubMulAction.subtype_apply]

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

end TauCeti.Billiard
