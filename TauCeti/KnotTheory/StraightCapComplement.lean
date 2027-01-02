/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Piecewise
public import TauCeti.Topology.Homotopy.DeformationRetract
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Removing a straight cap from a knot complement

The space is the actual unit sphere of the complex ℓ₂ product. The removed subset
agrees with the vanishing first complex coordinate on the closed upper hemisphere.
The cap deformation keeps the real part of the second coordinate fixed, shrinks its
imaginary part, and rescales the first coordinate to stay on the sphere. It is the
identity on the seam and on the entire lower half of the complement.

## References

* A. Hatcher, *Algebraic Topology*, Proposition 1.17, printed p. 36.
* A. Hatcher, *Algebraic Topology*, proof of Theorem 4.8, printed pp. 349–350.
* TauCetiRoadmap, *SurfacesInFourManifolds*, §5.3.
-/

public noncomputable section

open Set Metric unitInterval
open scoped ContinuousMap

namespace TauCeti.StraightCapComplement

/-- The Euclidean complex two-plane, with its actual ℓ₂ norm. -/
abbrev Ambient := WithLp 2 (ℂ × ℂ)

/-- The actual unit three-sphere. -/
abbrev Sphere := sphere (0 : Ambient) 1

/-- First complex coordinate. -/
@[expose]
def first (x : Sphere) : ℂ := x.val.fst

/-- The real part of the second coordinate stays fixed. -/
@[expose]
def realHeight (x : Sphere) : ℝ := x.val.snd.re

/-- The last real coordinate specifies the hemispheres. -/
@[expose]
def height (x : Sphere) : ℝ := x.val.snd.im

@[fun_prop] theorem continuous_first : Continuous first :=
  by
  unfold first
  fun_prop

@[fun_prop] theorem continuous_realHeight : Continuous realHeight :=
  by
  unfold realHeight
  fun_prop

@[fun_prop] theorem continuous_height : Continuous height :=
  by
  unfold height
  fun_prop

/-- The removed subset is a straight semicircle on the closed upper hemisphere.
No condition is imposed on its part in the open lower hemisphere. -/
@[expose]
def CapAgreement (K : Set Sphere) : Prop :=
  ∀ x, 0 ≤ height x → (x ∈ K ↔ first x = 0)

/-- The entire knot complement. -/
@[expose]
def exterior (K : Set Sphere) : Set Sphere := Kᶜ

/-- Its actual closed lower-half part. -/
@[expose]
def lowerExterior (K : Set Sphere) : Set Sphere :=
  {x | x ∈ exterior K ∧ height x ≤ 0}

theorem lowerExterior_subset (K : Set Sphere) : lowerExterior K ⊆ exterior K :=
  fun _ h ↦ h.1

/-- The cap complement has nonzero first coordinate, including at the seam. -/
theorem first_ne_zero_of_nonneg {K : Set Sphere} (hK : CapAgreement K)
    (x : exterior K) (hx : 0 ≤ height x.val) : first x.val ≠ 0 := by
  intro h
  exact x.property ((hK x.val hx).2 h)

/-- The shrinking imaginary coordinate on the cap. -/
@[expose]
def shiftedHeight (s : I) (x : Sphere) : ℝ := (1 - (s : ℝ)) * height x

/-- The positive radial factor that restores the sphere equation. -/
@[expose]
def capScale (s : I) (x : Sphere) : ℝ :=
  Real.sqrt (1 + (height x ^ 2 - shiftedHeight s x ^ 2) / ‖first x‖ ^ 2)

/-- The explicit cap formula in the actual ambient ℓ₂ product. -/
@[expose]
def capAffine (s : I) (x : Sphere) : Ambient :=
  WithLp.toLp 2
    (capScale s x • first x, Complex.mk (realHeight x) (shiftedHeight s x))

theorem shiftedHeight_bounds (s : I) (x : Sphere) (hx : 0 ≤ height x) :
    0 ≤ shiftedHeight s x ∧ shiftedHeight s x ≤ height x := by
  constructor
  · exact mul_nonneg (sub_nonneg.mpr s.property.2) hx
  · dsimp [shiftedHeight]
    nlinarith [mul_nonneg s.property.1 hx]

/-- Squared height shrinks for both signs of the original height. -/
theorem shiftedHeight_sq_le (s : I) (x : Sphere) :
    shiftedHeight s x ^ 2 ≤ height x ^ 2 := by
  have h0 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
  have h1 : 1 - (s : ℝ) ≤ 1 := sub_le_self _ s.property.1
  have hsq : (1 - (s : ℝ)) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  dsimp [shiftedHeight]
  rw [mul_pow]
  nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg (height x))]

theorem capScale_sq (s : I) (x : Sphere) :
    capScale s x ^ 2 =
      1 + (height x ^ 2 - shiftedHeight s x ^ 2) / ‖first x‖ ^ 2 := by
  have hn : 0 ≤ height x ^ 2 - shiftedHeight s x ^ 2 :=
    sub_nonneg.mpr (shiftedHeight_sq_le s x)
  exact Real.sq_sqrt (by linarith [div_nonneg hn (sq_nonneg ‖first x‖)])

theorem capScale_pos (s : I) (x : Sphere) :
    0 < capScale s x := by
  have hn : 0 ≤ height x ^ 2 - shiftedHeight s x ^ 2 :=
    sub_nonneg.mpr (shiftedHeight_sq_le s x)
  exact Real.sqrt_pos.2 (by linarith [div_nonneg hn (sq_nonneg ‖first x‖)])

/-- The rescaling exactly compensates for the shrinking imaginary coordinate. -/
theorem capAffine_norm_sq (s : I) (x : Sphere) (hw : first x ≠ 0) :
    ‖capAffine s x‖ ^ 2 = ‖x.val‖ ^ 2 := by
  have hnorm : ‖first x‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hscale : capScale s x ^ 2 * ‖first x‖ ^ 2 =
      ‖first x‖ ^ 2 + height x ^ 2 - shiftedHeight s x ^ 2 := by
    rw [capScale_sq s x, add_mul, one_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 hnorm)]
    ring
  have hz := Complex.sq_norm_sub_sq_im x.val.snd
  have hz' := Complex.sq_norm_sub_sq_im
    (Complex.mk (realHeight x) (shiftedHeight s x))
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖capScale s x • first x‖ ^ 2 +
    ‖Complex.mk (realHeight x) (shiftedHeight s x)‖ ^ 2 =
      ‖first x‖ ^ 2 + ‖x.val.snd‖ ^ 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (capScale_pos s x), mul_pow]
  dsimp [height, realHeight] at *
  nlinarith [hscale]

/-- The explicit cap map lies on the actual sphere. -/
theorem capAffine_mem_sphere (s : I) (x : Sphere) (hw : first x ≠ 0) :
    capAffine s x ∈ sphere (0 : Ambient) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hn := capAffine_norm_sq s x hw
  have hxnorm : ‖x.val‖ = 1 := (mem_sphere_zero_iff_norm.mp x.property)
  rw [hxnorm] at hn
  nlinarith [norm_nonneg (capAffine s x)]

/-- At the seam the cap map is the identity, even without a nonzero-coordinate premise. -/
theorem capAffine_of_height_eq_zero (s : I) (x : Sphere) (hx : height x = 0) :
    capAffine s x = x.val := by
  apply WithLp.ofLp_injective 2
  change (capScale s x • first x, Complex.mk (realHeight x) (shiftedHeight s x)) =
    (x.val.fst, x.val.snd)
  have hs : capScale s x = 1 := by simp [capScale, shiftedHeight, hx]
  apply Prod.ext
  · rw [hs, one_smul]
    rfl
  · apply Complex.ext
    · rfl
    · change (1 - (s : ℝ)) * height x = height x
      rw [hx, mul_zero]

/-- At time zero the cap formula is the actual identity. -/
theorem capAffine_zero (x : Sphere) : capAffine 0 x = x.val := by
  apply WithLp.ofLp_injective 2
  change (capScale 0 x • first x, Complex.mk (realHeight x) (shiftedHeight 0 x)) =
    (x.val.fst, x.val.snd)
  ext <;> simp [capScale, shiftedHeight, first, realHeight, height]

open Classical in
/-- The cap formula, pasted with identity on the opposite half, in ambient coordinates. -/
@[expose]
def deformationAmbient {K : Set Sphere} (p : I × exterior K) : Ambient :=
  if 0 ≤ height p.2.val then capAffine p.1 p.2.val else p.2.val.val

/-- The entire uncapped side is fixed pointwise throughout the deformation. -/
theorem deformationAmbient_fixed {K : Set Sphere} (s : I) (x : exterior K)
    (hx : height x.val ≤ 0) : deformationAmbient (s, x) = x.val.val := by
  classical
  dsimp [deformationAmbient]
  split_ifs with h
  · exact capAffine_of_height_eq_zero s x.val (le_antisymm hx h)
  · rfl

theorem deformationAmbient_zero {K : Set Sphere} (x : exterior K) :
    deformationAmbient (0, x) = x.val.val := by
  classical
  dsimp [deformationAmbient]
  split_ifs <;> simp only [capAffine_zero]

/-- Sphere membership is proved on both actual closed-half pieces. -/
theorem deformationAmbient_mem_sphere {K : Set Sphere} (hK : CapAgreement K)
    (p : I × exterior K) : deformationAmbient p ∈ sphere (0 : Ambient) 1 := by
  classical
  dsimp [deformationAmbient]
  split_ifs with hp
  · exact capAffine_mem_sphere p.1 p.2.val (first_ne_zero_of_nonneg hK p.2 hp)
  · exact p.2.val.property

/-- The actual sphere-valued deformation. -/
@[expose]
def deformation {K : Set Sphere} (hK : CapAgreement K) (p : I × exterior K) : Sphere :=
  ⟨deformationAmbient p, deformationAmbient_mem_sphere hK p⟩

/-- The cap formula remains outside the removed set at every time. -/
theorem deformation_mem_exterior {K : Set Sphere} (hK : CapAgreement K)
    (p : I × exterior K) : deformation hK p ∈ exterior K := by
  classical
  by_cases hp : 0 ≤ height p.2.val
  · have ht : 0 ≤ height (deformation hK p) := by
      change 0 ≤ (WithLp.snd (deformationAmbient p)).im
      rw [deformationAmbient, ite_eq_left hp]
      exact (shiftedHeight_bounds p.1 p.2.val hp).1
    intro hk
    have hw := (hK (deformation hK p) ht).1 hk
    change (deformation hK p).val.fst = 0 at hw
    simp only [deformation, deformationAmbient, ite_eq_left hp, capAffine] at hw
    exact (smul_ne_zero (ne_of_gt (capScale_pos p.1 p.2.val))
      (first_ne_zero_of_nonneg hK p.2 hp)) hw
  · simp [deformation, deformationAmbient, hp, exterior]

@[simp]
theorem deformation_zero {K : Set Sphere} (hK : CapAgreement K) (x : exterior K) :
    deformation hK (0, x) = x.val := by
  apply Subtype.ext
  exact deformationAmbient_zero x

/-- Pointwise fixation on all of the actual lower complement. -/
theorem deformation_fixed {K : Set Sphere} (hK : CapAgreement K)
    (s : I) (x : exterior K) (hx : height x.val ≤ 0) : deformation hK (s, x) = x.val := by
  apply Subtype.ext
  exact deformationAmbient_fixed s x hx

/-- The end map takes every complement point to the closed lower complement. -/
theorem deformation_one_mem_lower {K : Set Sphere} (hK : CapAgreement K)
    (x : exterior K) : deformation hK (1, x) ∈ lowerExterior K := by
  refine ⟨deformation_mem_exterior hK (1, x), ?_⟩
  classical
  by_cases hx : 0 ≤ height x.val
  · change (WithLp.snd (deformationAmbient (1, x))).im ≤ 0
    rw [deformationAmbient, ite_eq_left hx]
    simp [capAffine, shiftedHeight]
  · rw [deformation_fixed hK 1 x (le_of_not_ge hx)]
    exact le_of_not_ge hx

/-- Away from the vanishing first coordinate the actual cap formula is continuous. -/
theorem continuousAt_capAffine {K : Set Sphere} (p : I × exterior K)
    (hw : first p.2.val ≠ 0) :
    ContinuousAt (fun q : I × exterior K ↦ capAffine q.1 q.2.val) p := by
  have hd : ‖first p.2.val‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hn : ContinuousAt (fun q : I × exterior K ↦
      height q.2.val ^ 2 - shiftedHeight q.1 q.2.val ^ 2) p := by
    dsimp [shiftedHeight]
    fun_prop
  have hden : ContinuousAt (fun q : I × exterior K ↦ ‖first q.2.val‖ ^ 2) p := by
    fun_prop
  have hscale : ContinuousAt (fun q : I × exterior K ↦ capScale q.1 q.2.val) p :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add (hn.div hden hd))
  unfold capAffine
  apply (WithLp.prod_continuous_toLp 2 ℂ ℂ).continuousAt.comp
  refine (hscale.smul (by fun_prop)).prodMk ?_
  simp_rw [Complex.mk_eq_add_mul_I]
  dsimp [shiftedHeight]
  fun_prop

/-- The seam lies in height zero even when the complement is not assumed open. -/
theorem height_eq_zero_of_mem_frontier {K : Set Sphere} (p : I × exterior K)
    (hp : p ∈ frontier {q : I × exterior K | 0 ≤ height q.2.val}) :
    height p.2.val = 0 := by
  have ht : Continuous (fun q : I × exterior K ↦ height q.2.val) := by fun_prop
  have hc : IsClosed {q : I × exterior K | 0 ≤ height q.2.val} :=
    isClosed_le continuous_const ht
  have hnonneg : 0 ≤ height p.2.val := by simpa [hc.closure_eq] using hp.1
  have hnot : ¬0 < height p.2.val := by
    intro hpos
    have ho : IsOpen {q : I × exterior K | 0 < height q.2.val} :=
      isOpen_lt continuous_const ht
    have hi : p ∈ interior {q : I × exterior K | 0 < height q.2.val} := by
      simpa [ho.interior_eq] using hpos
    exact hp.2 (interior_mono (fun q h ↦ by
      change 0 ≤ height q.2.val
      exact le_of_lt h) hi)
  exact le_antisymm (le_of_not_gt hnot) hnonneg

/-- The cap and identity maps paste continuously on the actual seam. -/
theorem continuous_deformationAmbient {K : Set Sphere} (hK : CapAgreement K) :
    Continuous (deformationAmbient (K := K)) := by
  classical
  have ht : Continuous (fun q : I × exterior K ↦ height q.2.val) := by fun_prop
  have hc : IsClosed {q : I × exterior K | 0 ≤ height q.2.val} :=
    isClosed_le continuous_const ht
  apply continuous_if
  · intro p hp
    exact capAffine_of_height_eq_zero p.1 p.2.val (height_eq_zero_of_mem_frontier p hp)
  · intro p hp
    have hnonneg : 0 ≤ height p.2.val := by simpa [hc.closure_eq] using hp
    exact (continuousAt_capAffine p (first_ne_zero_of_nonneg hK p.2 hnonneg)).continuousWithinAt
  · exact (continuous_subtypeVal.comp
      (continuous_subtypeVal.comp continuous_snd)).continuousOn

/-- Continuity in the intrinsic topology of the actual sphere. -/
@[fun_prop]
theorem continuous_deformation {K : Set Sphere} (hK : CapAgreement K) :
    Continuous (deformation hK) :=
  (continuous_deformationAmbient hK).subtype_mk _

/-- The actual continuous inclusion of the uncapped side. -/
@[expose]
def inclusion (K : Set Sphere) : C(lowerExterior K, exterior K) :=
  ContinuousMap.inclusion (lowerExterior_subset K)

/-- The actual endpoint retraction to the lower complement. -/
@[expose]
def retraction {K : Set Sphere} (hK : CapAgreement K) : C(exterior K, lowerExterior K) where
  toFun x := ⟨deformation hK (1, x), deformation_one_mem_lower hK x⟩
  continuous_toFun := (continuous_deformation hK).comp
    (continuous_const.prodMk continuous_id) |>.subtype_mk _

/-- Every lower-half point is fixed by the actual endpoint retraction. -/
@[simp]
theorem retraction_inclusion {K : Set Sphere} (hK : CapAgreement K) (x : lowerExterior K) :
    retraction hK (inclusion K x) = x := by
  apply Subtype.ext
  exact deformation_fixed hK 1 (inclusion K x) x.property.2

/-- The retraction and inclusion compose strictly to the identity, not just up to homotopy. -/
theorem retraction_comp_inclusion {K : Set Sphere} (hK : CapAgreement K) :
    (retraction hK).comp (inclusion K) = ContinuousMap.id (lowerExterior K) := by
  apply ContinuousMap.ext
  intro x
  exact retraction_inclusion hK x

/-- A strong deformation of the complement onto the actual uncapped side. -/
@[expose]
def strongHomotopy {K : Set Sphere} (hK : CapAgreement K) :
    ContinuousMap.Homotopy (ContinuousMap.id (exterior K))
      ((inclusion K).comp (retraction hK)) where
  toFun p := ⟨deformation hK p, deformation_mem_exterior hK p⟩
  continuous_toFun := (continuous_deformation hK).subtype_mk _
  map_zero_left x := Subtype.ext (deformation_zero hK x)
  map_one_left _ := rfl

/-- The actual strong homotopy fixes the whole lower complement pointwise. -/
@[simp]
theorem strongHomotopy_fixed {K : Set Sphere} (hK : CapAgreement K)
    (s : I) (x : lowerExterior K) : strongHomotopy hK (s, inclusion K x) = inclusion K x := by
  apply Subtype.ext
  exact deformation_fixed hK s (inclusion K x) x.property.2

/-- The native deformation-retract equivalence has inclusion as its forward map. -/
@[expose]
def homotopyEquiv {K : Set Sphere} (hK : CapAgreement K) : lowerExterior K ≃ₕ exterior K :=
  ContinuousMap.HomotopyEquiv.ofDeformationRetraction
    (inclusion K) (retraction hK) (retraction_inclusion hK)
    ⟨(strongHomotopy hK).symm⟩

/-- The forward equivalence is the actual hemisphere inclusion. -/
@[simp]
theorem homotopyEquiv_toFun {K : Set Sphere} (hK : CapAgreement K) :
    (homotopyEquiv hK).toFun = inclusion K :=
  ContinuousMap.HomotopyEquiv.ofDeformationRetraction_toFun
    (inclusion K) (retraction hK) (retraction_inclusion hK) _

/-- The inverse equivalence is the actual explicit endpoint retraction. -/
@[simp]
theorem homotopyEquiv_invFun {K : Set Sphere} (hK : CapAgreement K) :
    (homotopyEquiv hK).invFun = retraction hK :=
  ContinuousMap.HomotopyEquiv.ofDeformationRetraction_invFun
    (inclusion K) (retraction hK) (retraction_inclusion hK) _

/-- The marked fundamental-group equivalence at every actual lower-half basepoint. -/
@[expose]
def fundamentalGroupEquiv {K : Set Sphere} (hK : CapAgreement K) (x : lowerExterior K) :
    FundamentalGroup (lowerExterior K) x ≃* FundamentalGroup (exterior K) (inclusion K x) :=
  MulEquiv.ofBijective (FundamentalGroup.map (inclusion K) x) (by
    rw [← homotopyEquiv_toFun hK]
    exact (homotopyEquiv hK).fundamentalGroup_map_bijective x)

/-- The forward map is induced by the actual inclusion, at the actual image basepoint. -/
@[simp]
theorem fundamentalGroupEquiv_apply {K : Set Sphere} (hK : CapAgreement K)
    (x : lowerExterior K) (a : FundamentalGroup (lowerExterior K) x) :
    fundamentalGroupEquiv hK x a = FundamentalGroup.map (inclusion K) x a :=
  rfl

/-- The inverse map is induced by the actual endpoint retraction. Its basepoint equality is
pointwise fixation, so no arbitrary conjugating path is introduced. -/
@[simp]
theorem fundamentalGroupEquiv_symm_apply {K : Set Sphere} (hK : CapAgreement K)
    (x : lowerExterior K) (b : FundamentalGroup (exterior K) (inclusion K x)) :
    (fundamentalGroupEquiv hK x).symm b =
      FundamentalGroup.mapOfEq (retraction hK) (retraction_inclusion hK x) b := by
  obtain ⟨a, rfl⟩ := (fundamentalGroupEquiv hK x).surjective b
  rw [MulEquiv.symm_apply_apply, fundamentalGroupEquiv_apply]
  rw [← FundamentalGroup.mapOfEq_rfl]
  exact (FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id (retraction hK) (inclusion K)
    rfl (retraction_inclusion hK x) (retraction_comp_inclusion hK) a).symm

/-- The literal great circle removed in the concrete consumer. -/
@[expose]
def greatCircle : Set Sphere := {x | first x = 0}

theorem greatCircle_capAgreement : CapAgreement greatCircle := fun _ _ ↦ Iff.rfl

/-- The actual equatorial point with prescribed first phase. -/
@[expose]
def seamPoint (c : Circle) : Sphere :=
  ⟨WithLp.toLp 2 ((c : ℂ), 0), by
    rw [mem_sphere_zero_iff_norm, WithLp.norm_toLp_fst]
    exact c.norm_coe⟩

/-- The equator lies in the actual lower complement. -/
@[expose]
def seamLower (c : Circle) : lowerExterior greatCircle :=
  ⟨seamPoint c, by
    constructor
    · exact c.coe_ne_zero
    · simp [seamPoint, height]⟩

@[fun_prop]
theorem continuous_seamLower : Continuous seamLower := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (WithLp.homeomorphProd 2 ℂ ℂ).symm.continuous_toFun.comp
    (continuous_subtypeVal.prodMk continuous_const)

/-- The literal marked point `(1,0)`. -/
abbrev basepoint : lowerExterior greatCircle := seamLower 1

/-- First-phase reading in the entire literal great-circle complement. -/
@[expose]
def firstPhase : C(exterior greatCircle, Circle) where
  toFun x := ⟨‖first x.val‖⁻¹ • first x.val, by
    change ‖first x.val‖⁻¹ • first x.val ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property)⟩
  continuous_toFun := by
    have hf : Continuous (fun x : exterior greatCircle ↦ first x.val) := by fun_prop
    have hi : Continuous (fun x : exterior greatCircle ↦ ‖first x.val‖⁻¹) :=
      (continuous_norm.comp hf).inv₀ (fun x ↦ norm_ne_zero_iff.mpr x.property)
    exact (hi.smul hf).subtype_mk _

/-- The same phase on the actual lower complement. -/
abbrev lowerPhase : C(lowerExterior greatCircle, Circle) :=
  firstPhase.comp (inclusion greatCircle)

/-- Phase reading is exactly the original unit-circle phase on the equator. -/
@[simp]
theorem firstPhase_seamLower (c : Circle) :
    firstPhase (inclusion greatCircle (seamLower c)) = c := by
  apply Circle.ext
  change ‖(c : ℂ)‖⁻¹ • (c : ℂ) = (c : ℂ)
  simp

/-- The actual positive unit-circle loop in the lower complement. -/
@[expose]
def seamLoop : Path basepoint basepoint :=
  Circle.expLoop.map continuous_seamLower

/-- Its inclusion is the actual loop in the entire complement. -/
@[expose]
def exteriorLoop : Path (inclusion greatCircle basepoint) (inclusion greatCircle basepoint) :=
  seamLoop.map (inclusion greatCircle).continuous

/-- The included loop reads as the actual positive circle loop, with its actual endpoint cast. -/
theorem firstPhase_exteriorLoop :
    (exteriorLoop.map firstPhase.continuous).cast
      (firstPhase_seamLower 1).symm (firstPhase_seamLower 1).symm = Circle.expLoop := by
  apply Path.ext
  funext t
  exact firstPhase_seamLower (Circle.expLoop t)

/-- Phase reading in the lower complement gives the same actual positive circle loop. -/
theorem lowerPhase_seamLoop :
    (seamLoop.map lowerPhase.continuous).cast
      (firstPhase_seamLower 1).symm (firstPhase_seamLower 1).symm = Circle.expLoop := by
  apply Path.ext
  funext t
  exact firstPhase_seamLower (Circle.expLoop t)

/-- The positive seam loop has winding `+1` when read from the entire complement. -/
theorem exteriorLoop_winding :
    Circle.fundamentalGroupMulEquiv 1
      (FundamentalGroup.mapOfEq firstPhase (firstPhase_seamLower 1)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk exteriorLoop))) =
      Multiplicative.ofAdd 1 := by
  rw [ContinuousMap.mapOfEq_fromPath_mk, firstPhase_exteriorLoop]
  exact Circle.fundamentalGroupMulEquiv_expLoop

/-- The positive seam loop has winding `+1` when read from the lower complement. -/
theorem seamLoop_winding :
    Circle.fundamentalGroupMulEquiv 1
      (FundamentalGroup.mapOfEq lowerPhase (firstPhase_seamLower 1)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk seamLoop))) =
      Multiplicative.ofAdd 1 := by
  rw [ContinuousMap.mapOfEq_fromPath_mk, lowerPhase_seamLoop]
  exact Circle.fundamentalGroupMulEquiv_expLoop

/-- The literal strictly-upper point `(1/√2, i/√2)` on the actual sphere. -/
@[expose]
def upperPoint : Sphere :=
  ⟨WithLp.toLp 2 (((1 / Real.sqrt 2 : ℝ) : ℂ), Complex.I / (Real.sqrt 2 : ℂ)), by
    rw [mem_sphere_zero_iff_norm]
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hn : ‖WithLp.toLp 2
        (((1 / Real.sqrt 2 : ℝ) : ℂ), Complex.I / (Real.sqrt 2 : ℂ))‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Complex.norm_real, norm_div,
        Complex.norm_I, Real.norm_eq_abs, norm_one,
        abs_of_pos hpos]
      have hr : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
      nlinarith [hr]
    nlinarith [norm_nonneg (WithLp.toLp 2
      (((1 / Real.sqrt 2 : ℝ) : ℂ), Complex.I / (Real.sqrt 2 : ℂ)))]⟩

/-- The specified point is strictly inside the actual upper hemisphere. -/
theorem upperPoint_height_pos : 0 < height upperPoint := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  simpa only [upperPoint, height, WithLp.toLp_snd, Complex.div_ofReal_im, Complex.I_im]
    using one_div_pos.mpr hpos

/-- The strictly-upper point belongs to the literal great-circle complement. -/
@[expose]
def upperExterior : exterior greatCircle :=
  ⟨upperPoint, by
    change ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast (one_div_ne_zero (ne_of_gt (Real.sqrt_pos.2 (by norm_num))))⟩

/-- The actual endpoint map sends the specified upper point to the marked seam point. -/
theorem retraction_upperExterior :
    retraction greatCircle_capAgreement upperExterior = basepoint := by
  apply Subtype.ext
  apply Subtype.ext
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have ht := le_of_lt upperPoint_height_pos
  have hscale : capScale 1 upperPoint = Real.sqrt 2 := by
    simp [capScale, shiftedHeight, upperPoint, height, first, Complex.div_ofReal_im,
      Complex.norm_real]
    norm_num
  change deformationAmbient (1, upperExterior) = (seamPoint 1).val
  change (if 0 ≤ height upperPoint then capAffine 1 upperPoint else upperPoint.val) =
    (seamPoint 1).val
  rw [ite_eq_left ht]
  apply WithLp.ofLp_injective 2
  change (capScale 1 upperPoint • first upperPoint,
    Complex.mk (realHeight upperPoint) (shiftedHeight 1 upperPoint)) =
    ((1 : ℂ), (0 : ℂ))
  rw [hscale]
  apply Prod.ext
  · change (Real.sqrt 2 : ℝ) • ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1
    simp [Complex.real_smul, ne_of_gt hpos]
  · apply Complex.ext <;> simp [shiftedHeight, upperPoint, realHeight,
      height, Complex.div_ofReal_re]

end TauCeti.StraightCapComplement
