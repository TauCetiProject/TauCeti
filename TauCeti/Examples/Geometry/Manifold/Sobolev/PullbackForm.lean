/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Manifold.Sobolev.DifferentialNorm
public import TauCeti.Geometry.Manifold.Sobolev.Map.Jacobian
public import TauCeti.Geometry.Manifold.Sobolev.Map.PullbackForm
import TauCeti.Analysis.InnerProductSpace.Euclidean.VolumeForm
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.InnerProductSpace.Radial.Stretch
import TauCeti.Analysis.Sobolev.WeakDeriv.NormRpow
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.InnerProductSpace
import TauCeti.MeasureTheory.Function.MemLpLoc.NormInv

/-!
# Examples: pullback of differential forms along Sobolev maps

Checks of `TauCeti.RoughForm.pullbackAlong`.

* In degree zero the pullback is composition with `f`, whatever the family `Df`
  (`pullbackAlong_apply_degree_zero`).
* The real and imaginary parts of the pullback of a complex-valued form are the pullbacks of its
  real and imaginary parts (`re_pullbackAlong`, `im_pullbackAlong`).
* For the map `t ↦ |t|^{1/2}` of the line, which is not differentiable at `0`, the pullback of
  every continuous one-form is locally `Lᵖ` for `1 ≤ p < 2` (`memLpLocForm_pullbackAlong_sqrtAbs`).
* The map `f(x) = |x|^{-1/2} x` of the plane is in `W^{1,p}_loc` exactly for `p < 4`
  (`isSobolevMap_radialSqrt_iff`). For the area form `ω = dy₀ ∧ dy₁`
  (`riemannianVolumeForm_plane_apply`), `f^♯ω = J_f dx₀ ∧ dx₁` with `J_f = |x|⁻¹ / 2`
  (`pullbackAlong_radialSqrt_ae_eq`), which is locally `L^q` exactly for `q < 2`
  (`memLpLocForm_pullbackAlong_radialSqrt_iff`). The critical exponents satisfy `2 = 4 / 2`, as in
  `TauCeti.IsSobolevMap.memLpLocForm_pullbackAlong` for two-forms.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold

namespace TauCeti.PullbackFormCheck

variable {E H M E' H' N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → N}
  {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)} {k : ℕ}

/-- In degree zero, `f^♯ω = ω ∘ f`. -/
theorem pullbackAlong_apply_degree_zero (ω : RoughForm J N F 0) (x : M) :
    RoughForm.pullbackAlong f Df ω x 0 = ω (f x) 0 := by
  rw [RoughForm.pullbackAlong_apply]
  exact congrArg _ (Subsingleton.elim _ _)

/-- The real part of the pullback is the pullback of the real part. -/
theorem re_pullbackAlong (ω : RoughForm J N ℂ k) (x : M) (v : Fin k → TangentSpace I x) :
    (RoughForm.pullbackAlong f Df ω x v).re =
      RoughForm.pullbackAlong f Df (RoughForm.mapCoeff Complex.reCLM ω) x v := by
  simp

/-- The imaginary part of the pullback is the pullback of the imaginary part. -/
theorem im_pullbackAlong (ω : RoughForm J N ℂ k) (x : M) (v : Fin k → TangentSpace I x) :
    (RoughForm.pullbackAlong f Df ω x v).im =
      RoughForm.pullbackAlong f Df (RoughForm.mapCoeff Complex.imCLM ω) x v := by
  simp

/-- The pullback of a continuous one-form along `t ↦ |t|^{1/2}` is locally `Lᵖ` for
`1 ≤ p < 2`. -/
theorem memLpLocForm_pullbackAlong_sqrtAbs {p : ℝ≥0∞} (hp : 1 ≤ p) (hp2 : p < 2)
    {ω : RoughForm 𝓘(ℝ) ℝ F 1} (hω : IsSmoothForm 𝓘(ℝ) 0 ω) :
    MemLpLocForm 𝓘(ℝ) p (RoughForm.pullbackAlong (fun t : ℝ ↦ ‖t‖ ^ (1 / 2 : ℝ))
      DifferentialNormCheck.sqrtAbsDeriv ω) := by
  simpa using ((DifferentialNormCheck.isSobolevMap_sqrtAbs_iff hp).2 hp2).memLpLocForm_pullbackAlong
    DifferentialNormCheck.hasWeakMFDerivMap_sqrtAbs hω

/-! ### The map `x ↦ |x|^{-1/2} x` of the plane -/

section RadialSqrt

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The standard orientation of the plane. -/
noncomputable def planeOrientation : Manifold.Orientation 𝓘(ℝ, ℝ²) ℝ² (Fin 2) :=
  .model (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp)

/-- `planeOrientation` is the constant orientation in which the standard basis is positive. -/
theorem planeOrientation_def : planeOrientation =
    .model (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp) := by rfl

/-- The volume form of the plane is `dx₀ ∧ dx₁`. -/
theorem riemannianVolumeForm_plane_apply (x : ℝ²) (v : Fin 2 → TangentSpace 𝓘(ℝ, ℝ²) x) :
    riemannianVolumeForm planeOrientation x v =
      (show ℝ² from v 0) 0 * (show ℝ² from v 1) 1 -
        (show ℝ² from v 1) 0 * (show ℝ² from v 0) 1 := by
  have : Fact (Module.finrank ℝ ℝ² = 2) := ⟨finrank_euclideanSpace_fin⟩
  rw [planeOrientation, riemannianVolumeForm_model_eq_volumeFormL]
  -- The tangent space of the plane at `x` is a type synonym of the plane.
  exact (Orientation.volumeFormL_apply _ _).trans
    (EuclideanSpace.volumeForm_basisFun_orientation_two v)

/-- The map `x ↦ |x|^{-1/2} x` of the plane. -/
noncomputable def radialSqrt (x : ℝ²) : ℝ² := ‖x‖ ^ (-(1 / 2) : ℝ) • x

/-- The value of `radialSqrt` at a point. -/
theorem radialSqrt_apply (x : ℝ²) : radialSqrt x = ‖x‖ ^ (-(1 / 2) : ℝ) • x := by rfl

/-- `radialSqrt` is the radial stretch `x ↦ ‖x‖ ^ (a - 1) • x` for `a = 1 / 2`. -/
theorem radialSqrt_eq : radialSqrt = fun x : ℝ² ↦ ‖x‖ ^ ((1 / 2 : ℝ) - 1) • x := by
  funext x
  rw [radialSqrt_apply]
  norm_num

/-- `radialSqrt` is continuous, also at the origin. -/
theorem continuous_radialSqrt : Continuous radialSqrt := by
  rw [radialSqrt_eq]
  exact continuous_norm_rpow_smul_self (by norm_num)

/-- `radialSqrt` has a weak differential. -/
theorem exists_hasWeakMFDerivMap_radialSqrt :
    ∃ Df, HasWeakMFDerivMap 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) radialSqrt Df := by
  have h := hasWeakFDerivOn_norm_rpow_smul_self (E := ℝ²) (μ := volume) (p := (1 / 2 : ℝ) - 1)
    (by norm_num) ⊤
  rw [← radialSqrt_eq] at h
  -- The tangent spaces of the plane are type synonyms of the plane.
  exact ⟨fun x ↦ show ℝ² →L[ℝ] ℝ² from _, hasWeakMFDerivMap_modelWithCornersSelf_iff.2 <|
    hasWeakMFDerivFun_modelWithCornersSelf_iff.2 h⟩

variable {Df : (x : ℝ²) → TangentSpace 𝓘(ℝ, ℝ²) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ²) (radialSqrt x)}

/-- Almost every point is not the origin, and there every weak differential of `radialSqrt` is its
classical derivative. -/
private theorem ae_ne_zero_and_eq_fderiv (h : HasWeakMFDerivMap 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) radialSqrt Df) :
    ∀ᵐ x : ℝ², x ≠ 0 ∧ Df x = fderiv ℝ (fun y : ℝ² ↦ ‖y‖ ^ ((1 / 2 : ℝ) - 1) • y) x := by
  have h1 := hasWeakMFDerivFun_modelWithCornersSelf_iff.1
    (hasWeakMFDerivMap_modelWithCornersSelf_iff.1 h)
  rw [radialSqrt_eq] at h1
  have h2 := h1.ae_eq (hasWeakFDerivOn_norm_rpow_smul_self (p := (1 / 2 : ℝ) - 1) (by norm_num) ⊤)
  rw [Opens.coe_top, Measure.restrict_univ] at h2
  filter_upwards [h2, Measure.ae_ne volume (0 : ℝ²)] with x hx hx0
  exact ⟨hx0, hx.trans (fderiv_norm_rpow_smul_self_of_ne _ hx0).symm⟩

/-- On the plane `‖x‖ ^ s` is locally `Lᵖ` exactly for `p` below the critical exponent `-2 / s`. -/
private theorem memLpLoc_norm_rpow_plane_iff {p r : ℝ≥0∞} {s : ℝ}
    (hs : s * r.toReal = -2) : MemLpLoc p univ (fun x : ℝ² ↦ ‖x‖ ^ s) ↔ p < r := by
  have hr : r ≠ ∞ := by
    rintro rfl
    simp at hs
  have key {q : ℝ≥0∞} (hq : q ≠ ∞) : MemLpLoc q univ (fun x : ℝ² ↦ ‖x‖ ^ s) ↔ q < r := by
    rw [memLpLoc_norm_rpow_iff Filter.univ_mem hq, finrank_euclideanSpace_fin,
      ← ENNReal.toReal_lt_toReal hq hr]
    have hr0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
    have hs0 : s < 0 := by nlinarith
    push_cast
    rw [← hs]
    exact mul_lt_mul_left_of_neg hs0
  rcases eq_or_ne p ∞ with rfl | hp
  · exact iff_of_false (fun h ↦ lt_irrefl r ((key hr).1 (h.mono_exponent le_top))) not_top_lt
  · exact key hp

/-- The map `x ↦ |x|^{-1/2} x` of the plane is in `W^{1,p}_loc` exactly for `p < 4`. -/
theorem isSobolevMap_radialSqrt_iff {p : ℝ≥0∞} :
    IsSobolevMap 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) p radialSqrt ↔ p < 4 := by
  obtain ⟨Df, h⟩ := exists_hasWeakMFDerivMap_radialSqrt
  rw [isSobolevMap_iff_memLpLocM_mfderivNorm continuous_radialSqrt h
      (isContinuousTangentNorm_modelSpace ℝ²) (isContinuousTangentNorm_modelSpace ℝ²),
    memLpLocM_modelWithCornersSelf_iff,
    ← memLpLoc_norm_rpow_plane_iff (s := -(1 / 2)) (by norm_num)]
  -- Off the origin `‖Df x‖ = ‖x‖ ^ (-1/2)`, the stretch in the direction orthogonal to `x`.
  have hnorm : mfderivNorm (I := 𝓘(ℝ, ℝ²)) (J := 𝓘(ℝ, ℝ²)) (fun _ ↦ normSeminorm ℝ ℝ²)
      (fun _ ↦ normSeminorm ℝ ℝ²) radialSqrt Df =ᵐ[volume.restrict univ]
      fun x ↦ ‖x‖ ^ (-(1 / 2) : ℝ) := by
    rw [Measure.restrict_univ]
    filter_upwards [ae_ne_zero_and_eq_fderiv h] with x ⟨hx0, hx⟩
    rw [mfderivNorm_modelSpace, hx]
    refine (norm_fderiv_norm_rpow_smul_self (by simp) _ hx0).trans ?_
    norm_num
  exact ⟨fun H ↦ H.congr_ae hnorm, fun H ↦ H.congr_ae hnorm.symm⟩

/-- The Jacobian of `x ↦ |x|^{-1/2} x` is `|x|⁻¹ / 2`, for every weak differential. -/
theorem orientedJacobianAlong_radialSqrt_ae_eq
    (h : HasWeakMFDerivMap 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) radialSqrt Df) :
    ∀ᶠ x in Manifold.ae 𝓘(ℝ, ℝ²) ℝ²,
      orientedJacobianAlong planeOrientation planeOrientation radialSqrt Df x = ‖x‖⁻¹ / 2 := by
  rw [Manifold.ae_modelWithCornersSelf volume]
  filter_upwards [ae_ne_zero_and_eq_fderiv h] with x ⟨hx0, hx⟩
  rw [planeOrientation, orientedJacobianAlong_model, hx]
  refine (det_fderiv_norm_rpow_smul_self _ hx0).trans ?_
  rw [finrank_euclideanSpace_fin, ← Real.rpow_mul_natCast (norm_nonneg x), ← Real.rpow_neg_one]
  norm_num
  ring

/-- For `f(x) = |x|^{-1/2} x` and the area form of the plane, `f^♯(dy₀ ∧ dy₁) = J_f dx₀ ∧ dx₁` with
`J_f = |x|⁻¹ / 2`, for every weak differential of `f`. -/
theorem pullbackAlong_radialSqrt_ae_eq
    (h : HasWeakMFDerivMap 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) radialSqrt Df) :
    ∀ᶠ x in Manifold.ae 𝓘(ℝ, ℝ²) ℝ²,
      RoughForm.pullbackAlong radialSqrt Df (riemannianVolumeForm planeOrientation) x =
        (‖x‖⁻¹ / 2) • riemannianVolumeForm planeOrientation x :=
  (orientedJacobianAlong_radialSqrt_ae_eq h).mono fun _ hx ↦
    pullbackAlong_riemannianVolumeForm_apply_eq_smul_iff.2 hx

/-- The pullback of the area form along `x ↦ |x|^{-1/2} x` is locally `L^q` exactly for `q < 2`. -/
theorem memLpLocForm_pullbackAlong_radialSqrt_iff {q : ℝ≥0∞}
    (h : HasWeakMFDerivMap 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²) radialSqrt Df) :
    MemLpLocForm 𝓘(ℝ, ℝ²) q
      (RoughForm.pullbackAlong radialSqrt Df (riemannianVolumeForm planeOrientation)) ↔ q < 2 := by
  have : Fact (Module.finrank ℝ ℝ² = 2) := ⟨finrank_euclideanSpace_fin⟩
  -- The coefficients of the area form are constant.
  let L := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.volumeFormL
  have hL (x : ℝ²) : riemannianVolumeForm planeOrientation x = L :=
    riemannianVolumeForm_model_eq_volumeFormL _ _ x
  have hL0 : ‖L‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 ↦
    riemannianVolumeForm_apply_ne_zero planeOrientation 0 ((hL 0).trans h0)
  have hω : RoughForm.pullbackAlong radialSqrt Df (riemannianVolumeForm planeOrientation)
      =ᵐ[volume.restrict univ] fun x ↦ (‖x‖⁻¹ / 2) • L := by
    rw [Measure.restrict_univ, ← Manifold.ae_modelWithCornersSelf]
    exact (pullbackAlong_radialSqrt_ae_eq h).mono fun x hx ↦
      hx.trans (congrArg ((‖x‖⁻¹ / 2) • ·) (hL x))
  have hnorm (x : ℝ²) : ‖(‖x‖⁻¹ / 2) • L‖ = ‖L‖ / 2 * ‖x‖ ^ (-1 : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.rpow_neg_one]
    ring
  rw [memLpLocForm_modelWithCornersSelf_iff,
    ← memLpLoc_norm_rpow_plane_iff (s := -1) (by norm_num)]
  have hmeas : Measurable fun x : ℝ² ↦ ‖x‖ ^ (-1 : ℝ) := measurable_norm.pow_const _
  refine Iff.trans ⟨fun H ↦ H.congr_ae hω, fun H ↦ H.congr_ae hω.symm⟩
    ⟨fun H ↦ (H.const_smul (2 / ‖L‖)).of_le hmeas.aestronglyMeasurable (.of_forall fun x ↦ ?_),
      fun H ↦ (H.const_smul (‖L‖ / 2)).of_le (by fun_prop) (.of_forall fun x ↦ ?_)⟩
  · rw [Pi.smul_apply, norm_smul, hnorm, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact (by field_simp : _ = _).le
  · rw [Pi.smul_apply, hnorm, smul_eq_mul, Real.norm_of_nonneg (by positivity)]

end RadialSqrt

end TauCeti.PullbackFormCheck
