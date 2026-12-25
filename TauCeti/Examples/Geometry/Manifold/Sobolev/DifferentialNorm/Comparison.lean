/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Norm.WithMetric
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Examples: the norm of a differential for two metrics on the line

Checks of the comparison of differential norms for comparable tangent norms and densities
(`TauCeti.Geometry.Manifold.MFDeriv.Norm.Comparison`) and for comparable Riemannian metrics
(`TauCeti.Geometry.Manifold.MFDeriv.Norm.WithMetric`), on the line with the metrics `dx²` and
`4 dx²`.

* Each of the two metrics is at most `2 ^ 2` times the other (`flat_le`, `quad_le`), so they compare
  with the factor `a = 2`.
* The identity into `(ℝ, dx²)` has `‖Df‖ = 1` for the source metric `dx²` and `‖Df‖ = 1 / 2` for
  `4 dx²` (`norm_mfderiv_id_flat`, `norm_mfderiv_id_quad`): the factor `1 / a` is attained.
* On `[0, 1]`, the `Lᵖ` norm of `‖Df‖` for the doubled norm and the measure `2 dx` is exactly
  `2 ^ (1 / p) / 2` times that for the norm and measure of the line (`eLpNorm_mfderivNorm_id`): the
  lower bound `c ^ (1 / p) / (a * b)` of `TauCeti.rpow_div_mul_eLpNorm_mfderivNorm_restrict_le` is
  attained with `c = a = 2` and `b = 1`.
-/

public section

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti.DifferentialNormComparisonCheck

open WithMetric

/-- The metric `dx²` on the line. -/
noncomputable abbrev flat : ContMDiffRiemannianMetric 𝓘(ℝ) ω ℝ fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x :=
  riemannianMetricVectorSpace ℝ

/-- The metric `4 dx²` on the line. -/
noncomputable abbrev quad : ContMDiffRiemannianMetric 𝓘(ℝ) ω ℝ fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x :=
  flat.rescale (fun _ ↦ 4) contMDiff_const fun _ ↦ four_pos

/-- `4 dx²` is at most `2 ^ 2` times `dx²`, with equality. -/
theorem quad_le (x : ℝ) (v : TangentSpace 𝓘(ℝ) x) :
    quad.inner x v v ≤ ((2 : ℝ≥0) : ℝ) ^ 2 * flat.inner x v v := by
  rw [ContMDiffRiemannianMetric.rescale_inner]
  norm_num

/-- `dx²` is at most `2 ^ 2` times `4 dx²`. -/
theorem flat_le (x : ℝ) (v : TangentSpace 𝓘(ℝ) x) :
    flat.inner x v v ≤ ((2 : ℝ≥0) : ℝ) ^ 2 * quad.inner x v v := by
  have h : 0 ≤ flat.inner x v v := flat.toRiemannianMetric.inner_self_nonneg x v
  rw [ContMDiffRiemannianMetric.rescale_inner, NNReal.coe_ofNat]
  linarith

/-- The norm of `4 dx²` is twice the norm of `dx²`. -/
theorem seminorm_quad (x : ℝ) (v : TangentSpace 𝓘(ℝ) x) :
    quad.toRiemannianMetric.seminorm x v = 2 * flat.toRiemannianMetric.seminorm x v := by
  rw [RiemannianMetric.seminorm_apply, RiemannianMetric.seminorm_apply,
    ← Real.sqrt_sq (zero_le_two : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by positivity)]
  refine congrArg Real.sqrt ((ContMDiffRiemannianMetric.rescale_inner _ _ _ _ x v v).trans ?_)
  exact congrArg (· * flat.inner x v v) (by norm_num)

/-- Some tangent vector of the line has nonzero norm for `dx²`. -/
private theorem exists_seminorm_flat_ne_zero (x : ℝ) :
    ∃ v, flat.toRiemannianMetric.seminorm x v ≠ 0 := by
  refine ⟨(1 : ℝ), fun h ↦ (flat.pos x (1 : ℝ) (one_ne_zero (α := ℝ))).ne' ?_⟩
  exact (flat.toRiemannianMetric.seminorm_sq x (1 : ℝ)).symm.trans
    ((congrArg (· ^ 2) h).trans (zero_pow two_ne_zero))

/-- The identity from `(ℝ, dx²)` to `(ℝ, dx²)` has a differential of norm `1`. -/
theorem norm_mfderiv_id_flat (x : WithMetric flat) :
    ‖(mfderiv 𝓘(ℝ) 𝓘(ℝ) (toWithMetric flat) x.ofWithMetric).comp
      ((ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) x.ofWithMetric)).comp
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) ofWithMetric x))‖ = 1 := by
  refine (norm_toWithMetric_comp_ofWithMetric (f := id)
    (Df := fun x : ℝ ↦ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) x)) flat flat x).trans ?_
  exact mfderivNorm_eq_one (fun _ ↦ by simp only [ContinuousLinearMap.id_apply, id_eq])
    (exists_seminorm_flat_ne_zero _)

/-- The identity from `(ℝ, 4 dx²)` to `(ℝ, dx²)` has a differential of norm `1 / 2`. -/
theorem norm_mfderiv_id_quad (x : WithMetric quad) :
    ‖(mfderiv 𝓘(ℝ) 𝓘(ℝ) (toWithMetric flat) x.ofWithMetric).comp
      ((ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) x.ofWithMetric)).comp
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) ofWithMetric x))‖ = 1 / 2 := by
  refine (norm_toWithMetric_comp_ofWithMetric (f := id)
    (Df := fun x : ℝ ↦ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) x)) quad flat x).trans ?_
  rw [mfderivNorm_apply]
  obtain ⟨v, hv⟩ := exists_seminorm_flat_ne_zero x.ofWithMetric
  refine Seminorm.opNorm_eq_of_forall_apply_eq (fun v ↦ ?_) ⟨v, ?_⟩
  · rw [seminorm_quad, ← mul_assoc, one_div, inv_mul_cancel₀ two_ne_zero, one_mul]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, id_eq]
  · rw [seminorm_quad]
    exact mul_ne_zero two_ne_zero hv

/-- The differential of the identity of the line has norm `1`. -/
theorem mfderivNorm_id (x : ℝ) :
    mfderivNorm (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) (fun _ ↦ normSeminorm ℝ ℝ) (fun _ ↦ normSeminorm ℝ ℝ) id
      (fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) x)) x = 1 :=
  (mfderivNorm_modelSpace _ _ x).trans ContinuousLinearMap.norm_id

/-- **The lower bound is attained.** For `f = id` on `[0, 1]`, doubling the norm of the source and
the measure multiplies the `Lᵖ` norm of `‖Df‖` by exactly `2 ^ (1 / p) / 2`. -/
theorem eLpNorm_mfderivNorm_id {p : ℝ≥0∞} :
    eLpNorm (mfderivNorm (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) (fun _ ↦ (2 : ℝ≥0) • normSeminorm ℝ ℝ)
        (fun _ ↦ normSeminorm ℝ ℝ) (id : ℝ → ℝ)
          fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) x)) p
        ((volume.withDensity fun _ ↦ 2).restrict (Icc 0 1)) =
      2 ^ (1 / p).toReal / 2 *
        eLpNorm (mfderivNorm (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) (fun _ ↦ normSeminorm ℝ ℝ)
          (fun _ ↦ normSeminorm ℝ ℝ) (id : ℝ → ℝ)
          fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) x)) p
          (volume.restrict (Icc 0 1)) := by
  have h (x : ℝ) : mfderivNorm (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) (fun _ ↦ (2 : ℝ≥0) • normSeminorm ℝ ℝ)
      (fun _ ↦ normSeminorm ℝ ℝ) id
        (fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) x)) x = (2 : ℝ)⁻¹ • (1 : ℝ) := by
    refine (mfderivNorm_smul_left (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) (ν := fun _ ↦ normSeminorm ℝ ℝ)
      (2 : ℝ≥0) x).trans ?_
    rw [mfderivNorm_id, NNReal.coe_ofNat, smul_eq_mul]
  rw [funext h, funext mfderivNorm_id, withDensity_const, Measure.restrict_smul,
    eLpNorm_smul_measure_of_ne_zero two_ne_zero]
  have h2 : eLpNorm (fun _ : ℝ ↦ (2 : ℝ)⁻¹ • (1 : ℝ)) p (volume.restrict (Icc 0 1)) =
      ‖(2 : ℝ)⁻¹‖ₑ * eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) p (volume.restrict (Icc 0 1)) :=
    eLpNorm_const_smul (2 : ℝ)⁻¹ (fun _ : ℝ ↦ (1 : ℝ)) p _
  rw [h2, Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat, smul_eq_mul, ← mul_assoc, ← div_eq_mul_inv]

end TauCeti.DifferentialNormComparisonCheck
