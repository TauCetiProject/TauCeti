/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.MeasureTheory.Varifold.Circle
public import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Flow

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Dynamics.Flow.VectorField
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# The unit circle moved by a dilating flow

Let `C ⊆ ℂ` be the unit circle and `X(y) = ψ(y) y`, where the cutoff `ψ` is `1` on the closed disc
of radius `2` and `0` outside the disc of radius `3`
(`TauCeti.Examples.CircleVarifold.dilationField`). While `e^t < 2`, the flow `φ` of `X` dilates `C`
to the circle of radius `e^t`, so that `‖(φ_t)_# [C]‖` is the length measure of that circle and the
mass is `2π e^t`. Its derivative at `t = 0` is `2π`, which is `δ[C](X)` computed from the formula
`δ[C](X) = ∫_C ⟪x, X(x)⟫ dH¹(x)`. This is `Euclidean.hasDerivAt_weight_pushforward_flow_zero` for
the circle, with both sides computed independently.

The theorem at the other times gives `δ((φ_t)_# [C])(X) = 2π e^t`
(`TauCeti.Examples.CircleVarifold.firstVariation_pushforward_circleVarifold_dilationField`).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §39.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Real Euclidean Metric Filter Topology
open scoped Distributions RealInnerProductSpace

namespace TauCeti.Examples.CircleVarifold

/-! ### The field -/

/-- A cutoff which is `1` on the closed disc of radius `2` and `0` outside the disc of radius
`3`. -/
private def dilationCutoff : ContDiffBump (0 : ℂ) := ⟨2, 3, two_pos, by norm_num⟩

/-- The cutoff vanishes outside the disc of radius `3`. -/
private theorem dilationCutoff_eq_zero {y : ℂ} (hy : 3 ≤ ‖y‖) : dilationCutoff y = 0 :=
  dilationCutoff.zero_of_le_dist (by rw [dist_zero_right]; exact hy)

/-- The cutoff is `1` on the closed disc of radius `2`. -/
private theorem dilationCutoff_eq_one {y : ℂ} (hy : ‖y‖ ≤ 2) : dilationCutoff y = 1 :=
  dilationCutoff.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy)

/-- The field `X(y) = ψ(y) y` on the plane, where the cutoff `ψ` is `1` on the closed disc of radius
`2` and `0` outside the disc of radius `3`. -/
def dilationField : 𝓓^{1}((⊤ : Opens ℂ), ℂ) where
  toFun y := dilationCutoff y • y
  contDiff' := dilationCutoff.contDiff.smul contDiff_id
  hasCompactSupport' := dilationCutoff.hasCompactSupport.smul_right (f' := fun y : ℂ ↦ y)
  tsupport_subset' := fun _ _ ↦ mem_univ _

/-- The defining formula of the field. -/
private theorem dilationField_def (y : ℂ) : dilationField y = dilationCutoff y • y := (rfl)

/-- On the closed disc of radius `2` the field is the position field. -/
theorem dilationField_of_norm_le {y : ℂ} (hy : ‖y‖ ≤ 2) : dilationField y = y := by
  rw [dilationField_def, dilationCutoff_eq_one hy, one_smul]

/-- The field vanishes outside the disc of radius `3`. -/
theorem dilationField_of_le_norm {y : ℂ} (hy : 3 ≤ ‖y‖) : dilationField y = 0 := by
  rw [dilationField_def, dilationCutoff_eq_zero hy, zero_smul]

/-- The field is supported in the closed disc of radius `3`. -/
theorem tsupport_dilationField_subset : tsupport dilationField ⊆ closedBall 0 3 := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hy (dilationField_of_le_norm (not_le.1 h).le)

/-- **`δ[C](X) = 2π`**, computed from the formula for the first variation of the circle: on the
circle, `X` is the outer unit normal. -/
theorem firstVariation_circleVarifold_dilationField :
    firstVariation circleVarifold dilationField = 2 * π := by
  have h1 (θ : ℝ) : ⟪circleMap 0 1 θ, dilationField (circleMap 0 1 θ)⟫ = 1 := by
    have hn : ‖circleMap 0 1 θ‖ = 1 := by simp
    rw [dilationField_of_norm_le (by rw [hn]; norm_num), real_inner_self_eq_norm_sq, hn, one_pow]
  rw [firstVariation_circleVarifold_apply]
  simp only [h1]
  rw [setIntegral_const, Real.volume_real_Icc_of_le two_pi_pos.le, sub_zero, smul_eq_mul, mul_one]

/-! ### The flow -/

variable {φ : _root_.Flow ℝ ℂ} {t : ℝ}

/-- As long as an orbit of the flow of `dilationField` stays in the closed disc of radius `2`, it is
`t ↦ e^t y`. -/
theorem flow_dilationField_apply
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ ⇑dilationField) {y : ℂ}
    (hy : ‖y‖ ≤ 2) (ht : Real.exp t * ‖y‖ ≤ 2) : φ t y = Real.exp t • y := by
  obtain ⟨C, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport dilationField.hasCompactSupport
    dilationField.contDiff one_ne_zero
  have hγ : IsIntegralCurveOn (fun s : ℝ ↦ Real.exp s • y) (fun _ z ↦ dilationField z)
      (uIcc 0 t) := fun s hs ↦ by
    have hs2 : ‖Real.exp s • y‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      rcases le_total 0 t with h0 | h0
      · rw [uIcc_of_le h0] at hs
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hs.2) (norm_nonneg y)).trans ht
      · rw [uIcc_of_ge h0] at hs
        exact (mul_le_of_le_one_left (norm_nonneg y) (Real.exp_le_one_iff.2 hs.2)).trans hy
    exact ((Real.hasDerivAt_exp s).smul_const y).hasDerivWithinAt.congr_deriv
      (dilationField_of_norm_le hs2).symm
  have h := eq_flowOfLipschitz_of_isIntegralCurveOn hL hγ Subset.rfl
  rw [eq_flowOfLipschitz_of_forall_isIntegralCurve hL hφ]
  simpa only [Real.exp_zero, one_smul] using h.symm

/-- At a point of the unit circle, the time-`t` map of the flow has differential `e^t` while
`e^t < 2`. -/
private theorem fderiv_flow_dilationField
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ ⇑dilationField) {y : ℂ}
    (hy : ‖y‖ = 1) (ht : Real.exp t < 2) :
    fderiv ℝ (φ t) y = Real.exp t • ContinuousLinearMap.id ℝ ℂ := by
  have h1 : ∀ᶠ z in 𝓝 y, ‖z‖ < 2 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (hy.trans_lt one_lt_two)
  have h2 : ∀ᶠ z in 𝓝 y, Real.exp t * ‖z‖ < 2 :=
    (isOpen_lt (continuous_const.mul continuous_norm) continuous_const).mem_nhds
      (show Real.exp t * ‖y‖ < 2 by rwa [hy, mul_one])
  have h : φ t =ᶠ[𝓝 y] fun z ↦ Real.exp t • z := by
    filter_upwards [h1, h2] with z hz1 hz2
    exact flow_dilationField_apply hφ hz1.le hz2.le
  rw [h.fderiv_eq]
  exact ((hasFDerivAt_id y).const_smul (Real.exp t)).fderiv

/-- **The flow dilates the circle**: while `e^t < 2`, the weight of `(φ_t)_# [C]` is the length
measure of the circle of radius `e^t`. -/
theorem weight_pushforward_circleVarifold_dilationField
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ ⇑dilationField) (ht : Real.exp t < 2) :
    weight (pushforward (φ t) (⊤ : Opens ℂ) circleVarifold) =
      μHE[1].restrict (sphere (0 : ℂ) (Real.exp t)) := by
  have hjac : (fun p : (⊤ : Opens ℂ) × grassmannian ℝ ℂ 1 ↦
      ENNReal.ofReal (grassmannian.jacobian (fderiv ℝ (φ t) p.1) p.2)) =ᵐ[circleVarifold]
        fun _ ↦ ENNReal.ofReal (Real.exp t) := by
    filter_upwards [ae_norm_eq_one_and_apply_eq_zero_circleVarifold] with p hp
    rw [fderiv_flow_dilationField hφ hp.1 ht, grassmannian.jacobian_smul, grassmannian.jacobian_id,
      pow_one, mul_one, Real.abs_exp]
  have hmap : (fun p : (⊤ : Opens ℂ) × grassmannian ℝ ℂ 1 ↦ φ t p.1)
      =ᵐ[ENNReal.ofReal (Real.exp t) • circleVarifold] fun p ↦ Real.exp t • (p.1 : ℂ) := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_norm_eq_one_and_apply_eq_zero_circleVarifold] with p hp
    exact flow_dilationField_apply hφ (hp.1.trans_le one_le_two)
      (by rw [hp.1, mul_one]; exact ht.le)
  have hfst : Measurable fun p : (⊤ : Opens ℂ) × grassmannian ℝ ℂ 1 ↦ (p.1 : ℂ) :=
    measurable_subtypeVal.comp measurable_fst
  have hsmul : Measurable fun y : ℂ ↦ Real.exp t • y := (continuous_const_smul _).measurable
  have hsmulfst : Measurable fun p : (⊤ : Opens ℂ) × grassmannian ℝ ℂ 1 ↦
      Real.exp t • (p.1 : ℂ) := hsmul.comp hfst
  have hweight : circleVarifold.map (fun p ↦ Real.exp t • (p.1 : ℂ)) =
      (weight circleVarifold).map fun y ↦ Real.exp t • y := by
    rw [weight_def, Measure.map_map hsmul hfst, Function.comp_def]
  rw [weight_pushforward (contDiff_flow_of_forall_isIntegralCurve le_rfl
      dilationField.contDiff hφ t).contDiffOn (fun _ _ ↦ mem_univ _),
    withDensity_congr_ae hjac, withDensity_const, Measure.map_congr hmap,
    Measure.map_smul _ hsmulfst.aemeasurable, hweight, weight_circleVarifold,
    euclideanHausdorffMeasure_restrict_sphere_eq_smul_map 1 (0 : ℂ) (Real.exp_pos t), pow_one]
  simp only [zero_add]

/-- While `e^t < 2`, the mass of `(φ_t)_# [C]` is `2π e^t`, the length of the circle of radius
`e^t`. The field is supported in the closed disc of radius `3`, on which the mass is taken. -/
theorem real_weight_pushforward_circleVarifold_dilationField
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ ⇑dilationField) (ht : Real.exp t < 2) :
    (weight (pushforward (φ t) (⊤ : Opens ℂ) circleVarifold)).real (closedBall 0 3) =
      2 * π * Real.exp t := by
  have hsub : sphere (0 : ℂ) (Real.exp t) ⊆ closedBall 0 3 :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  rw [measureReal_def, weight_pushforward_circleVarifold_dilationField hφ ht,
    Measure.restrict_apply_superset hsub, Complex.euclideanHausdorffMeasure_sphere,
    ENNReal.toReal_ofReal (mul_nonneg two_pi_pos.le (Real.exp_pos t).le)]

/-- While `e^t < 2`, the mass `2π e^t` of `(φ_t)_# [C]` has derivative `2π e^t`, from the explicit
formula. -/
theorem hasDerivAt_weight_pushforward_circleVarifold_dilationField
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ ⇑dilationField) (ht : Real.exp t < 2) :
    HasDerivAt
      (fun s ↦ (weight (pushforward (φ s) (⊤ : Opens ℂ) circleVarifold)).real (closedBall 0 3))
      (2 * π * Real.exp t) t := by
  refine ((Real.hasDerivAt_exp t).const_mul (2 * π)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt Real.continuous_exp continuous_const).mem_nhds ht] with s hs
  exact real_weight_pushforward_circleVarifold_dilationField hφ hs

/-- **The check at `t = 0`**: the mass of the circle moved by the flow, computed as the length of
the dilated circle, has derivative `δ[C](X)` at `0`, computed as an integral over the circle. Both
are `2π`. -/
theorem hasDerivAt_weight_pushforward_circleVarifold_dilationField_zero
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ ⇑dilationField) :
    HasDerivAt
      (fun s ↦ (weight (pushforward (φ s) (⊤ : Opens ℂ) circleVarifold)).real (closedBall 0 3))
      (firstVariation circleVarifold dilationField) 0 :=
  (hasDerivAt_weight_pushforward_circleVarifold_dilationField hφ
    (by rw [Real.exp_zero]; exact one_lt_two)).congr_deriv
    (by rw [firstVariation_circleVarifold_dilationField, Real.exp_zero, mul_one])

/-- While `e^t < 2`, the first variation of the dilated circle in the direction of the field is
`2π e^t`, by `Euclidean.hasDerivAt_weight_pushforward_flow`. -/
theorem firstVariation_pushforward_circleVarifold_dilationField
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ ⇑dilationField) (ht : Real.exp t < 2) :
    firstVariation (pushforward (φ t) (⊤ : Opens ℂ) circleVarifold) dilationField =
      2 * π * Real.exp t :=
  (hasDerivAt_weight_pushforward_flow dilationField hφ (isCompact_closedBall 0 3)
    (fun _ _ ↦ mem_univ _) tsupport_dilationField_subset t).unique
    (hasDerivAt_weight_pushforward_circleVarifold_dilationField hφ ht)

end TauCeti.Examples.CircleVarifold
