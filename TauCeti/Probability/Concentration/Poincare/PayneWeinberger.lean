/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.Constant
public import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.PayneWeinberger
import TauCeti.Probability.ConditionalProbability

/-!
# The Payne–Weinberger bound on the Poincaré constant of a convex body

The uniform measure on a bounded convex subset `s` of a Euclidean space, that is the normalized
restriction `ProbabilityTheory.cond μ s` of a Haar measure `μ` to `s`, satisfies the Poincaré
inequality with constant `(diam s / π)²`, whatever the dimension. It is a probability measure when
`μ s` is positive, and the zero measure, with Poincaré constant `0`, when `s` is null. This is the
Payne–Weinberger inequality `Convex.setIntegral_sub_setAverage_sq_le`, stated for the optimal
Poincaré constant `MeasureTheory.Measure.poincareConstant`.

The bound is attained in dimension one: the Poincaré constant of the uniform measure on an interval
`[a, b]` is `((b - a) / π)²`. For `a < b` the function `cos (π (x - a) / (b - a))` is extremal; for
`a = b` the uniform measure is the zero measure and both sides are `0`.

## Main results

* `Convex.poincareInequality_cond` and `Convex.poincareConstant_cond_le`: the
  Payne–Weinberger bound.
* `TauCeti.Probability.poincareConstant_uniformMeasure`: the constant of an interval.

## References

* L. E. Payne, H. F. Weinberger, *An optimal Poincaré inequality for convex domains*,
  Arch. Rational Mech. Anal. 5 (1960), 286--292.
-/

public section

open MeasureTheory Measure ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal

section Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {s : Set E}

/-- **The Payne–Weinberger inequality for the uniform measure.** The normalized restriction
`cond μ s` of a Haar measure to a bounded convex set `s` satisfies the Poincaré inequality with
constant `(diam s / π)²`. It is a probability measure if `μ s` is positive and `0` otherwise. -/
theorem Convex.poincareInequality_cond (hs : Convex ℝ s) (hb : Bornology.IsBounded s) :
    PoincareInequality (cond μ s) ((Metric.diam s / Real.pi) ^ 2) := by
  rw [PoincareInequality_def]
  intro f hf _ _
  have h := hs.setIntegral_sub_setAverage_sq_le (μ := μ) hb (hf.of_le (by simp))
  rw [variance_eq_integral hf.continuous.aemeasurable]
  simp only [integral_cond_eq_setAverage]
  generalize ⨍ x in s, f x ∂μ = m at h ⊢
  simp only [setAverage_eq, smul_eq_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **The Payne–Weinberger bound.** The optimal Poincaré constant of the normalized restriction
`cond μ s` of a Haar measure to a bounded convex set `s` is at most `(diam s / π)²`. The measure
`cond μ s` is a probability measure if `μ s` is positive and `0` otherwise. -/
theorem Convex.poincareConstant_cond_le (hs : Convex ℝ s) (hb : Bornology.IsBounded s) :
    poincareConstant (cond μ s) ≤ ENNReal.ofReal ((Metric.diam s / Real.pi) ^ 2) := by
  rw [← ENNReal.ofNNReal_toNNReal, poincareConstant_le_iff, Real.coe_toNNReal _ (by positivity)]
  exact hs.poincareInequality_cond hb

end Convex

namespace TauCeti.Probability

/-- The extremal function `cos (π (x - a) / (b - a))` of the interval `[a, b]` has mean `0`, mean
square `1 / 2`, and the square of `sin (π (x - a) / (b - a))` has mean `1 / 2`. -/
private theorem integral_cos_uniformMeasure {a b : ℝ} (hab : a < b) :
    let k := Real.pi / (b - a)
    ∫ x, Real.cos (k * x - k * a) ∂uniformMeasure a b = 0 ∧
      ∫ x, Real.cos (k * x - k * a) ^ 2 ∂uniformMeasure a b = 1 / 2 ∧
      ∫ x, Real.sin (k * x - k * a) ^ 2 ∂uniformMeasure a b = 1 / 2 := by
  intro k
  have hba : 0 < b - a := sub_pos.2 hab
  have hk : k ≠ 0 := (div_pos Real.pi_pos hba).ne'
  have hkb : k * b - k * a = Real.pi := by simp only [k]; field_simp
  have key (g : ℝ → ℝ) : ∫ x, g (k * x - k * a) ∂uniformMeasure a b =
      Real.pi⁻¹ * ∫ x in 0..Real.pi, g x := by
    rw [integral_uniformMeasure hab.le, intervalIntegral.integral_comp_mul_sub g hk]
    simp only [sub_self, hkb, smul_eq_mul, k]
    field_simp
  refine ⟨by simp [key Real.cos], ?_, ?_⟩
  · rw [key (Real.cos · ^ 2), integral_cos_sq]
    simp
    field_simp
  · rw [key (Real.sin · ^ 2), integral_sin_sq]
    simp
    field_simp

/-- **The Poincaré constant of an interval.** The optimal Poincaré constant of the uniform measure
on `[a, b]` is `((b - a) / π)²`, so the Payne–Weinberger bound is attained in dimension one. For
`a = b` the uniform measure is the zero measure and both sides are `0`. -/
theorem poincareConstant_uniformMeasure {a b : ℝ} (hab : a ≤ b) :
    poincareConstant (uniformMeasure a b) = ENNReal.ofReal (((b - a) / Real.pi) ^ 2) := by
  refine le_antisymm ?_ (le_poincareConstant fun C hC ↦ ?_)
  · rw [uniformMeasure_def]
    refine ((convex_Ioc a b).poincareConstant_cond_le (Metric.isBounded_Ioc a b)).trans_eq ?_
    rw [Real.diam_Ioc hab]
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have := isProbabilityMeasure_uniformMeasure hab
  have hba : 0 < b - a := sub_pos.2 hab
  obtain ⟨h0, h1, h2⟩ := integral_cos_uniformMeasure hab
  set k := Real.pi / (b - a) with hk
  have hkpos : 0 < k := div_pos Real.pi_pos hba
  set f : ℝ → ℝ := fun x ↦ Real.cos (k * x - k * a)
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have hd (x : ℝ) : ‖fderiv ℝ f x‖ = |k * Real.sin (k * x - k * a)| := by
    have h : HasDerivAt f (-Real.sin (k * x - k * a) * k) x := by
      simpa using (((hasDerivAt_id x).const_mul k).sub_const (k * a)).cos
    rw [← norm_deriv_eq_norm_fderiv, h.deriv, Real.norm_eq_abs, neg_mul, abs_neg, mul_comm]
  have hfL : MemLp f 2 (uniformMeasure a b) :=
    .of_bound hf.continuous.aestronglyMeasurable 1 (.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (k * x - k * a))
  have hdL : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 (uniformMeasure a b) := by
    refine .of_bound (hf.continuous_fderiv (by simp)).norm.aestronglyMeasurable k
      (.of_forall fun x ↦ ?_)
    rw [norm_norm, hd, abs_mul, abs_of_pos hkpos]
    exact mul_le_of_le_one_right hkpos.le (Real.abs_sin_le_one _)
  have h := hC.apply f hf hfL hdL
  simp_rw [variance_of_integral_eq_zero hfL.aemeasurable h0, hd, sq_abs, mul_pow] at h
  rw [integral_const_mul, h2] at h
  have hCk : 1 ≤ C * k ^ 2 := by linarith [h1 ▸ h]
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← inv_div, ← hk, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
  exact hCk

end TauCeti.Probability
