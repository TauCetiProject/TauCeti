/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Polynomial-times-Gaussian weights and measures of temperate growth

The weight `(1 + ‖x‖) ^ n * exp (-b ‖x‖ ^ 2)` with `b > 0` is integrable against every measure of
temperate growth on a normed group
(`MeasureTheory.Measure.integrable_one_add_norm_pow_mul_exp_neg_mul_sq_norm`), in particular
against every additive Haar measure of a finite-dimensional normed space. The same holds for
`‖x‖ ^ n * exp (-b ‖x‖ ^ 2)`
(`MeasureTheory.Measure.integrable_norm_pow_mul_exp_neg_mul_sq_norm`).
-/

public section

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- For `b > 0`, the polynomial-times-Gaussian weight `(1 + ‖x‖) ^ n * exp (-b ‖x‖ ^ 2)` is
integrable against every measure of temperate growth. -/
theorem integrable_one_add_norm_pow_mul_exp_neg_mul_sq_norm (μ : Measure E)
    [μ.HasTemperateGrowth] {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun x ↦ (1 + ‖x‖) ^ n * Real.exp (-b * ‖x‖ ^ 2)) μ := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ r : ℝ,
      (1 + r) ^ (n + μ.integrablePower) * Real.exp (-b * r ^ 2) ≤ M :=
    ⟨_, fun _ ↦ TauCeti.one_add_pow_mul_exp_neg_mul_sq_le hb _⟩
  refine ((integrable_pow_neg_integrablePower μ).const_mul M).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hx : 0 < 1 + ‖x‖ := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hx.le, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos hx _)]
  calc (1 + ‖x‖) ^ n * Real.exp (-b * ‖x‖ ^ 2) * (1 + ‖x‖) ^ μ.integrablePower
      = (1 + ‖x‖) ^ (n + μ.integrablePower) * Real.exp (-b * ‖x‖ ^ 2) := by ring
    _ ≤ M := hM ‖x‖

/-- For `b > 0`, the function `‖x‖ ^ n * exp (-b ‖x‖ ^ 2)` is integrable against every measure of
temperate growth. -/
theorem integrable_norm_pow_mul_exp_neg_mul_sq_norm (μ : Measure E) [μ.HasTemperateGrowth] {b : ℝ}
    (hb : 0 < b) (n : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ n * Real.exp (-b * ‖x‖ ^ 2)) μ := by
  refine (integrable_one_add_norm_pow_mul_exp_neg_mul_sq_norm μ hb n).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  exact le_add_of_nonneg_left zero_le_one

/-- For `b > 0`, the weight `(1 + ‖x‖) ^ n * exp (-b ‖x‖ ^ 2 / 2)` is integrable against every
measure of temperate growth. -/
theorem integrable_one_add_norm_pow_mul_exp_neg_mul_sq_norm_div_two (μ : Measure E)
    [μ.HasTemperateGrowth] {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun x ↦ (1 + ‖x‖) ^ n * Real.exp (-b * ‖x‖ ^ 2 / 2)) μ := by
  simpa only [neg_mul, neg_div, div_mul_eq_mul_div] using
    integrable_one_add_norm_pow_mul_exp_neg_mul_sq_norm μ (half_pos hb) n

end MeasureTheory.Measure
