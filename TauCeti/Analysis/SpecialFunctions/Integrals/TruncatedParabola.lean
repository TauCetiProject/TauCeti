/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Integrals against a truncated parabola

The truncated parabola `x ↦ (a² - (x - m)²)⁺` with centre `m` and half-width `a ≥ 0` vanishes
outside `[m - a, m + a]`. Up to the factor `3 / (4 a³)` it is the parabolic, or Epanechnikov,
density. This file computes its integrals against quadratic polynomials in `x - m`, and the
integral of its square.

## Main results

* `TauCeti.integral_comp_max_parabola`: an integral over `ℝ` of a function of `x - m` and of the
  truncated parabola that vanishes where the parabola does is an integral over `[-a, a]`.
* `TauCeti.integral_mul_max_parabola`: `∫ (q + r (x - m) + s (x - m)²) (a² - (x - m)²)⁺ dx`
  `= 4/3 q a³ + 4/15 s a⁵`.
* `TauCeti.integral_sq_max_parabola`: `∫ ((a² - (x - m)²)⁺)² dx = 16/15 a⁵`.
* `TauCeti.lintegral_ofReal_mul_parabola`: `∫ (q (a² - (x - m)²))⁺ dx = 4/3 q a³` for `q ≥ 0`, as a
  lower integral.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- The integral over `ℝ` of a function of `x - m` and of the truncated parabola
`(a² - (x - m)²)⁺` that vanishes where the parabola does is an integral over `[-a, a]`. -/
theorem integral_comp_max_parabola (m : ℝ) {a : ℝ} (ha : 0 ≤ a) (F : ℝ → ℝ → ℝ)
    (h0 : ∀ u, F u 0 = 0) :
    ∫ x, F (x - m) (max (a ^ 2 - (x - m) ^ 2) 0) = ∫ u in (-a)..a, F u (a ^ 2 - u ^ 2) := by
  rw [integral_sub_right_eq_self (fun u ↦ F u (max (a ^ 2 - u ^ 2) 0)) m,
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ Icc (-a) a
  · rw [indicator_of_mem hu, max_eq_left (by nlinarith [hu.1, hu.2])]
  · rw [indicator_of_notMem hu, max_eq_right, h0]
    simp only [mem_Icc, ← abs_le, not_le] at hu
    nlinarith [sq_abs u]

/-- The integral of a quadratic polynomial in `x - m` against the truncated parabola
`(a² - (x - m)²)⁺`: the odd part contributes nothing. -/
theorem integral_mul_max_parabola (m : ℝ) {a : ℝ} (ha : 0 ≤ a) (q r s : ℝ) :
    ∫ x, (q + r * (x - m) + s * (x - m) ^ 2) * max (a ^ 2 - (x - m) ^ 2) 0 =
      4 / 3 * q * a ^ 3 + 4 / 15 * s * a ^ 5 := by
  rw [integral_comp_max_parabola m ha (fun u y ↦ (q + r * u + s * u ^ 2) * y) (by simp)]
  have h (u : ℝ) : (q + r * u + s * u ^ 2) * (a ^ 2 - u ^ 2) =
      q * a ^ 2 + r * a ^ 2 * u ^ 1 + (s * a ^ 2 - q) * u ^ 2 - r * u ^ 3 - s * u ^ 4 := by ring
  have hc {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable g volume (-a) a :=
    hg.intervalIntegrable _ _
  simp only [h]
  rw [intervalIntegral.integral_sub (hc (by fun_prop)) (hc (by fun_prop)),
    intervalIntegral.integral_sub (hc (by fun_prop)) (hc (by fun_prop)),
    intervalIntegral.integral_add (hc (by fun_prop)) (hc (by fun_prop)),
    intervalIntegral.integral_add (hc (by fun_prop)) (hc (by fun_prop))]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow,
    smul_eq_mul]
  ring

/-- The integral of the square of the truncated parabola `(a² - (x - m)²)⁺`. -/
theorem integral_sq_max_parabola (m : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x, (max (a ^ 2 - (x - m) ^ 2) 0) ^ 2 = 16 / 15 * a ^ 5 := by
  -- the square of `t⁺` is `t t⁺`, a quadratic polynomial in `x - m` times the parabola
  have h (x : ℝ) : (max (a ^ 2 - (x - m) ^ 2) 0) ^ 2 =
      (a ^ 2 + 0 * (x - m) + -1 * (x - m) ^ 2) * max (a ^ 2 - (x - m) ^ 2) 0 := by
    rcases le_total (a ^ 2 - (x - m) ^ 2) 0 with h | h
    · simp [max_eq_right h]
    · rw [max_eq_left h]
      ring
  simp only [h, integral_mul_max_parabola m ha]
  ring

/-- The lower integral over `ℝ` of the positive part of the parabola `q (a² - (x - m)²)`, for
`q ≥ 0`, is `4/3 q a³`. For `q < 0` the positive part has infinite integral. -/
theorem lintegral_ofReal_mul_parabola (m : ℝ) {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) :
    ∫⁻ x, ENNReal.ofReal (q * (a ^ 2 - (x - m) ^ 2)) = ENNReal.ofReal (4 / 3 * q * a ^ 3) := by
  have hfun (x : ℝ) : ENNReal.ofReal (q * (a ^ 2 - (x - m) ^ 2)) =
      ENNReal.ofReal (q * max (a ^ 2 - (x - m) ^ 2) 0) := by
    simp [ENNReal.ofReal_mul hq, ENNReal.ofReal_max]
  have hint : Integrable fun x : ℝ ↦ q * max (a ^ 2 - (x - m) ^ 2) 0 := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (.intro (isCompact_closedBall m a) fun x hx ↦ ?_)
    rw [Metric.mem_closedBall, Real.dist_eq, not_le] at hx
    rw [max_eq_right (sub_nonpos.2 (sq_le_sq.2 ((abs_of_nonneg ha).trans_le hx.le))), mul_zero]
  have harea : ∫ x : ℝ, q * max (a ^ 2 - (x - m) ^ 2) 0 = 4 / 3 * q * a ^ 3 := by
    simpa using integral_mul_max_parabola m ha q 0 0
  simp_rw [hfun]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦ by positivity), harea]

end TauCeti
