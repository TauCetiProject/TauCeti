/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrating weights against the Chebyshev function

The Chebyshev function `θ` is bounded on finite intervals, so multiplying by it preserves
interval integrability. This applies to the weighted integrals arising in partial summation.

Since `θ` is monotone, it is also measurable, and so is the increment `v ↦ θ(c v) - θ(v)` of `θ`
over the moving window `(v, c v]`. Being bounded on bounded intervals, the squared error
`(θ(c v) - θ(v) - d v)²` of this increment against a linear prediction `d v` is interval integrable
on every bounded interval of starts `v`. Mean squares of this error measure how often short
windows `(v, (1 + d) v]` contain fewer primes than predicted.

## Main results

* `IntervalIntegrable.mul_chebyshevTheta`: multiplication by `θ` preserves interval
  integrability.
* `Chebyshev.measurable_theta_mul_sub_theta`: the increment `v ↦ θ(c v) - θ(v)` is measurable.
* `Chebyshev.intervalIntegrable_theta_mul_sub_theta_sub_mul_sq`: the squared error
  `v ↦ (θ(c v) - θ(v) - d v)²` is interval integrable on every bounded interval.
* `Chebyshev.intervalIntegrable_psi_sub_div`: the relative error `(ψ(t) - t) / t` of `ψ` is
  interval integrable on every bounded interval.
-/

public section

open MeasureTheory Set

/-- Multiplication by the Chebyshev function `θ` preserves interval integrability. -/
theorem IntervalIntegrable.mul_chebyshevTheta {w : ℝ → ℝ} {μ : Measure ℝ} {a b : ℝ}
    (hw : IntervalIntegrable w μ a b) :
    IntervalIntegrable (fun t ↦ w t * Chebyshev.theta t) μ a b := by
  simpa only [mul_comm (w _)] using (Chebyshev.theta_mono.monotoneOn _).intervalIntegrable_mul hw

namespace Chebyshev

/-- The increment `θ(c v) - θ(v)` of `θ` over the window `(v, c v]` is measurable in the start
`v`. -/
theorem measurable_theta_mul_sub_theta (c : ℝ) : Measurable fun v ↦ θ (c * v) - θ v :=
  (theta_mono.measurable.comp (measurable_const_mul c)).sub theta_mono.measurable

/-- On every bounded interval of starts `v`, the squared error `(θ(c v) - θ(v) - d v)²` of the
increment of `θ` over `(v, c v]` against `d v` is interval integrable. -/
theorem intervalIntegrable_theta_mul_sub_theta_sub_mul_sq (c d a b : ℝ) :
    IntervalIntegrable (fun v ↦ (θ (c * v) - θ v - d * v) ^ 2) volume a b := by
  set M := max |min a b| |max a b|
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := (θ (|c| * M) + θ M + |d| * M) ^ 2)
    (measure_mono uIoc_subset_uIcc |>.trans_lt measure_Icc_lt_top).ne
    (((measurable_theta_mul_sub_theta c).sub (measurable_const_mul d)).pow_const 2
      |>.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_uIoc fun v hv ↦ ?_)
  -- every start in the interval satisfies `|v| ≤ M`, so each term of the error is bounded
  have hvM : |v| ≤ M := abs_le_max_abs_abs hv.1.le hv.2
  have hcv : θ (c * v) ≤ θ (|c| * M) := theta_mono <|
    (le_abs_self _).trans ((abs_mul c v).trans_le (mul_le_mul_of_nonneg_left hvM (abs_nonneg c)))
  have hv' : θ v ≤ θ M := theta_mono ((le_abs_self v).trans hvM)
  have hdv : |d * v| ≤ |d| * M := (abs_mul d v).trans_le
    (mul_le_mul_of_nonneg_left hvM (abs_nonneg d))
  have herr : |θ (c * v) - θ v - d * v| ≤ θ (|c| * M) + θ M + |d| * M := by
    have := abs_le.mp hdv
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [theta_nonneg (c * v), theta_nonneg v]
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) herr 2

/-- The relative error `(ψ(t) - t) / t` of the Chebyshev function `ψ` is interval integrable
on every bounded interval: it is `-1` for `t < 2`, `t ≠ 0`, and bounded by Chebyshev's bound
`ψ(t) ≤ (log 4 + 4) t` beyond. -/
theorem intervalIntegrable_psi_sub_div (a b : ℝ) :
    IntervalIntegrable (fun t ↦ (ψ t - t) / t) volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := Real.log 4 + 5)
    (measure_mono uIoc_subset_uIcc |>.trans_lt measure_Icc_lt_top).ne
    ((psi_mono.measurable.sub measurable_id).div measurable_id |>.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [Real.norm_eq_abs, abs_div]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [psi_eq_zero_of_lt_two (by linarith), zero_sub, abs_neg, div_self (abs_ne_zero.2 ht.ne)]
    linarith
  · simp only [abs_zero, div_zero]
    linarith
  · have h := psi_le_const_mul_self ht.le
    rw [abs_of_pos ht, div_le_iff₀ ht, abs_le]
    constructor <;> nlinarith [psi_nonneg t]

end Chebyshev
