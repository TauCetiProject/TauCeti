/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.PSeries.Alternating
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Power

/-!
# The integral of `-log x / (1 + x)` over the unit interval

We prove `∫₀¹ -log x / (1 + x) dx = π ^ 2 / 12`. For `0 < x < 1` the geometric series gives
`-log x / (1 + x) = ∑_{n ≥ 0} (-x) ^ n * -log x`, and at `x = 1` both sides vanish. The
monomial integral `∫₀¹ x ^ n * -log x dx = 1 / (n + 1) ^ 2`
(`TauCeti.integral_pow_mul_neg_log_pow`) shows that the integrals of the norms of the terms
form the summable series `∑ 1 / (n + 1) ^ 2`. So the integral and the sum commute
(`MeasureTheory.hasSum_integral_of_summable_integral_norm`), and the integral is the alternating
sum `∑_{n ≥ 0} (-1) ^ n / (n + 1) ^ 2 = π ^ 2 / 12`
(`TauCeti.hasSum_neg_one_pow_div_add_one_sq`). The interchange uses only the pointwise
geometric series on `(0, 1)`, not a uniform bound up to `x = 1`.

## Main statements

* `TauCeti.intervalIntegrable_neg_log_div_one_add`: `x ↦ -log x / (1 + x)` is interval
  integrable on every interval.
* `TauCeti.hasSum_integral_neg_log_div_one_add`:
  `∑_{n ≥ 0} (-1) ^ n / (n + 1) ^ 2 = ∫₀¹ -log x / (1 + x) dx`.
* `TauCeti.integral_neg_log_div_one_add`: `∫₀¹ -log x / (1 + x) dx = π ^ 2 / 12`.

## References

* Daniel Glasscock, Claire Merriman, Donald Robertson and Clifford Smyth, *Ergodic Theory with
  Applications to Continued Fractions*, UNCG summer school, 18-22 May 2020, final author notes,
  Lesson 9 and problem 2.4 (physical pp. 45-49, printed pp. 42-46).
-/

public section

open MeasureTheory Real Set

namespace TauCeti

/-- The function `x ↦ -log x / (1 + x)` is interval integrable on every interval. Near `x = -1`
the quotient stays bounded, because `log x` vanishes there to first order in `1 + x`. -/
theorem intervalIntegrable_neg_log_div_one_add {a b : ℝ} :
    IntervalIntegrable (fun x : ℝ ↦ -log x / (1 + x)) volume a b := by
  -- The integrable function `|log x| + 1` dominates `|log x / (1 + x)|`. For `x = -t < 0` this
  -- follows from `1 - t⁻¹ ≤ log t ≤ t - 1`.
  have hle (x : ℝ) : ‖-log x / (1 + x)‖ ≤ ‖log x‖ + 1 := by
    rcases eq_or_ne (1 + x) 0 with h | h
    · simp only [h, div_zero, norm_zero]
      positivity
    rw [norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.2 h), Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + x)]
      nlinarith [abs_nonneg (log x)]
    obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ x = -t := ⟨-x, by linarith, by ring⟩
    rw [log_neg_eq_log]
    have h1 := log_le_sub_one_of_pos ht
    have h2 : t - 1 ≤ t * log t := by
      have := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos ht) ht.le
      rwa [mul_sub, mul_one, mul_inv_cancel₀ ht.ne'] at this
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [abs_of_nonpos (log_nonpos ht.le ht1), abs_of_nonneg (by linarith)]
      nlinarith
    · rw [abs_of_nonneg (log_nonneg ht1.le), abs_of_neg (by linarith)]
      nlinarith
  exact intervalIntegral.intervalIntegrable_log'.norm.add intervalIntegrable_const |>.mono_fun'
    (by fun_prop : Measurable fun x : ℝ ↦ -log x / (1 + x)).aestronglyMeasurable
    (ae_of_all _ hle)

/-- **Interchange for the Gauss logarithmic integral.**
`∑_{n ≥ 0} (-1) ^ n / (n + 1) ^ 2 = ∫₀¹ -log x / (1 + x) dx`. -/
theorem hasSum_integral_neg_log_div_one_add :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2)
      (∫ x in (0 : ℝ)..1, -log x / (1 + x)) := by
  have hint (n : ℕ) : IntegrableOn (fun x : ℝ ↦ x ^ n * (-log x) ^ 1) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegrable_pow_mul_neg_log_pow n 1)
  have hval (n : ℕ) : ∫ x in Ioc (0 : ℝ) 1, x ^ n * (-log x) ^ 1 = 1 / ((n : ℝ) + 1) ^ 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow_mul_neg_log_pow]
    simp
  have hterm (n : ℕ) (x : ℝ) : (-x) ^ n * -log x = (-1) ^ n * (x ^ n * (-log x) ^ 1) := by
    rw [neg_pow, pow_one, mul_assoc]
  have hnorm (n : ℕ) : ∫ x in Ioc (0 : ℝ) 1, ‖(-x) ^ n * -log x‖ =
      ‖(-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2‖ := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun x ↦ x ^ n * (-log x) ^ 1)
      fun x hx ↦ ?_, hval]
    · simp [norm_div]
    · dsimp only
      rw [norm_mul, norm_pow, norm_neg x, Real.norm_of_nonneg hx.1.le,
        Real.norm_of_nonneg (neg_nonneg.2 (log_nonpos hx.1.le hx.2)), pow_one]
  have h := hasSum_integral_of_summable_integral_norm
    (fun n ↦ by simpa only [hterm] using (hint n).const_mul ((-1 : ℝ) ^ n))
    (summable_norm_neg_one_pow_div_add_one_sq.congr fun n ↦ (hnorm n).symm)
  -- On `(0, 1]`, `-log x / (1 + x)` is the sum of the terms: for `x < 1` by the geometric
  -- series, and at `x = 1` both sides vanish.
  have htsum : EqOn (fun x : ℝ ↦ -log x / (1 + x)) (fun x ↦ ∑' n : ℕ, (-x) ^ n * -log x)
      (Ioc 0 1) := fun x hx ↦ by
    dsimp only
    rw [tsum_mul_right]
    rcases hx.2.lt_or_eq with hx1 | rfl
    · rw [tsum_geometric_of_abs_lt_one (by rwa [abs_neg, abs_of_pos hx.1]), sub_neg_eq_add,
        div_eq_inv_mul]
    · simp
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc htsum]
  convert h using 1
  funext n
  simp only [hterm, integral_const_mul, hval]
  ring

/-- **The Gauss logarithmic integral.** `∫₀¹ -log x / (1 + x) dx = π ^ 2 / 12`. -/
theorem integral_neg_log_div_one_add : ∫ x in (0 : ℝ)..1, -log x / (1 + x) = π ^ 2 / 12 :=
  hasSum_integral_neg_log_div_one_add.unique hasSum_neg_one_pow_div_add_one_sq

end TauCeti
