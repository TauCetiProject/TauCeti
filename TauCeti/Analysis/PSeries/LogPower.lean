/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries

/-!
# Series of `1 / (n logʲ n)`

The series `∑ 1 / (n logʲ n)` (a Bertrand series) converges exactly when `j ≥ 2`. For `j = 0` it
is the harmonic series, and for `j = 1` it still diverges. These series sit on the borderline of
the `p`-series: for instance, masses proportional to `1 / (n log² n)` can be normalised to a
probability law, but that law has infinite entropy because `∑ 1 / (n log n)` diverges. The proof
is Cauchy condensation (`summable_condensed_iff_of_eventually_nonneg`): along the powers of two
the condensed terms are `(log 2)⁻ʲ k⁻ʲ`, a `p`-series.

The terms at `n = 0` and `n = 1` vanish, by the junk values of `0⁻¹` and `log 1 = 0`.

## Main results

* `Real.summable_inv_natCast_mul_log_pow_iff`: `∑ (n logʲ n)⁻¹` converges exactly when `1 < j`.
-/

public section

open Filter

namespace Real

/-- `k ↦ k logʲ k` is monotone on `k ≥ 1`. -/
private theorem natCast_mul_log_pow_le_succ {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (k : ℝ) * log k ^ j ≤ ((k + 1 : ℕ) : ℝ) * log ((k + 1 : ℕ) : ℝ) ^ j := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast k.le_succ
  exact mul_le_mul hle (pow_le_pow_left₀ (log_nonneg hk')
    (log_le_log (zero_lt_one.trans_le hk') hle) j) (by positivity) (by positivity)

/-- The condensed terms of `k ↦ (k logʲ k)⁻¹` along the powers of two. -/
private theorem two_pow_mul_inv_mul_log_pow (j k : ℕ) :
    (2 : ℝ) ^ k * (((2 ^ k : ℕ) : ℝ) * log ((2 ^ k : ℕ) : ℝ) ^ j)⁻¹ =
      (log 2 ^ j)⁻¹ * ((k : ℝ) ^ j)⁻¹ := by
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  push_cast
  rw [log_pow, mul_pow, mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ h2, one_mul, mul_comm]

/-- The Bertrand series `∑ (n logʲ n)⁻¹` converges exactly when `1 < j`. -/
theorem summable_inv_natCast_mul_log_pow_iff (j : ℕ) :
    Summable (fun k : ℕ ↦ ((k : ℝ) * log k ^ j)⁻¹) ↔ 1 < j := by
  rw [← summable_condensed_iff_of_eventually_nonneg (Eventually.of_forall fun k ↦ by positivity)]
  · simp_rw [two_pow_mul_inv_mul_log_pow]
    rw [summable_mul_left_iff (inv_ne_zero (pow_ne_zero _ (log_pos one_lt_two).ne')),
      summable_nat_pow_inv]
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hlog : 0 < log k := log_pos (by exact_mod_cast hk)
    exact inv_anti₀ (by positivity) (natCast_mul_log_pow_le_succ (one_le_two.trans hk) j)

end Real
