/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries

/-!
# Series of `1 / (n logˢ n)`

The series `∑ 1 / (n logˢ n)` (a Bertrand series) converges exactly when `s > 1`. For `s = 0` it
is the harmonic series, and for `s = 1` it still diverges. These series sit on the borderline of
the `p`-series: for instance, masses proportional to `1 / (n log² n)` can be normalised to a
probability law, but that law has infinite entropy because `∑ 1 / (n log n)` diverges. For
`s ≥ 0` the proof is Cauchy condensation (`summable_condensed_iff_of_eventually_nonneg`): along the
powers of two the condensed terms are `(log 2)⁻ˢ k⁻ˢ`, a `p`-series. For `s < 0` the terms
eventually dominate those of the harmonic series.

The term at `n = 0` vanishes because `0⁻¹ = 0`; for `s ≠ 0` the term at `n = 1` also vanishes,
since `log 1 = 0`, `0 ^ s = 0` and `0⁻¹ = 0`.

## Main results

* `Real.summable_inv_natCast_mul_log_rpow_iff`: `∑ (n logˢ n)⁻¹` converges exactly when `1 < s`.
* `Real.summable_inv_natCast_mul_log_pow_iff`: the same for a natural exponent `j`.
-/

public section

open Filter

namespace Real

/-- `k ↦ k logˢ k` is monotone on `k ≥ 1` when `0 ≤ s`. -/
private theorem natCast_mul_log_rpow_le_succ {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 ≤ s) :
    (k : ℝ) * log k ^ s ≤ ((k + 1 : ℕ) : ℝ) * log ((k + 1 : ℕ) : ℝ) ^ s := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast k.le_succ
  exact mul_le_mul hle (rpow_le_rpow (log_nonneg hk')
    (log_le_log (zero_lt_one.trans_le hk') hle) hs) (by positivity) (by positivity)

/-- The condensed terms of `k ↦ (k logˢ k)⁻¹` along the powers of two. -/
private theorem two_pow_mul_inv_mul_log_rpow (s : ℝ) (k : ℕ) :
    (2 : ℝ) ^ k * (((2 ^ k : ℕ) : ℝ) * log ((2 ^ k : ℕ) : ℝ) ^ s)⁻¹ =
      (log 2 ^ s)⁻¹ * ((k : ℝ) ^ s)⁻¹ := by
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  push_cast
  rw [log_pow, mul_comm (k : ℝ) (log 2), mul_rpow (log_nonneg one_le_two) k.cast_nonneg,
    mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]

/-- The Bertrand series `∑ (n logˢ n)⁻¹` converges exactly when `1 < s`. -/
theorem summable_inv_natCast_mul_log_rpow_iff {s : ℝ} :
    Summable (fun k : ℕ ↦ ((k : ℝ) * log k ^ s)⁻¹) ↔ 1 < s := by
  rcases lt_or_ge s 0 with hs | hs
  · -- For `s < 0` the terms eventually dominate `k⁻¹`, once `log k ≥ 1`.
    refine iff_of_false (fun h ↦ not_summable_natCast_inv (h.of_norm_bounded_eventually_nat ?_))
      (by linarith)
    filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with k hk
    have hk' : (0 : ℝ) < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · norm_num at hk
      · exact_mod_cast h0
    have hpow : 0 < log k ^ s := rpow_pos_of_pos (zero_lt_one.trans_le hk) s
    rw [norm_inv, Real.norm_of_nonneg hk'.le]
    exact inv_anti₀ (by positivity)
      (mul_le_of_le_one_right hk'.le (rpow_le_one_of_one_le_of_nonpos hk hs.le))
  · rw [← summable_condensed_iff_of_eventually_nonneg (Eventually.of_forall fun k ↦ by positivity)]
    · simp_rw [two_pow_mul_inv_mul_log_rpow]
      rw [summable_mul_left_iff (inv_ne_zero (rpow_pos_of_pos (log_pos one_lt_two) s).ne'),
        summable_nat_rpow_inv]
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hlog : 0 < log k := log_pos (by exact_mod_cast hk)
      exact inv_anti₀ (by positivity) (natCast_mul_log_rpow_le_succ (one_le_two.trans hk) hs)

/-- The Bertrand series `∑ (n logʲ n)⁻¹` with a natural exponent `j` converges exactly when
`1 < j`. -/
theorem summable_inv_natCast_mul_log_pow_iff (j : ℕ) :
    Summable (fun k : ℕ ↦ ((k : ℝ) * log k ^ j)⁻¹) ↔ 1 < j := by
  simpa only [rpow_natCast, Nat.one_lt_cast] using summable_inv_natCast_mul_log_rpow_iff (s := j)

end Real
