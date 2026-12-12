/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The exponential growth rate of `1 - z ^ n`

For an element `z` of a seminormed ring with a multiplicative norm, the sequence `‖1 - z ^ n‖`
grows like `max 1 ‖z‖ ^ n`: if `‖z‖ ≠ 1`, then `log ‖1 - z ^ n‖ / n` tends to `log⁺ ‖z‖` as
`n → ∞`. When `‖1‖ = 1`, the norms tend to `1` for `‖z‖ < 1`, and for `‖z‖ > 1` they are
`‖z‖ ^ n` up to a factor that tends to `1`. On the unit circle the limit can fail: for a suitable
complex `z` of norm `1`, `‖1 - z ^ n‖` is at most `7 n 2 ^ (-n)` for infinitely many `n`.

For real numbers the limit holds with no hypothesis, since at `r = ±1` the values
`log |1 - r ^ n|` are `log 0 = 0` or `log 2`.

## Main statements

* `Real.tendsto_log_abs_one_sub_pow_div_atTop`: `log |1 - r ^ n| / n → log⁺ r` for every real `r`.
* `TauCeti.tendsto_log_norm_one_sub_pow_div_atTop`: `log ‖1 - z ^ n‖ / n → log⁺ ‖z‖` for `‖z‖ ≠ 1`.
-/

public section

open Filter Topology
open scoped Real

namespace Real

/-- For every real `r`, `log |1 - r ^ n| / n` tends to `log⁺ r` as `n → ∞`. At `r = ±1` the
values `log |1 - r ^ n|` are `0` or `log 2`, so no hypothesis on `r` is needed. -/
theorem tendsto_log_abs_one_sub_pow_div_atTop (r : ℝ) :
    Tendsto (fun n : ℕ ↦ log |1 - r ^ n| / n) atTop (𝓝 (log⁺ r)) := by
  -- Inside the unit interval, `|1 - s ^ n| → 1`, so the logarithm is bounded.
  have hsmall {s : ℝ} (hs : |s| < 1) :
      Tendsto (fun n : ℕ ↦ log |1 - s ^ n| / n) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ log |1 - s ^ n|) atTop (𝓝 (log |1 - 0|)) :=
      ((tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hs)).abs).log
        (by norm_num)
    simpa using h.div_atTop tendsto_natCast_atTop_atTop
  rcases lt_trichotomy |r| 1 with hr | hr | hr
  · rw [(posLog_eq_zero_iff r).2 hr.le]
    exact hsmall hr
  · rw [(posLog_eq_zero_iff r).2 hr.le]
    -- Here `r ^ n = ±1`, so `log |1 - r ^ n|` is `0` or `log 2`.
    have hb (n : ℕ) : 0 ≤ log |1 - r ^ n| ∧ log |1 - r ^ n| ≤ log 2 := by
      have hn : |r ^ n| = 1 := by rw [abs_pow, hr, one_pow]
      rcases (abs_eq zero_le_one).1 hn with h | h
      · rw [h, sub_self, abs_zero, log_zero]
        exact ⟨le_rfl, log_nonneg one_le_two⟩
      · rw [h, sub_neg_eq_add, one_add_one_eq_two, abs_two]
        exact ⟨log_nonneg one_le_two, le_rfl⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (log 2))
      (fun n ↦ div_nonneg (hb n).1 n.cast_nonneg)
      (fun n ↦ div_le_div_of_nonneg_right (hb n).2 n.cast_nonneg)
  · -- Outside, `|1 - r ^ n| = |r| ^ n * |1 - r⁻¹ ^ n|` reduces to the first case at `r⁻¹`.
    have h0 : r ≠ 0 := by
      rintro rfl
      norm_num at hr
    have hinv : |r⁻¹| < 1 := by
      rw [abs_inv]
      exact inv_lt_one_of_one_lt₀ hr
    have hlim := (hsmall hinv).const_add (log |r|)
    rw [add_zero] at hlim
    rw [posLog_eq_log hr.le, ← log_abs]
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hne : |1 - r⁻¹ ^ n| ≠ 0 := by
      refine abs_ne_zero.2 (sub_ne_zero.2 fun h ↦ hinv.ne ?_)
      rw [← pow_eq_one_iff_of_nonneg (abs_nonneg _) hn, ← abs_pow, ← h, abs_one]
    have habs : |1 - r ^ n| = |r| ^ n * |1 - r⁻¹ ^ n| := by
      rw [← abs_pow, ← abs_mul, mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ h0, one_pow,
        abs_sub_comm]
    rw [habs, log_mul (pow_ne_zero _ (abs_ne_zero.2 h0)) hne, log_pow, add_div,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]

end Real

namespace TauCeti

/-- **The growth rate of `1 - z ^ n`.** In a seminormed ring with a multiplicative norm, if
`‖z‖ ≠ 1`, then `log ‖1 - z ^ n‖ / n` tends to `log⁺ ‖z‖` as `n → ∞`. -/
theorem tendsto_log_norm_one_sub_pow_div_atTop {R : Type*} [SeminormedRing R] [NormMulClass R]
    {z : R} (hz : ‖z‖ ≠ 1) :
    Tendsto (fun n : ℕ ↦ Real.log ‖1 - z ^ n‖ / n) atTop (𝓝 (log⁺ ‖z‖)) := by
  -- A multiplicative seminorm has `‖1‖ = ‖1‖ ^ 2`: it is either zero or has `‖1‖ = 1`.
  rcases eq_or_ne ‖(1 : R)‖ 0 with h1 | h1
  · have h0 (x : R) : ‖x‖ = 0 := by rw [← mul_one x, norm_mul, h1, mul_zero]
    simp [h0]
  have : NormOneClass R := ⟨(mul_eq_left₀ h1).1 (by rw [← norm_mul, one_mul])⟩
  have hupper : Tendsto (fun n : ℕ ↦ Real.log 2 / n + log⁺ ‖z‖) atTop (𝓝 (log⁺ ‖z‖)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add_const (log⁺ ‖z‖)
  -- Squeeze between `|1 - ‖z‖ ^ n|` and `2 * max 1 ‖z‖ ^ n`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (Real.tendsto_log_abs_one_sub_pow_div_atTop ‖z‖) hupper ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hpos : 0 < |1 - ‖z‖ ^ n| :=
      abs_pos.2 <| sub_ne_zero.2 fun h ↦
        hz ((pow_eq_one_iff_of_nonneg (norm_nonneg z) hn).1 h.symm)
    have hle : |1 - ‖z‖ ^ n| ≤ ‖1 - z ^ n‖ := by
      simpa [norm_pow] using abs_norm_sub_norm_le (1 : R) (z ^ n)
    exact div_le_div_of_nonneg_right (Real.log_le_log hpos hle) n.cast_nonneg
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hle : ‖1 - z ^ n‖ ≤ 2 * max 1 ‖z‖ ^ n := by
      calc ‖1 - z ^ n‖ ≤ ‖(1 : R)‖ + ‖z ^ n‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ ^ n := by rw [norm_one, norm_pow]
        _ ≤ max 1 ‖z‖ ^ n + max 1 ‖z‖ ^ n :=
          add_le_add (one_le_pow₀ (le_max_left _ _))
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) n)
        _ = 2 * max 1 ‖z‖ ^ n := (two_mul _).symm
    rcases (norm_nonneg (1 - z ^ n)).eq_or_lt with h | h
    · rw [← h, Real.log_zero, zero_div]
      exact add_nonneg (div_nonneg (Real.log_nonneg one_le_two) n.cast_nonneg)
        Real.posLog_nonneg
    calc Real.log ‖1 - z ^ n‖ / n ≤ Real.log (2 * max 1 ‖z‖ ^ n) / n :=
          div_le_div_of_nonneg_right (Real.log_le_log h hle) n.cast_nonneg
      _ = Real.log 2 / n + log⁺ ‖z‖ := by
        rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow, add_div,
          mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn),
          Real.posLog_eq_log_max_one (norm_nonneg z)]

end TauCeti
