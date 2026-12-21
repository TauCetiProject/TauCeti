/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Envelope

/-!
# A Stirling bound for the binomial probability at its mean

For `0 < k < n`, apply Robbins's upper bound to `n!` and Stirling's lower bound to
`k!` and `(n - k)!`. This gives a bound for the probability of exactly `k` successes in
`n` independent trials of success probability `k / n`.

## Main results

* `TauCeti.choose_mul_div_pow_mul_one_sub_div_pow_le_exp_mul_sqrt_div` bounds this probability
  by `exp (1 / (12 n)) √(n / (2 π)) / √(k (n - k))`.

## References

* H. Robbins, *A remark on Stirling's formula*, Amer. Math. Monthly 62 (1955), 26–29.
* A. Maurer, *A note on the PAC Bayesian theorem*, arXiv:cs/0411099 (2004), proof of Theorem 1.
-/

public section

open Real

namespace TauCeti

open Nat in
/-- The binomial probability of `k` successes at rate `k / n` for `0 < k < n` satisfies
`C(n, k) (k / n)^k (1 - k / n)^(n - k) ≤ exp (1 / (12 n)) √(n / (2 π)) / √(k (n - k))`. -/
theorem choose_mul_div_pow_mul_one_sub_div_pow_le_exp_mul_sqrt_div {n k : ℕ}
    (hk : k ≠ 0) (hkn : k < n) :
    (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) ≤
      exp (1 / (12 * n)) * √(n / (2 * π)) / √((k : ℝ) * (n - k)) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkn.le
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (by omega)
  have hsub : 1 - (k : ℝ) / (k + l) = l / (k + l) := by
    rw [one_sub_div (by positivity), add_sub_cancel_left]
  rw [Nat.cast_choose ℝ (Nat.le_add_right k l), Nat.add_sub_cancel_left]
  push_cast
  rw [hsub, add_sub_cancel_left]
  -- Robbins's bound in the numerator, Mathlib's lower Stirling bound in the denominator.
  have hfrac : ((k + l) ! : ℝ) / (k ! * l !) ≤
      √(2 * π * (k + l)) * ((k + l) / exp 1) ^ (k + l) * exp (1 / (12 * (k + l))) /
        ((√(2 * π * k) * (k / exp 1) ^ k) * (√(2 * π * l) * (l / exp 1) ^ l)) := by
    refine div_le_div₀ (by positivity) ?_ (by positivity) (mul_le_mul
      (Stirling.le_factorial_stirling k) (Stirling.le_factorial_stirling l) (by positivity)
      (by positivity))
    exact_mod_cast Stirling.factorial_le_stirling (n := k + l) (by omega)
  calc _ = ((k + l) ! : ℝ) / (k ! * l !) * ((k / (k + l)) ^ k * (l / (k + l)) ^ l) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ = _ := by
      -- Split every power of a quotient so that `field_simp` can cancel `(k + l) ^ k` and `e ^ k`.
      simp only [div_pow, pow_add]
      rw [sqrt_mul (by positivity) (k + l : ℝ), sqrt_mul (by positivity) (k : ℝ),
        sqrt_mul (by positivity) (l : ℝ), sqrt_div (by positivity), sqrt_mul hk0.le]
      field_simp

end TauCeti
