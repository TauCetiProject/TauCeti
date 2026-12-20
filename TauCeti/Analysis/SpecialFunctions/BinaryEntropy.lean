/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Envelope
import TauCeti.Data.Nat.Choose.Binomial.Mode

/-!
# Binomial coefficients and the binary entropy

For `0 ≤ k ≤ n`, the binomial coefficient `C(n, k)` is exponential in `n` with rate the binary
entropy `H(k / n)` (`Real.binEntropy`), up to a polynomial factor:

```text
  exp (n H(k / n)) / (n + 1) ≤ C(n, k) ≤ exp (n H(k / n)).
```

With `p = k / n`, the binomial probabilities `b_j = C(n, j) p ^ j (1 - p) ^ (n - j)` sum to `1`
(Mathlib's `add_pow`), and `b_k = C(n, k) exp (-n H(p))`. The upper bound says `b_k ≤ 1`. For the
lower bound, `k` is a mode of the binomial law of rate `k / n`, so `1 ≤ (n + 1) b_k`
(`TauCeti.one_le_add_one_mul_binomial_of_mem_Icc`).

These elementary bounds replace Stirling's formula when counting configurations by their type, as
in the thermodynamic limit of mean-field spin models.

## Main results

* `TauCeti.choose_le_exp_mul_binEntropy`: `C(n, k) ≤ exp (n H(k / n))`.
* `TauCeti.exp_mul_binEntropy_div_le_choose`: `exp (n H(k / n)) / (n + 1) ≤ C(n, k)`.
* `TauCeti.pow_mul_one_sub_pow_eq_exp_neg_mul_binEntropy`: for `p = k / n` with `k ≤ n`,
  `p ^ k (1 - p) ^ (n - k) = exp (-n H(p))`.
* `TauCeti.div_pow_mul_div_sub_pow_le_two_pow`: the two-block coefficient
  `(n / k) ^ k * (n / (n - k)) ^ (n - k)` is at most `2 ^ n` for `k ≤ n`.
* `TauCeti.choose_mul_div_pow_mul_one_sub_div_pow_le_exp_mul_sqrt_div`:
  for `0 < k < n`, Stirling's bounds give `b_k ≤ exp (1 / (12 n)) √(n / (2 π)) / √(k (n - k))`.

## References

* T. M. Cover and J. A. Thomas, *Elements of information theory*, second edition, Wiley, 2006,
  Example 11.1.3, for the entropy bounds by the method of types.
* H. Robbins, *A remark on Stirling's formula*, Amer. Math. Monthly 62 (1955), 26–29.
* A. Maurer, *A note on the PAC Bayesian theorem*, arXiv:cs/0411099 (2004), proof of Theorem 1.
-/

public section

open Finset Real

namespace TauCeti

/-- With `p = k / n` for `k ≤ n`, the binomial probability of `k` successes in `n` trials of
success probability `p`, without its binomial coefficient, is `exp (-n H(p))`. -/
theorem pow_mul_one_sub_pow_eq_exp_neg_mul_binEntropy {n k : ℕ} (hkn : k ≤ n) :
    ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) = exp (-(n * binEntropy ((k : ℝ) / n))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  rcases hkn.lt_or_eq with hkn | rfl
  swap
  · have hk' : (k : ℝ) ≠ 0 := by positivity
    simp [div_self hk']
  have hn : (0 : ℝ) < n := by exact_mod_cast hk0.trans hkn
  have hp : (0 : ℝ) < k / n := by positivity
  have hq : (0 : ℝ) < 1 - k / n := sub_pos.2 ((div_lt_one hn).2 (by exact_mod_cast hkn))
  have hH : -(n * binEntropy ((k : ℝ) / n)) =
      k * log ((k : ℝ) / n) + ((n - k : ℕ) : ℝ) * log (1 - (k : ℝ) / n) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def, Nat.cast_sub hkn.le]
    field_simp
    ring
  rw [hH, exp_add, exp_natCast_mul, exp_natCast_mul, exp_log hp, exp_log hq]

/-- The two-block coefficient `(n / k) ^ k * (n / (n - k)) ^ (n - k)` is at most `2 ^ n`.
This is the reciprocal form of the binary-entropy bound `H(k / n) ≤ log 2`, including the
endpoint cases `k = 0` and `k = n`. -/
theorem div_pow_mul_div_sub_pow_le_two_pow {n k : ℕ} (hk : k ≤ n) :
    ((n : ℝ) / k) ^ k * ((n : ℝ) / (n - k)) ^ (n - k) ≤ (2 : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.eq_zero_of_le_zero hk]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  calc
    ((n : ℝ) / k) ^ k * ((n : ℝ) / (n - k)) ^ (n - k) =
        (((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k))⁻¹ := by
      simp [← inv_pow, inv_div, one_sub_div hn', mul_comm]
    _ = exp (n * binEntropy ((k : ℝ) / n)) := by
      rw [pow_mul_one_sub_pow_eq_exp_neg_mul_binEntropy hk, exp_neg, inv_inv]
    _ ≤ exp (n * log 2) :=
      exp_le_exp.2 (mul_le_mul_of_nonneg_left binEntropy_le_log_two n.cast_nonneg)
    _ = (2 : ℝ) ^ n := by rw [exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)]

/-- **Upper binomial–entropy bound**: `C(n, k) ≤ exp (n H(k / n))`. For `k > n` the left side is
`0`. -/
theorem choose_le_exp_mul_binEntropy (n k : ℕ) :
    (n.choose k : ℝ) ≤ exp (n * binEntropy ((k : ℝ) / n)) := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero]
    exact (exp_pos _).le
  have hq : (0 : ℝ) ≤ 1 - k / n :=
    sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast hkn) n.cast_nonneg)
  -- the binomial probability of `k` at rate `k / n` is at most the total, `1`
  have h : ((k : ℝ) / n) ^ k * (1 - k / n) ^ (n - k) * n.choose k ≤ 1 := by
    have h := single_le_sum (s := range (n + 1)) (f := fun j ↦ ((k : ℝ) / n) ^ j *
      (1 - (k : ℝ) / n) ^ (n - j) * (n.choose j : ℝ)) (fun j _ ↦ by positivity)
      (mem_range.2 (Nat.lt_succ_of_le hkn))
    rwa [← add_pow, add_sub_cancel, one_pow] at h
  -- that probability is `exp (-n H(k / n)) C(n, k)`
  rwa [pow_mul_one_sub_pow_eq_exp_neg_mul_binEntropy hkn, exp_neg, inv_mul_le_iff₀ (exp_pos _),
    mul_one] at h

/-- **Lower binomial–entropy bound**: `exp (n H(k / n)) / (n + 1) ≤ C(n, k)` for `k ≤ n`. -/
theorem exp_mul_binEntropy_div_le_choose {n k : ℕ} (hk : k ≤ n) :
    exp (n * binEntropy ((k : ℝ) / n)) / (n + 1) ≤ n.choose k := by
  -- the rate `k / n` has the mode `k`, whose binomial probability is at least `1 / (n + 1)`
  have hmean : (n : ℝ) * ((k : ℝ) / n) = k := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl := Nat.le_zero.1 hk
      simp
    exact mul_div_cancel₀ _ (by exact_mod_cast hn.ne')
  have hmode := add_one_mul_mem_Icc_of_mul_eq hmean (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hk) n.cast_nonneg)
  have hsum : 1 ≤ (n + 1) * (exp (-(n * binEntropy ((k : ℝ) / n))) * n.choose k) := by
    rw [← pow_mul_one_sub_pow_eq_exp_neg_mul_binEntropy hk]
    exact one_le_add_one_mul_binomial_of_mem_Icc hk hmode
  calc exp (n * binEntropy ((k : ℝ) / n)) / (n + 1)
      ≤ exp (n * binEntropy ((k : ℝ) / n)) / (n + 1) *
          ((n + 1) * (exp (-(n * binEntropy ((k : ℝ) / n))) * n.choose k)) :=
        le_mul_of_one_le_right (by positivity) hsum
    _ = n.choose k := by
        rw [exp_neg]
        field_simp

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
