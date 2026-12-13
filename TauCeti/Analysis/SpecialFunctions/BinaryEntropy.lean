/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Nat.Choose.Sum

/-!
# Binomial coefficients and the binary entropy

For `0 ≤ k ≤ n`, the binomial coefficient `C(n, k)` is exponential in `n` with rate the binary
entropy `H(k / n)` (`Real.binEntropy`), up to a polynomial factor:

```text
  exp (n H(k / n)) / (n + 1) ≤ C(n, k) ≤ exp (n H(k / n)).
```

With `p = k / n`, the binomial probabilities `b_j = C(n, j) p ^ j (1 - p) ^ (n - j)` sum to `1`
(Mathlib's `add_pow`), and `b_k = C(n, k) exp (-n H(p))`. The upper bound says `b_k ≤ 1`. For the
lower bound, `b_k` is the largest of the `n + 1` probabilities, because the ratio
`b_{j+1} / b_j = (n - j) p / ((j + 1) (1 - p))` is at least `1` exactly for `j < k`; so
`1 ≤ (n + 1) b_k`.

These elementary bounds replace Stirling's formula when counting configurations by their type, as
in the thermodynamic limit of mean-field spin models.

## Main results

* `TauCeti.choose_le_exp_mul_binEntropy`: `C(n, k) ≤ exp (n H(k / n))`.
* `TauCeti.exp_mul_binEntropy_div_le_choose`: `exp (n H(k / n)) / (n + 1) ≤ C(n, k)`.
* `TauCeti.pow_mul_one_sub_pow_eq_exp_neg_mul_binEntropy`: for `p = k / n` with `k ≤ n`,
  `p ^ k (1 - p) ^ (n - k) = exp (-n H(p))`.
* `TauCeti.div_pow_mul_div_sub_pow_le_two_pow`: the two-block coefficient
  `(n / k) ^ k * (n / (n - k)) ^ (n - k)` is at most `2 ^ n` for `k ≤ n`.
* `TauCeti.binomial_le_binomial_self`: for `p = k / n` with `k ≤ n`, the binomial probability
  `p ^ j (1 - p) ^ (n - j) C(n, j)` is largest at `j = k`.
* `TauCeti.one_le_succ_mul_binomial_self` and `TauCeti.one_le_succ_mul_choose_mul_pow_mul_pow`:
  the binomial probability at the mode is at least `1 / (n + 1)`, for `p = k / n` and for any rate
  `p ≤ 1` with `n p` a natural number.

## References

* T. M. Cover and J. A. Thomas, *Elements of information theory*, second edition, Wiley, 2006,
  Example 11.1.3, where the same bounds are derived from the method of types.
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

/-- With `p = k / n`, the binomial probabilities `b_j = p ^ j (1 - p) ^ (n - j) C(n, j)` sum to `1`.
-/
private theorem sum_binomial_eq_one (n k : ℕ) :
    ∑ j ∈ range (n + 1), ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - j) * n.choose j = 1 := by
  rw [← add_pow, add_sub_cancel, one_pow]

/-- **Upper binomial–entropy bound**: `C(n, k) ≤ exp (n H(k / n))`. For `k > n` the left side is
`0`. -/
theorem choose_le_exp_mul_binEntropy (n k : ℕ) :
    (n.choose k : ℝ) ≤ exp (n * binEntropy ((k : ℝ) / n)) := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero]
    exact (exp_pos _).le
  have hq : (0 : ℝ) ≤ 1 - k / n :=
    sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast hkn) n.cast_nonneg)
  -- the binomial probability `exp (-n H(k / n)) C(n, k)` of `k` is at most `1`
  have h := single_le_sum (s := range (n + 1)) (f := fun j ↦ ((k : ℝ) / n) ^ j *
    (1 - (k : ℝ) / n) ^ (n - j) * (n.choose j : ℝ)) (fun j _ ↦ by positivity)
    (mem_range.2 (Nat.lt_succ_of_le hkn))
  rwa [sum_binomial_eq_one, pow_mul_one_sub_pow_eq_exp_neg_mul_binEntropy hkn, exp_neg,
    inv_mul_le_iff₀ (exp_pos _), mul_one] at h

/-- Consecutive binomial probabilities: with `q = 1 - p`,
`b_{j+1} (j + 1) q = b_j (n - j) p`, where `b_j = p ^ j q ^ (n - j) C(n, j)`. -/
private theorem binomial_succ_mul {n j : ℕ} (p : ℝ) (hj : j < n) :
    p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) * n.choose (j + 1) * ((j + 1) * (1 - p)) =
      p ^ j * (1 - p) ^ (n - j) * n.choose j * ((n - j) * p) := by
  have hc : ((n.choose (j + 1) : ℕ) : ℝ) * (j + 1) = n.choose j * (n - j) := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n j)
    push_cast [Nat.cast_sub hj.le] at h
    exact h
  rw [show n - j = n - (j + 1) + 1 by omega, pow_succ, pow_succ]
  linear_combination (p ^ j * p * (1 - p) ^ (n - (j + 1)) * (1 - p)) * hc

/-- The binomial probabilities increase from `j` to `j + 1` when `(j + 1) (1 - p) ≤ (n - j) p`. -/
private theorem binomial_le_succ {n j : ℕ} {p : ℝ} (hp : 0 ≤ p) (hq : 0 < 1 - p) (hj : j < n)
    (h : (j + 1) * (1 - p) ≤ (n - j) * p) :
    p ^ j * (1 - p) ^ (n - j) * n.choose j ≤
      p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) * n.choose (j + 1) := by
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ((j : ℝ) + 1) * (1 - p))
  rw [binomial_succ_mul p hj]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The binomial probabilities decrease from `j` to `j + 1` when `(n - j) p ≤ (j + 1) (1 - p)`. -/
private theorem binomial_succ_le {n j : ℕ} {p : ℝ} (hp : 0 ≤ p) (hq : 0 < 1 - p) (hj : j < n)
    (h : (n - j) * p ≤ (j + 1) * (1 - p)) :
    p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) * n.choose (j + 1) ≤
      p ^ j * (1 - p) ^ (n - j) * n.choose j := by
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ((j : ℝ) + 1) * (1 - p))
  rw [binomial_succ_mul p hj]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **The mode of the binomial law**: with success probability `p = k / n` for `k ≤ n`, the
probability `p ^ k (1 - p) ^ (n - k) C(n, k)` of `k` successes is the largest of the binomial
probabilities. -/
theorem binomial_le_binomial_self {n k : ℕ} (j : ℕ) (hkn : k ≤ n) :
    ((k : ℝ) / n) ^ j * (1 - (k : ℝ) / n) ^ (n - j) * n.choose j ≤
      ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) * n.choose k := by
  rcases hkn.lt_or_eq with hkn | rfl
  swap
  · -- at `p = 1` only the term of `k = n` is nonzero
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      simp [div_self hk', zero_pow (Nat.sub_ne_zero_of_lt hjk)]
    · exact le_rfl
    · have h : (0 : ℝ) ≤ ((k : ℝ) / k) ^ k := by positivity
      simpa [Nat.choose_eq_zero_of_lt hkj] using h
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hkn
  have hp : (0 : ℝ) ≤ k / n := by positivity
  have hq : (0 : ℝ) < 1 - k / n := sub_pos.2 ((div_lt_one hn).2 (by exact_mod_cast hkn))
  rcases lt_or_ge n j with hnj | hj
  · rw [Nat.choose_eq_zero_of_lt hnj, Nat.cast_zero, mul_zero]
    positivity
  rcases le_total j k with hjk | hkj
  · -- climb from `j` to `k`
    have key (d : ℕ) (hd : d ≤ k) : ((k : ℝ) / n) ^ (k - d) * (1 - (k : ℝ) / n) ^ (n - (k - d)) *
        n.choose (k - d) ≤ ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) * n.choose k := by
      induction d with
      | zero => simp
      | succ d ih =>
        have hi : k - (d + 1) + 1 = k - d := by omega
        have hik : ((k - (d + 1) : ℕ) : ℝ) + 1 ≤ k := by
          exact_mod_cast (by omega : k - (d + 1) + 1 ≤ k)
        have hd : (n - ((k - (d + 1) : ℕ) : ℝ)) * ((k : ℝ) / n) -
            (((k - (d + 1) : ℕ) : ℝ) + 1) * (1 - k / n) =
              k - (((k - (d + 1) : ℕ) : ℝ) + 1) + k / n := by
          field_simp
          ring
        have h := binomial_le_succ (n := n) (j := k - (d + 1)) hp hq (by omega) (by linarith)
        rw [hi] at h
        exact h.trans (ih (by omega))
    simpa [Nat.sub_sub_self hjk] using key (k - j) (Nat.sub_le k j)
  · -- descend from `k` to `j`
    induction j, hkj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hkj ih =>
      have hjk : (k : ℝ) ≤ j := by exact_mod_cast hkj
      have hd : (j + 1) * (1 - (k : ℝ) / n) - (n - j) * (k / n) = j + 1 - k - k / n := by
        field_simp
        ring
      exact (binomial_succ_le (n := n) (j := j) hp hq (by omega) (by linarith)).trans
        (ih (by omega))

/-- **The binomial probability at the mode**: with `p = k / n` for `k ≤ n`, the probability
`p ^ k (1 - p) ^ (n - k) C(n, k)` of `k` successes is at least `1 / (n + 1)`, as the largest of the
`n + 1` binomial probabilities, which sum to `1`. -/
theorem one_le_succ_mul_binomial_self {n k : ℕ} (hkn : k ≤ n) :
    1 ≤ (n + 1) * (((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) * n.choose k) :=
  calc (1 : ℝ) = _ := (sum_binomial_eq_one n k).symm
    _ ≤ ∑ _j ∈ range (n + 1), ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) * n.choose k :=
        sum_le_sum fun j _ ↦ binomial_le_binomial_self j hkn
    _ = _ := by simp

/-- **The binomial mode bound** for any rate: when `n p` is a natural number `s` and `p ≤ 1`, the
binomial probability `C(n, s) p ^ s (1 - p) ^ (n - s)` of `s` successes is at least `1 / (n + 1)`.
For `n > 0` the rate is `s / n`; with no trials every rate gives `s = 0` and probability `1`. -/
theorem one_le_succ_mul_choose_mul_pow_mul_pow {n s : ℕ} {p : ℝ} (hp1 : p ≤ 1)
    (hs : (s : ℝ) = n * p) : 1 ≤ ((n : ℝ) + 1) * (n.choose s * p ^ s * (1 - p) ^ (n - s)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : s = 0 := by
      have : (s : ℝ) = 0 := by simpa using hs
      exact_mod_cast this
    simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain rfl : p = s / n := by rw [hs]; field_simp
  have hsn : s ≤ n := by
    have : (s : ℝ) ≤ n := (div_le_one hn').1 hp1
    exact_mod_cast this
  have h := one_le_succ_mul_binomial_self hsn
  linarith [show ((s : ℝ) / n) ^ s * (1 - (s : ℝ) / n) ^ (n - s) * n.choose s =
    n.choose s * ((s : ℝ) / n) ^ s * (1 - (s : ℝ) / n) ^ (n - s) by ring]

/-- **Lower binomial–entropy bound**: `exp (n H(k / n)) / (n + 1) ≤ C(n, k)` for `k ≤ n`. -/
theorem exp_mul_binEntropy_div_le_choose {n k : ℕ} (hk : k ≤ n) :
    exp (n * binEntropy ((k : ℝ) / n)) / (n + 1) ≤ n.choose k := by
  have hsum : 1 ≤ (n + 1) * (exp (-(n * binEntropy ((k : ℝ) / n))) * n.choose k) := by
    rw [← pow_mul_one_sub_pow_eq_exp_neg_mul_binEntropy hk]
    exact one_le_succ_mul_binomial_self hk
  calc exp (n * binEntropy ((k : ℝ) / n)) / (n + 1)
      ≤ exp (n * binEntropy ((k : ℝ) / n)) / (n + 1) *
          ((n + 1) * (exp (-(n * binEntropy ((k : ℝ) / n))) * n.choose k)) :=
        le_mul_of_one_le_right (by positivity) hsum
    _ = n.choose k := by
        rw [exp_neg]
        field_simp

end TauCeti
