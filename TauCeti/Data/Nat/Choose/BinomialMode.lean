/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The mode of the binomial law

The binomial probabilities `b_j = p ^ j (1 - p) ^ (n - j) C(n, j)` of `j` successes in `n` trials
of rate `p` sum to `1` (Mathlib's `add_pow`). The ratio
`b_{j+1} / b_j = (n - j) p / ((j + 1) (1 - p))` is at least `1` exactly when `j + 1 ≤ (n + 1) p`.
So `b_s` is the largest probability whenever `s ≤ (n + 1) p ≤ s + 1`, that is at a **mode** `s`,
and then `1 ≤ (n + 1) b_s`: the largest of `n + 1` numbers summing to `1` is at least their
average.

When `n p` is a natural number `s`, or when `p = s / n`, the number `s` is a mode. In these
forms the bound compares sampling a fixed number of elements with independent sampling:
conditioning independent sampling at rate `p` on having `s` elements costs at most a factor
`n + 1`.

## Main results

* `TauCeti.sum_binomial_eq_one`: the binomial probabilities sum to `1`.
* `TauCeti.binomial_le_binomial_of_mem_Icc`: if `(n + 1) p` lies between `s` and `s + 1`, the
  binomial probability is largest at `s`.
* `TauCeti.one_le_add_one_mul_binomial_of_mem_Icc`: at a mode `s`, the binomial probability is at
  least `1 / (n + 1)`.
-/

public section

open Finset

namespace TauCeti

/-- The binomial probabilities `p ^ j (1 - p) ^ (n - j) C(n, j)` sum to `1`. -/
theorem sum_binomial_eq_one (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n + 1), p ^ j * (1 - p) ^ (n - j) * n.choose j = 1 := by
  rw [← add_pow, add_sub_cancel, one_pow]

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

/-- **The mode of the binomial law.** If `(n + 1) p` lies between `s` and `s + 1`, for `s ≤ n`,
the binomial probability `p ^ j (1 - p) ^ (n - j) C(n, j)` is largest at `j = s`. -/
theorem binomial_le_binomial_of_mem_Icc {n s : ℕ} {p : ℝ} (hsn : s ≤ n)
    (hmode : ((n : ℝ) + 1) * p ∈ Set.Icc (s : ℝ) (s + 1)) (j : ℕ) :
    p ^ j * (1 - p) ^ (n - j) * n.choose j ≤ p ^ s * (1 - p) ^ (n - s) * n.choose s := by
  obtain ⟨h1, h2⟩ := hmode
  have hsn' : (s : ℝ) ≤ n := by exact_mod_cast hsn
  have hp : 0 ≤ p := by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  rcases lt_or_ge n j with hnj | hj
  · rw [Nat.choose_eq_zero_of_lt hnj, Nat.cast_zero, mul_zero]
    have : 0 ≤ 1 - p := by nlinarith
    positivity
  rcases (sub_nonneg.2 (show p ≤ 1 by nlinarith)).lt_or_eq with hq | hq
  swap
  · -- at `p = 1` the mode is `n`, the only outcome of positive probability
    obtain rfl : p = 1 := by linarith
    obtain rfl : s = n := by
      have : (n : ℝ) ≤ s := by linarith
      exact le_antisymm hsn (by exact_mod_cast this)
    rcases hj.lt_or_eq with hjs | rfl
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hjs)]
    · exact le_rfl
  rcases le_total j s with hjs | hsj
  · -- climb from `j` to `s`: below the mode the probabilities increase
    have up : ∀ m ≤ s, ∀ i ≤ m,
        p ^ i * (1 - p) ^ (n - i) * n.choose i ≤ p ^ m * (1 - p) ^ (n - m) * n.choose m := by
      intro m
      induction m with
      | zero => intro _ i hi; obtain rfl := Nat.le_zero.1 hi; exact le_rfl
      | succ m ih =>
        intro hm i hi
        rcases Nat.lt_or_ge m i with h | h
        · obtain rfl : i = m + 1 := by omega
          exact le_rfl
        · have hm' : ((m : ℝ) + 1) ≤ s := by exact_mod_cast hm
          exact (ih (by omega) i h).trans (binomial_le_succ hp hq (by omega) (by linarith))
    exact up s le_rfl j hjs
  · -- descend from `s` to `j`
    induction j, hsj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hsj ih =>
      have hsj' : (s : ℝ) ≤ j := by exact_mod_cast hsj
      exact (binomial_succ_le hp hq (by omega) (by nlinarith)).trans (ih (by omega))

/-- **The binomial probability at a mode.** If `(n + 1) p` lies between `s` and `s + 1`, for
`s ≤ n`, the probability `p ^ s (1 - p) ^ (n - s) C(n, s)` of `s` successes is at least
`1 / (n + 1)`: it is the largest of the `n + 1` binomial probabilities, which sum to `1`. -/
theorem one_le_add_one_mul_binomial_of_mem_Icc {n s : ℕ} {p : ℝ} (hsn : s ≤ n)
    (hmode : ((n : ℝ) + 1) * p ∈ Set.Icc (s : ℝ) (s + 1)) :
    1 ≤ ((n : ℝ) + 1) * (p ^ s * (1 - p) ^ (n - s) * n.choose s) := by
  have h := sum_le_card_nsmul (range (n + 1)) _ _ fun j _ ↦
    binomial_le_binomial_of_mem_Icc hsn hmode j
  rwa [sum_binomial_eq_one, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h

end TauCeti
