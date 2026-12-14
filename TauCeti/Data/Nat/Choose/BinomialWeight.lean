/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Data.Nat.Choose.Cast

/-!
# Binomial weights

The binomial weights `b_j = p ^ j (1 - p) ^ (n - j) C(n, j)` are the probabilities of `j`
successes in `n` trials of rate `p`. They sum to `1` by the binomial theorem, in any commutative
ring. Consecutive weights satisfy `b_{j+1} (j + 1) (1 - p) = b_j (n - j) p`, so for a rate in
`[0, 1)` the weights increase from `j` to `j + 1` when `(j + 1) (1 - p) ≤ (n - j) p` and decrease
when the reverse inequality holds. Beyond `n` all weights vanish.

## Main results

* `Nat.sum_binomial_eq_one`: the binomial weights sum to `1`.
* `TauCeti.binomial_succ_mul`: the recurrence between consecutive weights.
* `TauCeti.binomial_le_succ` and `TauCeti.binomial_succ_le`: the comparisons between consecutive
  weights.
-/

public section

open Finset

namespace Nat

/-- The binomial weights `p ^ j (1 - p) ^ (n - j) C(n, j)` sum to `1`. -/
theorem sum_binomial_eq_one {R : Type*} [CommRing R] (n : ℕ) (p : R) :
    ∑ j ∈ range (n + 1), p ^ j * (1 - p) ^ (n - j) * n.choose j = 1 := by
  simpa using (add_pow p (1 - p) n).symm

end Nat

namespace TauCeti

/-- **Consecutive binomial weights**: with `q = 1 - p`,
`b_{j+1} (j + 1) q = b_j (n - j) p`, where `b_j = p ^ j q ^ (n - j) C(n, j)`. Beyond `n` both sides
vanish. -/
theorem binomial_succ_mul (p : ℝ) (n j : ℕ) :
    p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) * n.choose (j + 1) * ((j + 1) * (1 - p)) =
      p ^ j * (1 - p) ^ (n - j) * n.choose j * ((n - j) * p) := by
  have hc := Nat.cast_choose_mul_sub (R := ℝ) n j
  rcases lt_or_ge j n with hj | hj
  · have hnj : n - j = n - (j + 1) + 1 := by omega
    rw [hnj, pow_succ, pow_succ]
    linear_combination (-(p ^ j * p * (1 - p) ^ (n - (j + 1)) * (1 - p))) * hc
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < j + 1), Nat.cast_zero, mul_zero] at hc ⊢
    linear_combination (-(p ^ j * (1 - p) ^ (n - j) * p)) * hc

/-- The binomial weights increase from `j` to `j + 1` when `(j + 1) (1 - p) ≤ (n - j) p`, for a rate
below `1`. -/
theorem binomial_le_succ {n j : ℕ} {p : ℝ} (hq : 0 < 1 - p)
    (h : ((j : ℝ) + 1) * (1 - p) ≤ (n - j) * p) :
    p ^ j * (1 - p) ^ (n - j) * n.choose j ≤
      p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) * n.choose (j + 1) := by
  rcases lt_trichotomy j n with hj | rfl | hj
  · -- the condition forces `0 ≤ p`
    have hnj : (0 : ℝ) < n - j := by
      have : (j : ℝ) < n := by exact_mod_cast hj
      linarith
    have hp : 0 ≤ p := by nlinarith [hnj, (by positivity : (0 : ℝ) < ((j : ℝ) + 1) * (1 - p))]
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ((j : ℝ) + 1) * (1 - p))
    rw [binomial_succ_mul p n j]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · -- at `j = n` the condition fails
    rw [sub_self, zero_mul] at h
    exact absurd h (not_le.2 (by positivity))
  · simp [Nat.choose_eq_zero_of_lt hj, Nat.choose_eq_zero_of_lt (hj.trans (Nat.lt_succ_self j))]

/-- The binomial weights decrease from `j` to `j + 1` when `(n - j) p ≤ (j + 1) (1 - p)`, for a
nonnegative rate. -/
theorem binomial_succ_le {n j : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (h : ((n : ℝ) - j) * p ≤ (j + 1) * (1 - p)) :
    p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) * n.choose (j + 1) ≤
      p ^ j * (1 - p) ^ (n - j) * n.choose j := by
  rcases lt_or_ge j n with hj | hj
  · -- the condition forces `p < 1`
    have hnj : (1 : ℝ) ≤ n - j := by
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      linarith
    have hq : 0 < 1 - p := by
      by_contra hq
      nlinarith [(by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ((j : ℝ) + 1) * (1 - p))
    rw [binomial_succ_mul p n j]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · -- beyond `n` the left side vanishes
    rw [Nat.choose_eq_zero_of_lt (by omega : n < j + 1), Nat.sub_eq_zero_of_le hj]
    simp only [Nat.cast_zero, mul_zero, pow_zero, mul_one]
    positivity

end TauCeti
