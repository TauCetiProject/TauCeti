/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Data.Nat.Choose.Cast

/-!
# Binomial weights

The binomial weights `b_j = p ^ j (1 - p) ^ (n - j) C(n, j)` are the probabilities of `j`
successes in `n` trials of rate `p`; they sum to `1` by the binomial theorem (`add_pow`).
Consecutive weights satisfy `b_{j+1} (j + 1) (1 - p) = b_j (n - j) p` in any ring, so
in an ordered ring, for a rate in `[0, 1)`, the weights increase from `j` to `j + 1` when
`(j + 1) (1 - p) ≤ (n - j) p` and decrease when the reverse inequality holds. Beyond `n` all
weights vanish.

Trying `n` items at rate `p` and then the failures at rate `q` amounts to a single trial of each
item at rate `1 - (1 - p) (1 - q)`; the corresponding convolution of weights holds in any
commutative ring.

## Main results

* `TauCeti.binomial_succ_right_mul`: the recurrence between consecutive weights.
* `TauCeti.binomial_le_binomial_succ_right` and `TauCeti.binomial_succ_right_le_binomial`: the
  comparisons between consecutive weights.
* `TauCeti.sum_range_binomial_mul_binomial_sub`: the convolution of the weights of two rounds of
  trials.
-/

public section

namespace TauCeti

/-- The recurrence in a commutative ring, from which the general form is transported. -/
private theorem binomial_succ_right_mul_of_comm {R : Type*} [CommRing R] (n j : ℕ) (p : R) :
    p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) * n.choose (j + 1) * ((j + 1) * (1 - p)) =
      p ^ j * (1 - p) ^ (n - j) * n.choose j * ((n - j) * p) := by
  have hc := Nat.cast_choose_mul_sub (R := R) n j
  rcases lt_or_ge j n with hj | hj
  · have hnj : n - j = n - (j + 1) + 1 := by omega
    rw [hnj, pow_succ, pow_succ]
    linear_combination (-(p ^ j * p * (1 - p) ^ (n - (j + 1)) * (1 - p))) * hc
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < j + 1), Nat.cast_zero, mul_zero] at hc ⊢
    linear_combination (-(p ^ j * (1 - p) ^ (n - j) * p)) * hc

/-- **Consecutive binomial weights**: with `q = 1 - p`,
`b_{j+1} (j + 1) q = b_j (n - j) p`, where `b_j = p ^ j q ^ (n - j) C(n, j)`. Beyond `n` both sides
vanish. The ring need not be commutative, since `p`, `1 - p` and the casts commute. -/
theorem binomial_succ_right_mul {R : Type*} [Ring R] (n j : ℕ) (p : R) :
    p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) * n.choose (j + 1) * ((j + 1) * (1 - p)) =
      p ^ j * (1 - p) ^ (n - j) * n.choose j * ((n - j) * p) := by
  -- evaluate the identity for the indeterminate of `ℤ[X]` at `p`
  simpa using congrArg (Polynomial.aeval p)
    (binomial_succ_right_mul_of_comm n j (Polynomial.X : Polynomial ℤ))

/-- **Binomial weights of two rounds of trials**: the products of the weight of `r` successes in `n`
trials of rate `p` and the weight of `i - r` successes in `n - r` trials of rate `q` add up, over
`r ≤ i`, to the weight of `i` successes in `n` trials of rate `1 - (1 - p) (1 - q)`. Beyond `n` both
sides vanish. -/
theorem sum_range_binomial_mul_binomial_sub {R : Type*} [CommRing R] (n i : ℕ) (p q : R) :
    ∑ r ∈ Finset.range (i + 1), (p ^ r * (1 - p) ^ (n - r) * n.choose r) *
        (q ^ (i - r) * (1 - q) ^ (n - r - (i - r)) * (n - r).choose (i - r)) =
      (1 - (1 - p) * (1 - q)) ^ i * ((1 - p) * (1 - q)) ^ (n - i) * n.choose i := by
  rcases lt_or_ge n i with hi | hi
  · rw [Nat.choose_eq_zero_of_lt hi]
    refine (Finset.sum_eq_zero fun r _ ↦ ?_).trans (by simp)
    rcases lt_or_ge n r with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [Nat.choose_eq_zero_of_lt (show n - r < i - r by omega)]
  rw [show 1 - (1 - p) * (1 - q) = p + (1 - p) * q by ring, add_pow, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hri : r ≤ i := Finset.mem_range_succ_iff.1 hr
  have hch : (n.choose r : R) * (n - r).choose (i - r) = n.choose i * i.choose r := by
    exact_mod_cast congrArg (Nat.cast (R := R)) (Nat.choose_mul hri).symm
  have hpow : (1 - p) ^ (n - r) = (1 - p) ^ (i - r) * (1 - p) ^ (n - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [show n - r - (i - r) = n - i by omega, hpow, mul_pow, mul_pow]
  linear_combination p ^ r * (1 - p) ^ (i - r) * (1 - p) ^ (n - i) * q ^ (i - r) *
    (1 - q) ^ (n - i) * hch

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The binomial weights increase from `j` to `j + 1` when `(j + 1) (1 - p) ≤ (n - j) p`, for a rate
below `1`. -/
theorem binomial_le_binomial_succ_right {n j : ℕ} {p : R} (hq : 0 < 1 - p)
    (h : ((j : R) + 1) * (1 - p) ≤ (n - j) * p) :
    p ^ j * (1 - p) ^ (n - j) * n.choose j ≤
      p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) * n.choose (j + 1) := by
  rcases lt_trichotomy j n with hj | rfl | hj
  · -- the condition forces `0 ≤ p`
    have hnj : (0 : R) < n - j := by
      have : (j : R) < n := by exact_mod_cast hj
      linarith
    have hp : 0 ≤ p := by nlinarith [hnj, (by positivity : (0 : R) < ((j : R) + 1) * (1 - p))]
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ((j : R) + 1) * (1 - p))
    rw [binomial_succ_right_mul n j p]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · -- at `j = n` the condition fails
    rw [sub_self, zero_mul] at h
    exact absurd h (not_le.2 (by positivity))
  · simp [Nat.choose_eq_zero_of_lt hj, Nat.choose_eq_zero_of_lt (hj.trans (Nat.lt_succ_self j))]

/-- The binomial weights decrease from `j` to `j + 1` when `(n - j) p ≤ (j + 1) (1 - p)`, for a
nonnegative rate. -/
theorem binomial_succ_right_le_binomial {n j : ℕ} {p : R} (hp : 0 ≤ p)
    (h : ((n : R) - j) * p ≤ (j + 1) * (1 - p)) :
    p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) * n.choose (j + 1) ≤
      p ^ j * (1 - p) ^ (n - j) * n.choose j := by
  rcases lt_or_ge j n with hj | hj
  · -- the condition forces `p < 1`
    have hnj : (1 : R) ≤ n - j := by
      have : (j : R) + 1 ≤ n := by exact_mod_cast hj
      linarith
    have hq : 0 < 1 - p := by
      by_contra hq
      nlinarith [(by positivity : (0 : R) ≤ (j : R) + 1)]
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ((j : R) + 1) * (1 - p))
    rw [binomial_succ_right_mul n j p]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · -- beyond `n` the left side vanishes
    rw [Nat.choose_eq_zero_of_lt (by omega : n < j + 1), Nat.sub_eq_zero_of_le hj]
    simp only [Nat.cast_zero, mul_zero, pow_zero, mul_one]
    positivity

end TauCeti
