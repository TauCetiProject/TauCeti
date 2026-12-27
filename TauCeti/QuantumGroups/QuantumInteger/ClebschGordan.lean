/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Dist
public import TauCeti.QuantumGroups.QuantumInteger.Chebyshev

/-!
# Clebsch–Gordan products of quantum integers

Write `[n]` for the quantum integer at a loop parameter `δ`. The addition formula
`TauCeti.qInt_add_add_one` telescopes to the Clebsch–Gordan rule for `[a + 1] [b + 1]`.
The product `[b + 1] [a + b]` exceeds `[b] [a + b + 1]` by `[a]`, that is,
`[b + 1] [a + b] - [b] [a + b + 1] = [a]` (`TauCeti.qInt_add_qInt_mul_qInt`).
If `[k + 2] = 0`, multiplication by `[k + 1]` reflects the labels `0, …, k`. Reflecting
both labels in a product leaves it unchanged and gives the truncated rule even in rings
with zero divisors. In particular this calculation applies inside a Grothendieck ring.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R]

open Polynomial Polynomial.Chebyshev in
/-- An exchange rule for products of quantum integers: `[b + 1] [a + b] - [b] [a + b + 1] = [a]`,
stated without subtraction. -/
theorem qInt_add_qInt_mul_qInt (δ : R) (a b : ℕ) :
    qInt R δ a + qInt R δ b * qInt R δ (a + b + 1) =
      qInt R δ (b + 1) * qInt R δ (a + b) := by
  have h := congrArg (eval δ) (S_mul_S_add_one_sub_S_add_one_mul_S R ((a : ℤ) + b - 1) (b - 1))
  rw [sub_add_cancel, sub_add_cancel, show (a : ℤ) + b - 1 - (b - 1) - 1 = a - 1 by ring,
    eval_sub, eval_mul, eval_mul] at h
  simp only [qInt_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  linear_combination -h

/-- The Clebsch–Gordan rule for quantum integers. The indices on the right run from
`|a - b| + 1` to `a + b + 1` in steps of two. -/
theorem qInt_mul_qInt_eq_sum (δ : R) (a b : ℕ) :
    qInt R δ (a + 1) * qInt R δ (b + 1) =
      ∑ j ∈ Finset.range (min a b + 1), qInt R δ (Nat.dist a b + 2 * j + 1) := by
  induction a generalizing b with
  | zero => simp [Nat.dist_zero_left]
  | succ a ih =>
    cases b with
    | zero => simp [Nat.dist_zero_right]
    | succ b =>
      rw [Nat.succ_min_succ, Nat.dist_succ_succ, Finset.sum_range_succ, ← ih,
        ← sub_eq_iff_eq_add', ← qInt_add_add_one]
      congr 1
      unfold Nat.dist
      omega

open Polynomial Polynomial.Chebyshev in
/-- If `[k + 2] = 0`, multiplying by `[k + 1]` sends label `a` to `k - a` for `a ≤ k`.
The formula also holds at the wall `a = k + 1`, with both sides zero. -/
theorem qInt_mul_qInt_eq_qInt_sub_of_add_two_eq_zero {δ : R} {k a : ℕ}
    (h : qInt R δ (k + 2) = 0) (ha : a ≤ k + 1) :
    qInt R δ (a + 1) * qInt R δ (k + 1) = qInt R δ (k + 1 - a) := by
  rw [qInt_def, show ((k + 2 : ℕ) : ℤ) - 1 = k + 1 by omega] at h
  have hadd := congrArg (eval δ) (S_add R (-(a : ℤ) - 1) (k + 1))
  rw [show -(a : ℤ) - 1 - 1 = -a - 2 by omega, S_neg_sub_two] at hadd
  simpa [qInt_def, Nat.cast_sub ha, h,
    show (k : ℤ) + 1 - a - 1 = -a - 1 + (k + 1) by omega] using hadd.symm

/-- Truncated Clebsch–Gordan rule at `[k + 2] = 0`. The largest label in the progression is
`min (a + b) (2 * k - a - b)`. -/
theorem qInt_mul_qInt_eq_sum_of_add_two_eq_zero {δ : R} {k a b : ℕ}
    (h : qInt R δ (k + 2) = 0) (ha : a ≤ k) (hb : b ≤ k) :
    qInt R δ (a + 1) * qInt R δ (b + 1) =
      ∑ j ∈ Finset.range (min (min a b) (k - max a b) + 1),
        qInt R δ (Nat.dist a b + 2 * j + 1) := by
  by_cases hab : a + b ≤ k
  · rw [min_eq_left (show min a b ≤ k - max a b by omega), qInt_mul_qInt_eq_sum]
  have hsq : qInt R δ (k + 1) * qInt R δ (k + 1) = 1 := by
    simpa using qInt_mul_qInt_eq_qInt_sub_of_add_two_eq_zero h (Nat.le_succ k)
  have href (n : ℕ) (hn : n ≤ k) :
      qInt R δ (n + 1) * qInt R δ (k + 1) = qInt R δ (k - n + 1) := by
    rw [qInt_mul_qInt_eq_qInt_sub_of_add_two_eq_zero h (by omega),
      show k + 1 - n = k - n + 1 by omega]
  calc
    _ = qInt R δ (k - a + 1) * qInt R δ (k - b + 1) := by
      rw [← href a ha, ← href b hb, mul_mul_mul_comm, hsq, mul_one]
    _ = _ := by
      rw [qInt_mul_qInt_eq_sum, show min (k - a) (k - b) = min (min a b) (k - max a b) by omega,
        show Nat.dist (k - a) (k - b) = Nat.dist a b by unfold Nat.dist; omega]

end TauCeti
