/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The Gram determinant of the powers and their derivatives

For the vectors `v = (1, x, …, x ^ (n - 1))` and `v' = (0, 1, 2 x, …, (n - 1) x ^ (n - 2))` over a
ring, the Gram determinant `(v ⬝ v) (v' ⬝ v') - (v ⬝ v') ^ 2` is the sum of the squares
of the `2 × 2` minors of the matrix with rows `v` and `v'`. The minor of the columns `i < j` is
`(j - i) x ^ (i + j - 1)`, so the determinant is a polynomial in `x ^ 2` whose coefficients are sums
of squares of integers.

## Main results

* `TauCeti.sum_pow_sq_mul_sum_sq_sub_sq`: the expansion of the Gram determinant, in any ring. All
  terms are polynomials in `x` with integer coefficients, so `x` need not be central.
-/

public section

open Finset

namespace TauCeti

/-- `sum_pow_sq_mul_sum_sq_sub_sq` in a commutative ring. -/
private theorem sum_pow_sq_mul_sum_sq_sub_sq_aux {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (∑ i ∈ range n, (x ^ i) ^ 2) * (∑ i ∈ range n, (i * x ^ (i - 1)) ^ 2) -
        (∑ i ∈ range n, x ^ i * (i * x ^ (i - 1))) ^ 2 =
      ∑ j ∈ range n, ∑ i ∈ range j, ((j : R) - i) ^ 2 * (x ^ 2) ^ (i + j - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- The pairs `(i, n)` contribute the squares of the minors `xⁱ (xⁿ)′ - xⁿ (xⁱ)′`.
    have h : ∑ i ∈ range n, ((n : R) - i) ^ 2 * (x ^ 2) ^ (i + n - 1) =
        (∑ i ∈ range n, (x ^ i) ^ 2) * (n * x ^ (n - 1)) ^ 2 -
          2 * (∑ i ∈ range n, x ^ i * (i * x ^ (i - 1))) * (n * x ^ (n - 1) * x ^ n) +
          (∑ i ∈ range n, (i * x ^ (i - 1)) ^ 2) * (x ^ n) ^ 2 := by
      simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt (mem_range.1 hi))
      rcases i with _ | i
      · simp
        ring
      · rw [show i + 1 + (m + 1) - 1 = i + m + 1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
        push_cast
        ring
    rw [sum_range_succ (fun j ↦ ∑ i ∈ range j, _) n, ← ih, h]
    simp only [sum_range_succ _ n]
    ring

/-- The Gram determinant of the powers `x ^ i`, `i < n`, and their derivatives `i x ^ (i - 1)` is
`∑_{i < j < n} (j - i) ^ 2 (x ^ 2) ^ (i + j - 1)`, in any ring. -/
theorem sum_pow_sq_mul_sum_sq_sub_sq {R : Type*} [Ring R] (x : R) (n : ℕ) :
    (∑ i ∈ range n, (x ^ i) ^ 2) * (∑ i ∈ range n, (i * x ^ (i - 1)) ^ 2) -
        (∑ i ∈ range n, x ^ i * (i * x ^ (i - 1))) ^ 2 =
      ∑ j ∈ range n, ∑ i ∈ range j, ((j : R) - i) ^ 2 * (x ^ 2) ^ (i + j - 1) := by
  -- Evaluate the identity for the variable of `ℤ[X]` at `x`.
  simpa only [map_sub, map_mul, map_pow, map_sum, map_natCast, Polynomial.aeval_X] using
    congrArg (Polynomial.aeval (R := ℤ) x) (sum_pow_sq_mul_sum_sq_sub_sq_aux Polynomial.X n)

end TauCeti
