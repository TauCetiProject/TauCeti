/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# Factorials as products over a range

Two product formulas for factorials, cast into a ring:

* `Nat.cast_prod_range_add_mul_factorial`: in a commutative semiring,
  `(α + 1) ⋯ (α + n) · α! = (α + n)!`, the cast of `Nat.factorial_mul_ascFactorial`.
* `Nat.four_pow_mul_prod_range_add_three_halves_mul_factorial`: in a field in which `2 ≠ 0`,
  `4 ^ n · (3/2) (5/2) ⋯ (n + 1/2) · n! = (2n + 1)!`, since `4 ^ n (3/2) ⋯ (n + 1/2)` is the
  product `2 ^ n · 3 · 5 ⋯ (2n + 1)` and `2 ^ n n!` is the product of the even numbers up to `2n`.
-/

public section

open Finset

namespace Nat

/-- `(α + 1) ⋯ (α + n) · α! = (α + n)!` in a commutative semiring. -/
theorem cast_prod_range_add_mul_factorial {R : Type*} [CommSemiring R] (α n : ℕ) :
    (∏ m ∈ range n, ((α : R) + ((m : R) + 1))) * α.factorial = (α + n).factorial := by
  rw [← Nat.factorial_mul_ascFactorial, Nat.ascFactorial_eq_prod_range]
  push_cast
  rw [mul_comm]
  congr 1
  exact prod_congr rfl fun m _ => by ring

/-- `4 ^ n · (3/2) (5/2) ⋯ (n + 1/2) · n! = (2n + 1)!` in a field in which `2 ≠ 0`. -/
theorem four_pow_mul_prod_range_add_three_halves_mul_factorial {K : Type*} [Field K]
    [NeZero (2 : K)] (n : ℕ) :
    (4 : K) ^ n * (∏ k ∈ range n, ((k : K) + 3 / 2)) * n.factorial = (2 * n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (2 * (n + 1) + 1).factorial = (2 * n + 3) * ((2 * n + 2) * (2 * n + 1).factorial) := by
      rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ]
    have h2 : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
    rw [prod_range_succ, Nat.factorial_succ, h]
    push_cast
    linear_combination (4 * ((n : K) + 3 / 2) * (n + 1)) * ih +
      6 * ((n : K) + 1) * ((2 * n + 1).factorial : K) * h2

end Nat
