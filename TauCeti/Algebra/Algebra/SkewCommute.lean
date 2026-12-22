/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Moving an element past a power, with an additional term

Let `x * u = a • (u * x) + y` in an algebra, where `y * u = b • (u * y)`. This file computes
`x * u ^ (n + 1)`. An example is a skew derivation `x` and multiplication `u` by an element, as
operators. For `y = 0` the formula is `TauCeti.mul_pow_of_mul_eq_smul_mul`.

## Main results

* `TauCeti.mul_pow_succ_of_mul_eq_smul_mul_add`: the formula for `x * u ^ (n + 1)`.
-/

public section

namespace TauCeti

/-- If `x * u = a • (u * x) + y` and `y * u = b • (u * y)` in an `R`-algebra, then
`x * u ^ (n + 1) = a ^ (n + 1) • (u ^ (n + 1) * x) + (∑ k ≤ n, a ^ k * b ^ (n - k)) • (u ^ n * y)`.
-/
theorem mul_pow_succ_of_mul_eq_smul_mul_add {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {a b : R} {u x y : A}
    (h : x * u = a • (u * x) + y) (hy : y * u = b • (u * y)) (n : ℕ) :
    x * u ^ (n + 1) = a ^ (n + 1) • (u ^ (n + 1) * x) +
      (∑ k ∈ Finset.range (n + 1), a ^ k * b ^ (n - k)) • (u ^ n * y) := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    have hsum : ∑ k ∈ Finset.range (n + 1 + 1), a ^ k * b ^ (n + 1 - k) =
        a ^ (n + 1) + (∑ k ∈ Finset.range (n + 1), a ^ k * b ^ (n - k)) * b := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), pow_succ, mul_assoc]
    rw [pow_succ u (n + 1), ← mul_assoc, ih, hsum, add_mul, smul_mul_assoc, smul_mul_assoc,
      mul_assoc, mul_assoc, h, hy, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc,
      ← mul_assoc, ← pow_succ, ← pow_succ, smul_add, smul_smul, smul_smul, ← pow_succ, add_smul,
      add_assoc]

end TauCeti
