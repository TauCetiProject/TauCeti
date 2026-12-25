/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic.Module
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Moving an element past a product or a power

If `x` moves past `u` and past `v` in an algebra with scalar factors, then it moves past `u * v`
with the product of the factors. For the powers of one element this is
`TauCeti.mul_pow_of_mul_eq_smul_mul`.

There is also a formula for a power with an additional term. Let `x * u = a • (u * x) + y`, where
`y * u = b • (u * y)`. This file computes `x * u ^ (n + 1)`. An example is a skew derivation `x` and
multiplication `u` by an element, as operators. For `y = 0` the formula is again
`TauCeti.mul_pow_of_mul_eq_smul_mul`.

## Main results

* `TauCeti.mul_mul_of_mul_eq_smul_mul`: `x * u = c • (u * x)` and `x * v = d • (v * x)` imply
  `x * (u * v) = (c * d) • (u * v * x)`.
* `TauCeti.mul_pow_succ_of_mul_eq_smul_mul_add`: the formula for `x * u ^ (n + 1)`.
-/

public section

namespace TauCeti

/-- If `x * u = c • (u * x)` and `x * v = d • (v * x)` in an `R`-algebra, then
`x * (u * v) = (c * d) • (u * v * x)`. -/
theorem mul_mul_of_mul_eq_smul_mul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {c d : R} {x u v : A} (hu : x * u = c • (u * x)) (hv : x * v = d • (v * x)) :
    x * (u * v) = (c * d) • (u * v * x) := by
  rw [← mul_assoc, hu, smul_mul_assoc, mul_assoc u x v, hv, mul_smul_comm, smul_smul, mul_assoc]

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
    have hsum := sum_range_succ_smul_pow_sub' (fun k => a ^ k) b n
    simp only [smul_eq_mul, mul_one] at hsum
    rw [pow_succ u (n + 1), ← mul_assoc, ih, hsum]
    simp only [pow_succ, add_mul, smul_mul_assoc, mul_assoc, h, hy, mul_add, mul_smul_comm]
    module

end TauCeti
