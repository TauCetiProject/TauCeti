/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-!
# The Euler operator on products of a linear factor power and a power of `X`

The operator `p ↦ X * p'` maps the product `(X - C a) ^ (j + 1) * X ^ k` to a combination of the
two neighbouring products `(X - C a) ^ j * X ^ (k + 1)` and `(X - C a) ^ (j + 1) * X ^ k`
(`Polynomial.X_mul_derivative_X_sub_C_pow_succ_mul_X_pow`). Multiplying by `X` absorbs the drop
in the power of `X`, so no case `k = 0` arises in the statement. On a polynomial written as a
combination of the family `(X - C a) ^ q * X ^ (n - q)`, the operator therefore acts by a two-term
recurrence on the coefficients of that combination, as for the Eulerian numbers.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- `X ((X - a) ^ (j + 1) X ^ k)' = (j + 1) (X - a) ^ j X ^ (k + 1) + k (X - a) ^ (j + 1) X ^ k`. -/
theorem X_mul_derivative_X_sub_C_pow_succ_mul_X_pow (a : R) (j k : ℕ) :
    X * derivative ((X - C a) ^ (j + 1) * X ^ k) =
      C ((j : R) + 1) * (X - C a) ^ j * X ^ (k + 1) + C (k : R) * (X - C a) ^ (j + 1) * X ^ k := by
  rcases k with _ | k
  · simp [derivative_pow]
    ring
  · simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, map_add, map_one,
      map_natCast]
    ring

end Polynomial
