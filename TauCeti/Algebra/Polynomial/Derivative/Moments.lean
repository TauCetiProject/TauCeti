/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Derivative

/-!
# The Euler operator and weighted sums of coefficients

The Euler operator `p ↦ X * p'` multiplies the coefficient `aⱼ` of a polynomial `∑ aⱼ Xʲ` by `j`.
So a weighted sum `∑ aⱼ * g j` of the coefficients of `X * p'` is the sum of the coefficients of `p`
with the weights `j * g j` (`Polynomial.sum_X_mul_derivative_mul`), and the moment of order `q` of
`X * p'` is the moment of order `q + 1` of `p` (`Polynomial.sum_X_mul_derivative_mul_pow`).
-/

public section

namespace Polynomial

variable {R : Type*} [Semiring R]

/-- A weighted sum of the coefficients of `X * p'` is the sum of the coefficients of `p` with the
weight of degree `j` multiplied by `j`. -/
theorem sum_X_mul_derivative_mul (p : R[X]) (g : ℕ → R) :
    (X * derivative p).sum (fun j a ↦ a * g j) = p.sum fun j a ↦ a * (j * g j) := by
  have hsupp : (X * derivative p).support ⊆ p.support := fun k hk ↦ by
    rw [mem_support_iff, coeff_X_mul_derivative] at hk
    exact mem_support_iff.2 (right_ne_zero_of_mul hk)
  rw [sum_eq_of_subset _ (by simp) hsupp, sum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [coeff_X_mul_derivative, Nat.cast_comm, mul_assoc]

/-- The Euler operator shifts the moments: the moment of order `q` of `X * p'` is the moment of
order `q + 1` of `p`. -/
theorem sum_X_mul_derivative_mul_pow (p : R[X]) (q : ℕ) :
    (X * derivative p).sum (fun j a ↦ a * (j : R) ^ q) =
      p.sum fun j a ↦ a * (j : R) ^ (q + 1) := by
  simp only [sum_X_mul_derivative_mul, pow_succ']

end Polynomial
