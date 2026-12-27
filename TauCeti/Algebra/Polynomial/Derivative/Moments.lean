/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative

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
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [derivative_add, mul_add, sum_add_index _ _ _ (by simp) (by simp [add_mul]), h₁, h₂,
      sum_add_index _ _ _ (by simp) (by simp [add_mul])]
  | monomial n a =>
    rcases n with _ | n
    · simp
    · rw [derivative_monomial, Nat.add_sub_cancel, X_mul_monomial,
        sum_monomial_index _ _ (by simp), sum_monomial_index _ _ (by simp), mul_assoc]

/-- The Euler operator shifts the moments: the moment of order `q` of `X * p'` is the moment of
order `q + 1` of `p`. -/
theorem sum_X_mul_derivative_mul_pow (p : R[X]) (q : ℕ) :
    (X * derivative p).sum (fun j a ↦ a * (j : R) ^ q) =
      p.sum fun j a ↦ a * (j : R) ^ (q + 1) := by
  simp only [sum_X_mul_derivative_mul, pow_succ']

end Polynomial
