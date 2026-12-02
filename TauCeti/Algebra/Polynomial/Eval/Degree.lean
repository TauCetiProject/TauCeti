/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Rescaling a monomial and evaluating bounded-degree polynomials over `Fin a`

Substituting `C q * X` for the variable of the monomial `a Xⁿ` multiplies its coefficient by `qⁿ`.
This is the monomial case of Mathlib's `Polynomial.comp_C_mul_X_coeff`, stated as an equality of
polynomials so that it can be used to rewrite monomials directly.

For a polynomial `p : R₀[X]` with `p.degree < a`, `Polynomial.eval₂_eq_sum_fin` expresses
`p.eval₂ φ x` as a finite sum over `k : Fin a`, companion to `Polynomial.eval₂_eq_sum_range'`.
-/

public section

namespace Polynomial

variable {R : Type*} [Semiring R]

/-- Rescaling the variable of a monomial: `(a Xⁿ)(qX) = a qⁿ Xⁿ`. -/
theorem monomial_comp_C_mul_X (q a : R) (n : ℕ) :
    (monomial n a).comp (C q * X) = monomial n (a * q ^ n) := by
  ext k
  simp only [comp_C_mul_X_coeff, coeff_monomial, Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · rw [zero_mul]

/-- Evaluating a polynomial of degree `< a` along a ring homomorphism `φ : R₀ →+* R` as a sum over
`Fin a`. -/
theorem eval₂_eq_sum_fin {R₀ : Type*} [Semiring R₀] (φ : R₀ →+* R) {a : ℕ} {p : R₀[X]}
    (hp : p.degree < a) (x : R) :
    p.eval₂ φ x = ∑ k : Fin a, φ (p.coeff k.val) * x ^ k.val := by
  by_cases h0 : p = 0
  · simp [h0]
  · rw [eval₂_eq_sum_range' φ ((natDegree_lt_iff_degree_lt h0).mpr hp),
      ← Fin.sum_univ_eq_sum_range]

end Polynomial
