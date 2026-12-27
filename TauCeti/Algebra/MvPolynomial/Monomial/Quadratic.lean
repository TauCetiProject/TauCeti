/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Products of two variables as monomials

A product `Xᵢ Xⱼ` of two variables is the monomial with coefficient `1` and exponent `eᵢ + eⱼ`.
This is the form in which quadratic binomials `Xᵢ Xⱼ - Xₖ Xₗ` appear as the binomials
`X^u - X^v` of toric ideals and of the SAGBI criterion.

## Main results

* `MvPolynomial.X_mul_X_eq_monomial`: `Xᵢ Xⱼ = monomial (eᵢ + eⱼ) 1`.
* `MvPolynomial.setOf_X_mul_X_eq_image_monomial`: the products `Xᵢ Xⱼ` of the pairs `(i, j)`
  in a relation, for instance `i ≠ j`, as a set of monomials.
-/

public section

namespace MvPolynomial

/-- A product of two variables is the monomial with exponent `eᵢ + eⱼ`. -/
theorem X_mul_X_eq_monomial {σ R : Type*} [CommSemiring R] (i j : σ) :
    (X i * X j : MvPolynomial σ R) = monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

/-- For a relation `r` on the variables, for instance `i ≠ j`, the products `Xᵢ Xⱼ` with `r i j` are
the monomials with exponents `eᵢ + eⱼ`, where `r i j`. This is the form in which
`MvPolynomial.mem_ideal_span_monomial_image` applies to the ideal that they generate. -/
theorem setOf_X_mul_X_eq_image_monomial {σ R : Type*} [CommSemiring R] (r : σ → σ → Prop) :
    {p : MvPolynomial σ R | ∃ i j, r i j ∧ p = X i * X j} =
      (fun m ↦ monomial m 1) ''
        {m | ∃ i j, r i j ∧ m = Finsupp.single i 1 + Finsupp.single j 1} := by
  ext p
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨_, ⟨i, j, hij, rfl⟩, (X_mul_X_eq_monomial i j).symm⟩
  · rintro ⟨_, ⟨i, j, hij, rfl⟩, rfl⟩
    exact ⟨i, j, hij, (X_mul_X_eq_monomial i j).symm⟩

end MvPolynomial
