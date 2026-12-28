/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import TauCeti.Algebra.OreExtension.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# The coefficient polynomial of an Ore polynomial

An Ore polynomial `∑ aₙ Xⁿ ∈ R[X; σ, δ]` and the ordinary polynomial `∑ aₙ Xⁿ ∈ R[X]` have the same
left coefficients. This file records the resulting `R`-linear equivalence
`TauCeti.OreExtension.toPolynomial` between the two. It is not multiplicative unless `σ` is the
identity and `δ = 0`: it identifies the underlying coefficient data only. It does commute with left
multiplication by constants and right multiplication by powers of the variable, which act on left
coefficients in the same way in both rings. It lets coefficientwise notions of ordinary
polynomials, such as degrees and Newton polygons, be read off Ore polynomials.

## Main definitions

* `TauCeti.OreExtension.toPolynomial`: the linear equivalence `R[X; σ, δ] ≃ₗ[R] R[X]` keeping the
  left coefficients.

## Main results

* `TauCeti.OreExtension.coeff_toPolynomial`: `toPolynomial` keeps every left coefficient.
* `TauCeti.OreExtension.toPolynomial_C_mul`, `TauCeti.OreExtension.toPolynomial_mul_X_pow`,
  `TauCeti.OreExtension.toPolynomial_mul_X`: it commutes with left multiplication by `C a` and
  right multiplication by `Xⁿ`.
* `TauCeti.OreExtension.natDegree_toPolynomial`, `TauCeti.OreExtension.leadingCoeff_toPolynomial`:
  it keeps the degree and the leading coefficient.
-/

public section

noncomputable section

namespace TauCeti.OreExtension

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- The ordinary polynomial with the same left coefficients as an Ore polynomial. This is an
`R`-linear equivalence, but not a ring homomorphism unless `σ` is the identity and `δ = 0`. -/
def toPolynomial : OreExtension σ δ ≃ₗ[R] Polynomial R :=
  leftCoeffLinearEquiv.trans (AddMonoidAlgebra.coeffLinearEquiv R).symm

/-- The coefficient polynomial has the same coefficients as the Ore polynomial. -/
@[simp]
theorem coeff_toPolynomial (p : OreExtension σ δ) (n : ℕ) :
    (toPolynomial p).coeff n = coeff p n := by
  simp [toPolynomial, coeff_def]

/-- The Ore polynomial with the same coefficients as a polynomial. -/
@[simp]
theorem coeff_toPolynomial_symm (f : Polynomial R) (n : ℕ) :
    coeff (toPolynomial.symm f : OreExtension σ δ) n = f.coeff n := by
  rw [← coeff_toPolynomial, LinearEquiv.apply_symm_apply]

/-- The coefficient polynomial of the Ore monomial `a Xⁿ` is the monomial `a Xⁿ`. -/
@[simp]
theorem toPolynomial_monomial (n : ℕ) (a : R) :
    toPolynomial (monomial n a : OreExtension σ δ) = Polynomial.monomial n a := by
  ext m
  simp [coeff_monomial, Polynomial.coeff_monomial, Finsupp.single_apply, eq_comm]

/-- The coefficient polynomial of a constant is that constant. -/
@[simp]
theorem toPolynomial_C (a : R) : toPolynomial (C a : OreExtension σ δ) = Polynomial.C a := by
  rw [← monomial_zero_left, toPolynomial_monomial, Polynomial.monomial_zero_left]

/-- The coefficient polynomial of the variable is the variable. -/
@[simp]
theorem toPolynomial_X : toPolynomial (X : OreExtension σ δ) = Polynomial.X := by
  rw [X_eq_monomial, toPolynomial_monomial, Polynomial.X]

/-- The coefficient polynomial of `1` is `1`. -/
@[simp]
theorem toPolynomial_one : toPolynomial (1 : OreExtension σ δ) = 1 := by
  rw [← C_one, toPolynomial_C, Polynomial.C_1]

/-- The coefficient polynomial of a power of the variable is that power of the variable. -/
@[simp]
theorem toPolynomial_X_pow (n : ℕ) :
    toPolynomial (X ^ n : OreExtension σ δ) = Polynomial.X ^ n := by
  rw [X_pow_eq_monomial, toPolynomial_monomial, Polynomial.monomial_one_right_eq_X_pow]

/-- Left multiplication by a constant scales the left coefficients, as it does for polynomials. -/
@[simp]
theorem toPolynomial_C_mul (a : R) (p : OreExtension σ δ) :
    toPolynomial (C a * p) = Polynomial.C a * toPolynomial p := by
  ext n
  rw [coeff_toPolynomial, coeff_C_mul, Polynomial.coeff_C_mul, coeff_toPolynomial]

/-- Right multiplication by `Xⁿ` shifts the left coefficients upward by `n`, as it does for
polynomials. -/
@[simp]
theorem toPolynomial_mul_X_pow (p : OreExtension σ δ) (n : ℕ) :
    toPolynomial (p * X ^ n) = toPolynomial p * Polynomial.X ^ n := by
  ext m
  simp only [coeff_toPolynomial, coeff_mul_X_pow', Polynomial.coeff_mul_X_pow']

/-- Right multiplication by `X` shifts the left coefficients upward by one, as it does for
polynomials. -/
@[simp]
theorem toPolynomial_mul_X (p : OreExtension σ δ) :
    toPolynomial (p * X) = toPolynomial p * Polynomial.X := by
  simpa only [pow_one] using toPolynomial_mul_X_pow p 1

/-- The coefficient polynomial has the same natural degree. -/
@[simp]
theorem natDegree_toPolynomial (p : OreExtension σ δ) :
    (toPolynomial p).natDegree = p.natDegree := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
    (natDegree_le_iff.mpr fun n hn ↦ ?_)
  · rw [coeff_toPolynomial]
    exact coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn)
  · rw [← coeff_toPolynomial]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hn

/-- The coefficient polynomial has the same leading coefficient. -/
@[simp]
theorem leadingCoeff_toPolynomial (p : OreExtension σ δ) :
    (toPolynomial p).leadingCoeff = p.leadingCoeff := by
  rw [Polynomial.leadingCoeff, natDegree_toPolynomial, coeff_toPolynomial, leadingCoeff_def]

end TauCeti.OreExtension
