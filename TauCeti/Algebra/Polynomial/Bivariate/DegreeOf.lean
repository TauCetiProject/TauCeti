/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Bivariate
import TauCeti.Algebra.MvPolynomial.Fin.Two

/-!
# Coefficients and degree of a two-variable polynomial read in one variable

Mathlib's `Polynomial.Bivariate.equivMvPolynomial` identifies `R[X₀, X₁]` with `R[X₀][X₁]`. This
file matches coefficients under this identification, and shows that the degree of `φ ∈ R[X₀, X₁]` as
a polynomial in `X₁` over `R[X₀]` is its degree `MvPolynomial.degreeOf 1 φ` in the variable `X₁`.

## Main results

* `Polynomial.Bivariate.coeff_coeff_equivMvPolynomial_symm`: the coefficient of `X₀ ^ i` in the
  coefficient of `X₁ ^ j` is the coefficient of `X₀ ^ i X₁ ^ j`.
* `Polynomial.Bivariate.natDegree_equivMvPolynomial_symm_eq_degreeOf`: the degree over `R[X₀]` is
  the degree in the variable `X₁`.
-/

public section

namespace Polynomial.Bivariate

variable {R : Type*} [CommSemiring R]

/-- The coefficient of `X₁ ^ j` in `φ ∈ R[X₀, X₁]`, read as a polynomial in `X₁` over `R[X₀]`, has
as its coefficients the coefficients of the monomials `X₀ ^ i X₁ ^ j` in `φ`. -/
theorem coeff_coeff_equivMvPolynomial_symm (φ : MvPolynomial (Fin 2) R) (i j : ℕ) :
    (((equivMvPolynomial R).symm φ).coeff j).coeff i =
      φ.coeff (Finsupp.single 0 i + Finsupp.single 1 j) := by
  classical
  induction φ using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial s c =>
    have hs : Finsupp.single 0 i + Finsupp.single 1 j = s ↔ j = s 1 ∧ i = s 0 := by
      simp [Finsupp.ext_iff, Fin.forall_fin_two, and_comm]
    rw [equivMvPolynomial_symm_monomial, coeff_C_mul_X_pow, MvPolynomial.coeff_monomial,
      if_congr hs rfl rfl, ite_and]
    split_ifs with hj hi <;> simp [*]

/-- The degree of `φ ∈ R[X₀, X₁]`, read as a polynomial in `X₁` over `R[X₀]`, is its degree in the
variable `X₁`. -/
theorem natDegree_equivMvPolynomial_symm_eq_degreeOf (φ : MvPolynomial (Fin 2) R) :
    ((equivMvPolynomial R).symm φ).natDegree = φ.degreeOf 1 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
    (MvPolynomial.degreeOf_le_iff.mpr fun s hs ↦ ?_)
  · ext i
    rw [coeff_coeff_equivMvPolynomial_symm, coeff_zero, ← MvPolynomial.notMem_support_iff]
    exact fun h ↦ hn.not_ge (by simpa using MvPolynomial.monomial_le_degreeOf 1 h)
  · have h : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
      ext i; fin_cases i <;> simp
    refine le_natDegree_of_ne_zero fun h0 ↦ MvPolynomial.mem_support_iff.mp hs ?_
    rw [h, ← coeff_coeff_equivMvPolynomial_symm, h0, coeff_zero]

end Polynomial.Bivariate
