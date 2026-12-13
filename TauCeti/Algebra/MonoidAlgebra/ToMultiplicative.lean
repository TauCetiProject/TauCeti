/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic

/-!
# Polynomial variables in the multiplicative monoid algebra

The polynomial ring `A[σ]` is the additive monoid algebra of the monomials `σ →₀ ℕ`, and Mathlib's
`AddMonoidAlgebra.toMultiplicativeAlgEquiv` reads it as the monoid algebra of
`Multiplicative (σ →₀ ℕ)`. Under this equivalence the variable `xᵢ` is the basis element at the
monomial `xᵢ` (`MvPolynomial.toMultiplicativeAlgEquiv_X`), and likewise for the variable of
`A[X]` (`Polynomial.toMultiplicativeAlgEquiv_X`).
-/

public section

namespace MvPolynomial

variable {R A σ : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Read in the monoid algebra of the monomials, the variable `xᵢ` is the basis element at the
monomial `xᵢ`. -/
@[simp]
theorem toMultiplicativeAlgEquiv_X (i : σ) :
    AddMonoidAlgebra.toMultiplicativeAlgEquiv R A (σ →₀ ℕ) (X i) =
      MonoidAlgebra.single (.ofAdd (Finsupp.single i 1)) 1 := by
  rw [X, ← single_eq_monomial, AddMonoidAlgebra.toMultiplicativeAlgEquiv_single]

end MvPolynomial

namespace Polynomial

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Read in the monoid algebra of the powers of one letter, the variable `X` is the basis element
at the letter. -/
@[simp]
theorem toMultiplicativeAlgEquiv_X :
    AddMonoidAlgebra.toMultiplicativeAlgEquiv R A ℕ (X : A[X]) =
      MonoidAlgebra.single (.ofAdd 1) 1 := by
  rw [X, ← single_eq_monomial, AddMonoidAlgebra.toMultiplicativeAlgEquiv_single]

end Polynomial
