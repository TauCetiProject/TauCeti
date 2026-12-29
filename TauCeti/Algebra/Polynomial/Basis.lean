/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basis

/-!
# Coordinates in the monomial basis of a polynomial ring

The coordinates of a polynomial in the monomial basis `Polynomial.basisMonomials` are its
coefficients (`Polynomial.basisMonomials_repr_apply`). This is the univariate counterpart of
`MvPolynomial.basisMonomials_repr_apply`.
-/

public section

namespace Polynomial

/-- The coordinates of a polynomial in the monomial basis are its coefficients. -/
@[simp]
theorem basisMonomials_repr_apply {R : Type*} [Semiring R] (p : R[X]) (n : ℕ) :
    (basisMonomials R).repr p n = p.coeff n :=
  (rfl)

end Polynomial
