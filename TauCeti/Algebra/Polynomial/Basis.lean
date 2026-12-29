/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Monomial bases of a polynomial ring

The coordinates of a polynomial in the monomial basis `Polynomial.basisMonomials` are its
coefficients (`Polynomial.basisMonomials_repr_apply`). This is the univariate counterpart of
`MvPolynomial.basisMonomials_repr_apply`.

For `n ≠ 0`, division with remainder of the exponents by `n` indexes the same basis by pairs: it
consists of the products `X ^ a * (X ^ n) ^ m` with `a < n` (`Polynomial.divModBasis`).
-/

public section

namespace Polynomial

/-- The coordinates of a polynomial in the monomial basis are its coefficients. -/
@[simp]
theorem basisMonomials_repr_apply {R : Type*} [Semiring R] (p : R[X]) (n : ℕ) :
    (basisMonomials R).repr p n = p.coeff n :=
  (rfl)

section DivMod

variable (R : Type*) [Semiring R] (n : ℕ) [NeZero n]

/-- The monomials `X ^ a * (X ^ n) ^ m` with `a < n`, as a basis of `R[X]` indexed by the pairs
`(a, m)`. -/
noncomputable def divModBasis : Module.Basis (Fin n × ℕ) R R[X] :=
  (basisMonomials R).reindex ((Nat.divModEquiv n).trans (Equiv.prodComm ℕ (Fin n)))

variable {R n}

@[simp]
theorem divModBasis_apply (i : Fin n × ℕ) :
    divModBasis R n i = X ^ (i.1 : ℕ) * (X ^ n) ^ i.2 := by
  simp [divModBasis, Nat.divModEquiv, ← X_pow_eq_monomial, ← pow_mul, ← pow_add, mul_comm, add_comm]

/-- The coordinate of a polynomial at `X ^ a * (X ^ n) ^ m` is its coefficient of degree
`a + n m`. -/
@[simp]
theorem divModBasis_repr_apply (p : R[X]) (i : Fin n × ℕ) :
    (divModBasis R n).repr p i = p.coeff (i.1 + n * i.2) := by
  simp [divModBasis, Nat.divModEquiv, mul_comm, add_comm]

end DivMod

end Polynomial
