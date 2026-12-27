/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.SkewPolynomial.Basic

/-!
# Coefficients of products of skew polynomials

Mathlib's `SkewPolynomial R` is the skew monoid algebra of `Multiplicative ℕ` over `R`, twisted by
an action `[MulSemiringAction (Multiplicative ℕ) R]`, and `SkewPolynomial.coeff p n` reads the
coefficient of `p` at `ofAdd n`. This file relates the two coefficient functions and computes the
coefficients of a product as a twisted convolution, the case of the monoid `Multiplicative ℕ` of
Mathlib's `SkewMonoidAlgebra.coeff_mul_antidiagonal_of_finset`.

## Main statements

* `SkewPolynomial.coeff_eq_skewMonoidAlgebra_coeff`: the coefficients of a skew polynomial are
  those of the underlying skew monoid algebra.
* `SkewPolynomial.coeff_mul`: the coefficient in degree `n` of `p * q` is
  `∑_{i + j = n} pᵢ (ofAdd i • q_j)`.
-/

public section

open Multiplicative

namespace SkewPolynomial

variable {R : Type*} [Semiring R]

/-- The coefficients of a skew polynomial are those of the underlying skew monoid algebra, read at
`ofAdd n`. This relates `SkewPolynomial.coeff` to `SkewMonoidAlgebra.coeff`, as
`SkewPolynomial.support_eq_skewMonoidAlgebra_support` does for the supports. -/
theorem coeff_eq_skewMonoidAlgebra_coeff (p : SkewPolynomial R) (n : ℕ) :
    p.coeff n = SkewMonoidAlgebra.coeff p (ofAdd n) := rfl

/-- The coefficients of a product of skew polynomials are given by the twisted convolution
`(p * q)ₙ = ∑_{i + j = n} pᵢ (ofAdd i • q_j)`. -/
theorem coeff_mul [MulSemiringAction (Multiplicative ℕ) R] (p q : SkewPolynomial R) (n : ℕ) :
    (p * q).coeff n =
      ∑ x ∈ Finset.antidiagonal n, p.coeff x.1 * (ofAdd x.1 • q.coeff x.2) := by
  rw [coeff_eq_skewMonoidAlgebra_coeff,
    SkewMonoidAlgebra.coeff_mul_antidiagonal_of_finset _ _ _
      ((Finset.antidiagonal n).map (Equiv.prodCongr ofAdd ofAdd).toEmbedding)
      (by simp [← ofAdd_add]),
    Finset.sum_map]
  simp [coeff_eq_skewMonoidAlgebra_coeff]

end SkewPolynomial
