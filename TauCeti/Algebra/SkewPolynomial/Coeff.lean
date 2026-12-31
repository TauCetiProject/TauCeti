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
coefficient of `p` at `ofAdd n`. In the skew polynomial ring with `X * a = φ a * X`, multiplying
`f = ∑ aₙ Xⁿ` by a constant `a` on the left gives `∑ a aₙ Xⁿ`, multiplying it by `a` on the right
gives `∑ aₙ φⁿ(a) Xⁿ`, and multiplying two skew polynomials gives the twisted convolution
`∑_{i + j = n} pᵢ (ofAdd i • q_j)`.

## Main statements

* `SkewPolynomial.coeff_eq_skewMonoidAlgebra_coeff`: the coefficients of a skew polynomial are
  those of the underlying skew monoid algebra.
* `SkewPolynomial.coeff_C_mul`: the coefficients of `a f`.
* `SkewPolynomial.coeff_mul_C`: the coefficients of `f a`.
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
`(p * q)ₙ = ∑_{i + j = n} pᵢ (ofAdd i • q_j)`. The formula only needs the action to preserve
zero. -/
theorem coeff_mul [SMulZeroClass (Multiplicative ℕ) R] (p q : SkewPolynomial R) (n : ℕ) :
    (p * q).coeff n =
      ∑ x ∈ Finset.antidiagonal n, p.coeff x.1 * (ofAdd x.1 • q.coeff x.2) := by
  rw [coeff_eq_skewMonoidAlgebra_coeff,
    SkewMonoidAlgebra.coeff_mul_antidiagonal_of_finset _ _ _
      ((Finset.antidiagonal n).map (Equiv.prodCongr ofAdd ofAdd).toEmbedding)
      (by simp [← ofAdd_add]),
    Finset.sum_map]
  simp [coeff_eq_skewMonoidAlgebra_coeff]

section

variable [MulSemiringAction (Multiplicative ℕ) R]

/-- The coefficients of `a f` are the products `a aₙ`. -/
@[simp]
theorem coeff_C_mul (a : R) (f : SkewPolynomial R) (n : ℕ) :
    (C a * f).coeff n = a * f.coeff n :=
  SkewMonoidAlgebra.coeff_single_one_mul f a (.ofAdd n)

/-- The coefficients of `f a` are the products `aₙ φⁿ(a)`, for `φ` the twist. -/
@[simp]
theorem coeff_mul_C (f : SkewPolynomial R) (a : R) (n : ℕ) :
    (f * C a).coeff n = f.coeff n * φ^[n] a := by
  rw [φ_iterate_apply]
  exact SkewMonoidAlgebra.coeff_mul_single_one f a (.ofAdd n)

end

end SkewPolynomial
