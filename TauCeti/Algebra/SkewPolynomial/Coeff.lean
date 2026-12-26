/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.SkewPolynomial.Basic

/-!
# Coefficients of products of skew polynomials with constants

In the skew polynomial ring with `X * a = φ a * X`, multiplying `f = ∑ aₙ Xⁿ` by a constant `a` on
the left gives `∑ a aₙ Xⁿ`, and multiplying it by `a` on the right gives `∑ aₙ φⁿ(a) Xⁿ`. These are
the formulas needed to decide which constants commute with `f`.

## Main statements

* `SkewPolynomial.coeff_C_mul`: the coefficients of `a f`.
* `SkewPolynomial.coeff_mul_C`: the coefficients of `f a`.
-/

public section

namespace SkewPolynomial

variable {R : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℕ) R]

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

end SkewPolynomial
