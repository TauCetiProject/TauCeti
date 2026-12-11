/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Inductions

/-!
# Evaluating `divX` in a noncommutative algebra

For a polynomial `p` over a commutative semiring `R` and an element `y` of an `R`-algebra `A`,
which need not be commutative, `p(y)` is `y * (divX p)(y) + p(0)` and also
`(divX p)(y) * y + p(0)`. The commutative versions of these identities, for `eval₂`, are in
`TauCeti.Algebra.Polynomial.DivX`.

## Main results

* `Polynomial.aeval_eq_mul_aeval_divX_add`: `p(y) = y * (divX p)(y) + p(0)`.
* `Polynomial.aeval_eq_aeval_divX_mul_add`: `p(y) = (divX p)(y) * y + p(0)`.
-/

public section

namespace Polynomial

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Evaluating `p` at `y` gives `y` times the value of `p.divX` plus the constant term. -/
theorem aeval_eq_mul_aeval_divX_add (p : R[X]) (y : A) :
    aeval y p = y * aeval y p.divX + algebraMap R A (p.coeff 0) := by
  conv_lhs => rw [← p.X_mul_divX_add]
  simp only [map_add, map_mul, aeval_X, aeval_C]

/-- Evaluating `p` at `y` gives the value of `p.divX` times `y` plus the constant term. -/
theorem aeval_eq_aeval_divX_mul_add (p : R[X]) (y : A) :
    aeval y p = aeval y p.divX * y + algebraMap R A (p.coeff 0) := by
  conv_lhs => rw [← p.divX_mul_X_add]
  simp only [map_add, map_mul, aeval_X, aeval_C]

end Polynomial
