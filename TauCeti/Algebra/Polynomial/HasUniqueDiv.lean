/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic

/-!
# Polynomials over a ring with unique division

A polynomial is determined by its coefficients, and `n • p` has coefficients `n • p.coeff i`, so
unique division by positive integers passes from the coefficient semiring to `R[X]`.

## Main results

* `Polynomial.instHasUniqueDiv`: if `R` has unique division, so does `R[X]`.
-/

public section

namespace Polynomial

/-- Polynomials over a semiring with unique division by positive integers have unique division
by positive integers: `n • p = n • q` with `n ≠ 0` forces `p = q`. -/
instance instHasUniqueDiv {R : Type*} [Semiring R] [HasUniqueDiv R] : HasUniqueDiv R[X] :=
  Function.Injective.hasUniqueDiv (AddMonoidAlgebra.coeffAddEquiv : R[X] ≃+ _).toAddMonoidHom
    AddMonoidAlgebra.coeffAddEquiv.injective

end Polynomial
