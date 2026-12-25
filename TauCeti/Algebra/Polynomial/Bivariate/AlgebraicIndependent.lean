/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Algebraic independence of the indeterminates of `R[X][Y]`

The two indeterminates of the bivariate polynomial ring `R[X][Y]` are algebraically independent over
`R`. This is `MvPolynomial.algebraicIndependent_X` for two variables, transported along
`Polynomial.Bivariate.equivMvPolynomial`.

## Main results

* `Polynomial.Bivariate.algebraicIndependent_C_X_X`: `X` and `Y` are algebraically independent
  over `R` in `R[X][Y]`.
-/

public section

open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

/-- The indeterminates `X` and `Y` of `R[X][Y]` are algebraically independent over `R`. As elements
of `R[X][Y]` they are `C X` and the outer `X`. -/
theorem algebraicIndependent_C_X_X (R : Type*) [CommRing R] :
    AlgebraicIndependent R ![(C X : R[X][Y]), X] := by
  convert (MvPolynomial.algebraicIndependent_X (Fin 2) R).map'
    (f := ((equivMvPolynomial R).symm : MvPolynomial (Fin 2) R →ₐ[R] R[X][Y]))
    (equivMvPolynomial R).symm.injective using 1
  ext i : 1
  fin_cases i <;> simp

end Polynomial.Bivariate
