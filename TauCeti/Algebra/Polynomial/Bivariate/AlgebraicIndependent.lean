/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import TauCeti.Data.Fin.VecNotation

/-!
# Algebraic independence of the indeterminates of `R[X][Y]`

The two indeterminates of the bivariate polynomial ring `R[X][Y]` are algebraically independent over
`R`. This is `MvPolynomial.algebraicIndependent_X` for two variables, transported along
`Polynomial.Bivariate.equivMvPolynomial`.

## Main results

* `Polynomial.Bivariate.algebraicIndependent_C_X_X`: `X` and `Y` are algebraically independent
  over `R` in `R[X][Y]`.
* `Transcendental.algebraicIndependent_X_C`: substituting a transcendental constant for one
  indeterminate preserves algebraic independence.

The second proof is adapted from `POLY/Composition/DicksonFactor.lean` in B. Braams,
`lean-POLY`, <https://github.com/bjbraams/lean-POLY>.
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

open Polynomial

/-- If `w` is transcendental over `K`, then `X` and `C w` are algebraically independent over `K`
in `E[X]`. -/
theorem Transcendental.algebraicIndependent_X_C {K E : Type*} [CommRing K] [CommRing E]
    [Algebra K E] {w : E} (hw : Transcendental K w) :
    AlgebraicIndependent K ![(X : E[X]), C w] := by
  have h := (Bivariate.algebraicIndependent_C_X_X K).map'
    (f := Polynomial.mapAlgHom (Polynomial.aeval w : K[X] →ₐ[K] E))
    (by
      rw [Polynomial.coe_mapAlgHom]
      exact Polynomial.map_injective _ (transcendental_iff_injective.mp hw))
  simpa only [Matrix.comp_vec2, Matrix.cons_cons_comp_swap_zero_one, Polynomial.coe_mapAlgHom,
    map_C, map_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X] using
    h.comp (Equiv.swap 0 1) (Equiv.swap 0 1).injective
