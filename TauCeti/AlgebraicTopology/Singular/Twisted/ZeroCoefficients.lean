/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.Relative
import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients

/-!
# Homology with coefficients in a local system with zero fibres

A local coefficient system `L` on a space `X` whose fibres are all zero is a zero object. Twisted
chains are additive in the coefficients, so the twisted chain complex of `L` is zero, and so is
its quotient by the twisted chains of a subspace. Hence the absolute and the relative twisted
homology of `L` vanish.

## Main results

* `TauCeti.LocalCoefficientSystem.isZero_twistedHomology_of_forall_isZero`: `Hₙ(X; L) = 0` when
  the fibres of `L` are zero.
* `TopPair.isZero_twistedHomology_of_forall_isZero`: `Hₙ(X, A; L) = 0` when the fibres of `L` are
  zero.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H.
-/

public section

open CategoryTheory Limits

universe u v w

variable {R : Type u} [Ring R]

/-- **The homology of a space with coefficients in a local system with zero fibres vanishes.** -/
theorem TauCeti.LocalCoefficientSystem.isZero_twistedHomology_of_forall_isZero {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (hL : ∀ x, IsZero (L.obj x)) (n : ℕ) :
    IsZero (L.twistedHomology n) :=
  (twistedChainComplexFunctor.{u, v, w} R X ⋙
    HomologicalComplex.homologyFunctor _ _ n).map_isZero (Functor.isZero L hL)

/-- **The relative homology of a pair with coefficients in a local system with zero fibres
vanishes.** -/
theorem TopPair.isZero_twistedHomology_of_forall_isZero (P : TopPair.{v})
    (L : TauCeti.LocalCoefficientSystem.{u, v, max v w} R P.fst) (hL : ∀ x, IsZero (L.obj x))
    (n : ℕ) : IsZero (P.twistedHomology L n) :=
  (HomologicalComplex.homologyFunctor _ _ n).map_isZero
    (IsZero.of_epi (P.twistedChainComplexπ L)
      ((TauCeti.LocalCoefficientSystem.twistedChainComplexFunctor.{u, v, w} R P.fst).map_isZero
        (Functor.isZero L hL)))
