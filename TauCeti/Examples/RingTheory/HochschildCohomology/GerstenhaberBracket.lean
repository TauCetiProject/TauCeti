/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivation
public import TauCeti.RingTheory.HochschildCohomology.CupProduct.Derivations
public import TauCeti.RingTheory.HochschildCohomology.GerstenhaberBracket

/-!
# The Gerstenhaber bracket in low degrees

The bracket of the derivations `∂` and `X ∂` of `R[X]`, as Hochschild cochains of degree one, is `∂`
(`TauCeti.Examples.GerstenhaberBracket.bracket_derivative_X_mul_derivative`).
-/

public section

open Polynomial

namespace TauCeti.Examples.GerstenhaberBracket

variable (R : Type*) [CommRing R]

/-- The derivations `∂` and `X ∂` of `R[X]` have bracket `∂`, on Hochschild cochains. -/
theorem bracket_derivative_X_mul_derivative :
    (cupDerivations ![(derivative' : Derivation R R[X] R[X])]).gerstenhaberBracket
        (cupDerivations ![(X : R[X]) • (derivative' : Derivation R R[X] R[X])]) rfl =
      cupDerivations ![derivative'] := by
  ext1 a
  simp [cupDerivations_apply]

end TauCeti.Examples.GerstenhaberBracket
