/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-!
# Integrality of pullbacks along isomorphisms

The base change of an integral scheme along an isomorphism is integral, since the second
projection of the fibre product is then an isomorphism.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- The base change of an integral scheme along an isomorphism is integral. -/
instance isIntegral_pullback_of_isIso {S T X : Scheme.{u}} (g : T ⟶ S) (f : X ⟶ S)
    [IsIso g] [IsIntegral X] : IsIntegral (pullback g f) :=
  IsIntegral.of_isIso (X := X) (inv (pullback.snd g f))

end AlgebraicGeometry
