/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Involution
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor
public import TauCeti.CategoryTheory.Monoidal.InvolutionTwist

/-!
# The twist of the representations of `SL₂` by the central element `-1`

Let `R` be a commutative ring in which `2` is invertible. The central element `-1` of `SL₂` acts on
the representations by a monoidal involution of the identity functor
(`TauCeti.SpecialLinear.centralInvolution`). So it gives a twist of the associator
(`TauCeti.SpecialLinear.centralTwist`), which is multiplication by `-1` where `-1` acts by `-1` on
all three factors.
-/

public section

open CategoryTheory

namespace TauCeti.SpecialLinear

universe u

variable (R : Type u) [CommRing R] [Invertible (2 : R)]

/-- **The twist of the representations of `SL₂` by the central element `-1`**: the associator is
multiplied by `-1` where `-1` acts by `-1` on all three factors. -/
noncomputable abbrev centralTwist :
    AssociatorTwist (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)) :=
  .ofInvolution R (centralInvolution R).hom (centralInvolution_hom_comp_hom R)

end TauCeti.SpecialLinear
