/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Solid.Free
import TauCeti.Condensed.Solid.Reflection

/-!
# Free solid modules on finite disjoint unions

The functor `S ↦ R[S]^solid` from profinite sets to condensed `R`-modules preserves finite
coproducts, because `R[S]^solid` is the solidification of the free condensed module on `S`.
Consequently the functor of `R`-valued measures, which is isomorphic to it, preserves finite
coproducts as well.

## Main results

* `TauCeti.preservesFiniteCoproducts_profiniteSolid`: `Condensed.profiniteSolid R` preserves
  finite coproducts.
* `TauCeti.preservesFiniteCoproducts_locallyConstantIntDualFunctor`:
  `TauCeti.locallyConstantIntDualFunctor R` preserves finite coproducts.
-/

public section

universe u

open CategoryTheory Limits Condensed

namespace TauCeti

variable (R : Type (u + 1)) [Ring R]

/-- **Free solid modules on finite disjoint unions**: `S ↦ R[S]^solid` preserves finite
coproducts. -/
instance preservesFiniteCoproducts_profiniteSolid :
    PreservesFiniteCoproducts (profiniteSolid.{u} R) := by
  have : PreservesFiniteCoproducts profiniteToCondensed.{u} := by
    unfold profiniteToCondensed
    infer_instance
  have := (Condensed.freeForgetAdjunction R).isLeftAdjoint
  have := (CondensedMod.solidificationAdjunction R).isLeftAdjoint
  exact ⟨fun _ ↦ preservesColimitsOfShape_of_natIso
    (CondensedMod.profiniteFreeSolidificationIso R)⟩

/-- The measures on a finite disjoint union of profinite sets are the coproduct of the measures on
the pieces. -/
instance preservesFiniteCoproducts_locallyConstantIntDualFunctor :
    PreservesFiniteCoproducts (locallyConstantIntDualFunctor.{u} R) :=
  ⟨fun _ ↦ preservesColimitsOfShape_of_natIso
    (profiniteSolidIsoLocallyConstantIntDualFunctor R)⟩

end TauCeti
