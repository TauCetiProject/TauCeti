/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import TauCeti.Algebra.Category.ModuleCat.FilteredColimits

/-!
# The universe lift of modules preserves filtered colimits

The universe lift `ModuleCat.uliftFunctor R : ModuleCat.{v} R ⥤ ModuleCat.{max v w} R` preserves
filtered colimits indexed in the universe `v` of its source
(`ModuleCat.uliftFunctor_preservesFilteredColimitsOfSize`). Followed by the forgetful functor it
is the forgetful functor followed by the universe lift of types (`ModuleCat.uliftFunctorForgetIso`),
which preserves colimits; the forgetful functor of modules preserves filtered colimits with no
constraint between the universes of the ring and of the modules
(`ModuleCat.forget_preservesFilteredColimits`), and it reflects them, as it reflects isomorphisms.
-/

public section

open CategoryTheory Limits

universe w v u

namespace ModuleCat

variable (R : Type u) [Ring R]

/-- The universe lift of modules preserves filtered colimits indexed in the universe of its
source. -/
instance uliftFunctor_preservesFilteredColimitsOfSize :
    PreservesFilteredColimitsOfSize.{v, v} (uliftFunctor.{w, v} R) where
  preserves_filtered_colimits J _ _ := by
    have : PreservesColimitsOfShape J (uliftFunctor.{w, v} R ⋙ forget _) :=
      preservesColimitsOfShape_of_natIso (uliftFunctorForgetIso.{w} R).symm
    have : PreservesFilteredColimitsOfSize.{v, v} (forget (ModuleCat.{max v w} R)) :=
      preservesFilteredColimitsOfSize_shrink.{v, max v w, v, max v w} _
    have : ReflectsColimitsOfShape J (forget (ModuleCat.{max v w} R)) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    exact preservesColimitsOfShape_of_reflects_of_preserves (uliftFunctor.{w, v} R) (forget _)

end ModuleCat
