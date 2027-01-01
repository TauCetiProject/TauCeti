/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.CategoryTheory.Sites.Continuous
import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# Exactness of direct images of sheaves of modules

Let `G : D ⥤ C` be a continuous functor of sites and `φ : S ⟶ G_* R` a morphism of sheaves of rings.
The direct image `SheafOfModules.pushforward φ` preserves finite limits. If `G` is also
cocontinuous, it preserves finite colimits, so it is exact. Restriction to a slice site and
restriction along a map are exact. Both statements hold because direct images commute with
forgetting the module structures, which preserves and reflects finite limits and colimits.

## References

* The Stacks Project, Modules on Sites, Section 18.19 (tag 03DH), restriction to slice sites.
-/

public section

open CategoryTheory Limits

universe v u₁ v₁ u₂ v₂ w

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {G : D ⥤ C} [G.IsContinuous K J]
  {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}}
  (φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{w} K J).obj R)

/-- The direct image of sheaves of modules commutes with forgetting the module structures. -/
lemma pushforward_comp_toSheaf :
    pushforward.{v} φ ⋙ toSheaf.{v} S =
      toSheaf.{v} R ⋙ G.sheafPushforwardContinuous AddCommGrpCat.{v} K J :=
  rfl

/-- The direct image of sheaves of modules preserves finite limits. -/
instance preservesFiniteLimits_pushforward : PreservesFiniteLimits (pushforward.{v} φ) := by
  have : PreservesFiniteLimits (pushforward.{v} φ ⋙ toSheaf.{v} S) := by
    rw [pushforward_comp_toSheaf]
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves (pushforward.{v} φ) (toSheaf.{v} S)

/-- Restriction to a slice site preserves finite limits. -/
instance preservesFiniteLimits_overFunctor (U : C) : PreservesFiniteLimits (overFunctor.{v} R U) :=
  inferInstanceAs (PreservesFiniteLimits (pushforward.{v} (F := Over.forget U) (𝟙 (R.over U))))

/-- Restriction along a map of site objects preserves finite limits. -/
instance preservesFiniteLimits_overMap {X Y : C} (f : X ⟶ Y) :
    PreservesFiniteLimits (overMap.{v} R f) :=
  inferInstanceAs (PreservesFiniteLimits (pushforward.{v} (F := Over.map f)
    (Sheaf.pushforwardOverMapIso R f).inv))

variable [HasWeakSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- If `G` is also cocontinuous, the direct image of sheaves of modules preserves finite colimits,
hence is exact. -/
instance preservesFiniteColimits_pushforward [G.IsCocontinuous K J]
    [HasWeakSheafify K AddCommGrpCat.{v}] [K.WEqualsLocallyBijective AddCommGrpCat.{v}] :
    PreservesFiniteColimits (pushforward.{v} φ) := by
  have := hasSheafify_of_hasWeakSheafify J AddCommGrpCat.{v}
  have := hasSheafify_of_hasWeakSheafify K AddCommGrpCat.{v}
  have : PreservesFiniteColimits (pushforward.{v} φ ⋙ toSheaf.{v} S) := by
    rw [pushforward_comp_toSheaf]
    infer_instance
  exact preservesFiniteColimits_of_reflects_of_preserves (pushforward.{v} φ) (toSheaf.{v} S)

/-- Restriction to a slice site preserves finite colimits. -/
instance preservesFiniteColimits_overFunctor (U : C) [HasWeakSheafify (J.over U) AddCommGrpCat.{v}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{v}] :
    PreservesFiniteColimits (overFunctor.{v} R U) :=
  inferInstanceAs (PreservesFiniteColimits (pushforward.{v} (F := Over.forget U) (𝟙 (R.over U))))

end SheafOfModules

namespace CategoryTheory.Sheaf

open SheafOfModules

/-- Restriction along a map of site objects preserves finite colimits by cocontinuity. -/
instance preservesFiniteColimits_overMap {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w}) {X Y : C} (i : X ⟶ Y)
    [HasWeakSheafify (J.over X) AddCommGrpCat.{v}]
    [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}]
    [HasWeakSheafify (J.over Y) AddCommGrpCat.{v}]
    [(J.over Y).WEqualsLocallyBijective AddCommGrpCat.{v}] :
    PreservesFiniteColimits (overMap.{v} R i) :=
  inferInstanceAs (PreservesFiniteColimits (SheafOfModules.pushforward.{v} (F := Over.map i)
    (Sheaf.pushforwardOverMapIso R i).inv))

end CategoryTheory.Sheaf
