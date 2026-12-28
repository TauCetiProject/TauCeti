/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.CategoryTheory.Sites.Continuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-!
# Finite colimits of pushforwards of module sheaves

For a continuous functor of sites, preservation of finite colimits by the pushforward
of abelian sheaves implies the same property for module sheaves
(`SheafOfModules.preservesFiniteColimits_pushforward`).

In particular, restriction to a slice `SheafOfModules.overFunctor R U` preserves finite
colimits (`SheafOfModules.preservesFiniteColimits_overFunctor`). Since restriction also
preserves finite limits, it is exact and induces a functor on derived categories.
-/

public section

open CategoryTheory Limits

namespace SheafOfModules

universe w a

/-- Pushforward preserves finite colimits of module sheaves if the corresponding
pushforward on abelian sheaves preserves them. -/
instance preservesFiniteColimits_pushforward {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
    [F.IsContinuous J K]
    [HasSheafify J AddCommGrpCat.{a}] [J.WEqualsLocallyBijective AddCommGrpCat.{a}]
    [HasSheafify K AddCommGrpCat.{a}] [K.WEqualsLocallyBijective AddCommGrpCat.{a}]
    [PreservesFiniteColimits (F.sheafPushforwardContinuous AddCommGrpCat.{a} J K)]
    {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} J K).obj R) :
    PreservesFiniteColimits (pushforward.{a} φ) := by
  have : PreservesFiniteColimits (pushforward.{a} φ ⋙ toSheaf.{a} S) :=
    preservesFiniteColimits_of_natIso
      (Iso.refl (toSheaf.{a} R ⋙ F.sheafPushforwardContinuous AddCommGrpCat.{a} J K))
  exact preservesFiniteColimits_of_reflects_of_preserves _ (toSheaf.{a} S)

/-- Restriction to a slice preserves finite colimits of module sheaves. -/
instance preservesFiniteColimits_overFunctor {C : Type*} [Category* C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w}) (U : C)
    [HasSheafify J AddCommGrpCat.{a}] [J.WEqualsLocallyBijective AddCommGrpCat.{a}]
    [HasSheafify (J.over U) AddCommGrpCat.{a}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{a}] :
    PreservesFiniteColimits (overFunctor.{a} R U) :=
  inferInstanceAs (PreservesFiniteColimits (pushforward.{a} (F := Over.forget U) (𝟙 (R.over U))))

end SheafOfModules
