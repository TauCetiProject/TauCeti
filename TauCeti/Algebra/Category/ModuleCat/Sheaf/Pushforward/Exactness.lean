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

For a continuous and cocontinuous functor of sites, the pushforward of module sheaves
preserves finite colimits (`SheafOfModules.preservesFiniteColimits_pushforward`).
The proof uses the corresponding result for abelian sheaves and the forgetful functor
`SheafOfModules.toSheaf`.
-/

public section

open CategoryTheory Limits

namespace SheafOfModules

universe w a

/-- Pushforward along a continuous and cocontinuous functor of sites preserves finite
colimits of sheaves of modules. -/
instance preservesFiniteColimits_pushforward {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
    [F.IsContinuous J K] [F.IsCocontinuous J K]
    [HasSheafify J AddCommGrpCat.{a}] [J.WEqualsLocallyBijective AddCommGrpCat.{a}]
    [HasSheafify K AddCommGrpCat.{a}] [K.WEqualsLocallyBijective AddCommGrpCat.{a}]
    {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} J K).obj R) :
    PreservesFiniteColimits (pushforward.{a} φ) := by
  have : PreservesFiniteColimits (pushforward.{a} φ ⋙ toSheaf.{a} S) :=
    preservesFiniteColimits_of_natIso
      (Iso.refl (toSheaf.{a} R ⋙ F.sheafPushforwardContinuous AddCommGrpCat.{a} J K))
  exact preservesFiniteColimits_of_reflects_of_preserves _ (toSheaf.{a} S)

end SheafOfModules
