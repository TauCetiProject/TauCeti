/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Forgetting module structures and restriction of sheaves along a functor

For a ring `R`, the underlying abelian sheaf of a sheaf of `R`-modules is obtained by applying
`forget₂ (ModuleCat R) AddCommGrpCat` sectionwise. This commutes with the restriction `u_*` of
sheaves along a continuous functor `u` of sites, for instance with the direct image along a
continuous map. So a morphism `G ⟶ u_* F` of sheaves of `R`-modules has an underlying morphism of
abelian sheaves of the same form.

## Main declarations

* `CategoryTheory.Functor.forgetPushforwardMap`: the underlying morphism of abelian sheaves of a
  morphism `G ⟶ u_* F` of sheaves of `R`-modules. It is compatible with morphisms of `F`
  (`CategoryTheory.Functor.forgetPushforwardMap_comp_map`).

## References

* The Stacks project, [Tag 0094](https://stacks.math.columbia.edu/tag/0094).
-/

public section

open CategoryTheory

universe t w v v' u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v'} D] {K : GrothendieckTopology D} {R : Type w} [Ring R]
  [J.HasSheafCompose (forget₂ (ModuleCat.{t} R) AddCommGrpCat.{t})]
  [K.HasSheafCompose (forget₂ (ModuleCat.{t} R) AddCommGrpCat.{t})]
  (u : C ⥤ D) [u.IsContinuous J K]
  {G : Sheaf J (ModuleCat.{t} R)} {F F' : Sheaf K (ModuleCat.{t} R)}

/-- The morphism of underlying abelian sheaves of a morphism `φ : G ⟶ u_* F` of sheaves of
`R`-modules. Restriction along `u` commutes with forgetting the module structures by definition. -/
abbrev forgetPushforwardMap
    (φ : G ⟶ (u.sheafPushforwardContinuous (ModuleCat.{t} R) J K).obj F) :
    (sheafCompose J (forget₂ (ModuleCat.{t} R) AddCommGrpCat.{t})).obj G ⟶
      (u.sheafPushforwardContinuous AddCommGrpCat.{t} J K).obj
        ((sheafCompose K (forget₂ (ModuleCat.{t} R) AddCommGrpCat.{t})).obj F) :=
  (sheafCompose J (forget₂ (ModuleCat.{t} R) AddCommGrpCat.{t})).map φ

/-- Forgetting the module structures is compatible with composition on the right. -/
lemma forgetPushforwardMap_comp_map
    (φ : G ⟶ (u.sheafPushforwardContinuous (ModuleCat.{t} R) J K).obj F) (β : F ⟶ F') :
    u.forgetPushforwardMap (φ ≫ (u.sheafPushforwardContinuous (ModuleCat.{t} R) J K).map β) =
      u.forgetPushforwardMap φ ≫ (u.sheafPushforwardContinuous AddCommGrpCat.{t} J K).map
        ((sheafCompose K (forget₂ (ModuleCat.{t} R) AddCommGrpCat.{t})).map β) :=
  Functor.map_comp _ _ _

end CategoryTheory.Functor
