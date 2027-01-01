/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Basic

/-!
# Natural transformations on objects with a group action

A functor `F : V ⥤ W` acts on objects with an action of a monoid `G` by `Functor.mapAction`.
`NatTrans.mapAction` is the action of a natural transformation `F ⟶ F'`. Mathlib's
`Functor.mapActionCongr` is the case of an isomorphism.
-/

public section

namespace CategoryTheory.NatTrans

variable {V W : Type*} [Category* V] [Category* W] {F F' F'' : V ⥤ W}

/-- The natural transformation that `F ⟶ F'` induces on objects with an action of `G`. -/
-- Exposed for the projection lemma of `simps`.
@[expose, simps]
def mapAction (α : F ⟶ F') (G : Type*) [Monoid G] : F.mapAction G ⟶ F'.mapAction G where
  app A :=
    { hom := α.app A.V
      comm g := α.naturality (A.ρ g).asHom }
  naturality _ _ f := Action.hom_ext _ _ (α.naturality f.hom)

@[simp]
lemma mapAction_id (G : Type*) [Monoid G] : mapAction (𝟙 F) G = 𝟙 (F.mapAction G) := by ext; simp

@[reassoc]
lemma mapAction_comp (α : F ⟶ F') (β : F' ⟶ F'') (G : Type*) [Monoid G] :
    mapAction (α ≫ β) G = mapAction α G ≫ mapAction β G := by ext; simp

end CategoryTheory.NatTrans
