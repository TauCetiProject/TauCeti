/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# The pointwise action on a functor category

Let a monoidal category `C` act on the left on a category `D`. Then `C` acts on `J ⥤ D` pointwise:
`(c ⊙ₗ F).obj j = c ⊙ₗ F.obj j`.

## Main declarations

* `CategoryTheory.Functor.functorCategoryMonoidalLeftAction`: the pointwise action;
* `CategoryTheory.Functor.whiskeringLeftLeftLinear`: restriction along a functor `G : K ⥤ J` is
  left-linear, with identity lineators;
* `CategoryTheory.Functor.whiskeringRightLeftLinear`: composition with a left-linear functor `H` is
  left-linear, with the lineators of `H` at every object of `J`. The same holds for lax and for
  oplax left-linear functors (`whiskeringRightLaxLeftLinear`, `whiskeringRightOplaxLeftLinear`).

The construction is the analogue for actions of Mathlib's pointwise monoidal structure on a functor
category (`CategoryTheory.Monoidal.functorCategoryMonoidal`).
-/

public section

namespace CategoryTheory.Functor

open MonoidalCategory MonoidalLeftAction LaxLeftLinear OplaxLeftLinear

variable {C : Type*} [Category* C] [MonoidalCategory C] {D : Type*} [Category* D]
  [MonoidalLeftAction C D] {J : Type*} [Category* J] {K : Type*} [Category* K]

/-- The data of the pointwise left action of `C` on `J ⥤ D`. -/
@[simps]
instance functorCategoryMonoidalLeftActionStruct : MonoidalLeftActionStruct C (J ⥤ D) where
  actionObj c F :=
    { obj j := c ⊙ₗ F.obj j
      map u := c ⊴ₗ F.map u }
  actionHomLeft f F :=
    { app j := f ⊵ₗ F.obj j
      naturality _ _ _ := action_exchange _ _ }
  actionHomRight c _ _ φ :=
    { app j := c ⊴ₗ φ.app j
      naturality _ _ _ := by rw [← actionHomRight_comp, φ.naturality, actionHomRight_comp] }
  actionHom f φ :=
    { app j := f ⊙ₗₘ φ.app j
      naturality _ _ _ := by simp [← id_actionHom, ← actionHom_comp] }
  actionAssocIso c c' F := NatIso.ofComponents (fun j ↦ αₗ c c' (F.obj j)) fun _ ↦ by simp
  actionUnitIso F := NatIso.ofComponents (fun j ↦ λₗ (F.obj j)) fun _ ↦ by simp

/-- A left action of `C` on `D` induces the pointwise left action of `C` on `J ⥤ D`. -/
instance functorCategoryMonoidalLeftAction : MonoidalLeftAction C (J ⥤ D) where
  actionHom_def _ _ := by ext; simp [actionHom_def]
  actionHom_comp _ _ _ _ := by ext; simp
  actionAssocIso_hom_naturality _ _ _ := by ext; simp [actionAssocIso_hom_naturality]
  whiskerRight_actionHomLeft _ _ _ := by ext; simp

variable (C J D)

/-- Restriction along a functor `G : K ⥤ J` is left-linear for the pointwise actions, with identity
lineators. -/
instance whiskeringLeftLeftLinear (G : K ⥤ J) : ((whiskeringLeft K J D).obj G).LeftLinear C where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

variable {C J D} in
/-- The lineator `μₗ` of restriction along `G` is the identity. -/
@[simp]
theorem whiskeringLeft_μₗ (G : K ⥤ J) (c : C) (F : J ⥤ D) :
    μₗ ((whiskeringLeft K J D).obj G) c F = 𝟙 _ :=
  (rfl)

variable {C J D} in
/-- The lineator `δₗ` of restriction along `G` is the identity. -/
@[simp]
theorem whiskeringLeft_δₗ (G : K ⥤ J) (c : C) (F : J ⥤ D) :
    δₗ ((whiskeringLeft K J D).obj G) c F = 𝟙 _ :=
  (rfl)

section WhiskeringRight

variable {C D} {D' : Type*} [Category* D'] [MonoidalLeftAction C D'] (H : D ⥤ D')

variable (C) in
/-- Composition with a lax left-linear functor `H` is lax left-linear for the pointwise actions. At
an object `j` its lineators are those of `H` at `F.obj j`. -/
instance whiskeringRightLaxLeftLinear [H.LaxLeftLinear C] :
    ((whiskeringRight J D D').obj H).LaxLeftLinear C where
  μₗ c F := { app j := μₗ H c (F.obj j) }

variable (C) in
/-- Composition with an oplax left-linear functor `H` is oplax left-linear for the pointwise
actions. At an object `j` its lineators are those of `H` at `F.obj j`. -/
instance whiskeringRightOplaxLeftLinear [H.OplaxLeftLinear C] :
    ((whiskeringRight J D D').obj H).OplaxLeftLinear C where
  δₗ c F := { app j := δₗ H c (F.obj j) }
  δₗ_unitality_inv F := by ext; simp

variable (C) in
/-- Composition with a left-linear functor `H` is left-linear for the pointwise actions. -/
instance whiskeringRightLeftLinear [H.LeftLinear C] :
    ((whiskeringRight J D D').obj H).LeftLinear C where
  μₗ_comp_δₗ c F := by ext j; exact LeftLinear.μₗ_comp_δₗ H c (F.obj j)
  δₗ_comp_μₗ c F := by ext j; exact LeftLinear.δₗ_comp_μₗ H c (F.obj j)

variable {J}

/-- The components of the lineator `μₗ` of composition with `H` are lineators of `H`. -/
@[simp]
theorem whiskeringRight_μₗ_app [H.LaxLeftLinear C] (c : C) (F : J ⥤ D) (j : J) :
    (μₗ ((whiskeringRight J D D').obj H) c F).app j = μₗ H c (F.obj j) :=
  (rfl)

/-- The components of the lineator `δₗ` of composition with `H` are lineators of `H`. -/
@[simp]
theorem whiskeringRight_δₗ_app [H.OplaxLeftLinear C] (c : C) (F : J ⥤ D) (j : J) :
    (δₗ ((whiskeringRight J D D').obj H) c F).app j = δₗ H c (F.obj j) :=
  (rfl)

end WhiskeringRight

end CategoryTheory.Functor
