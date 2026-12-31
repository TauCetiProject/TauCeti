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
* `CategoryTheory.Functor.evaluationLeftLinear`, `CategoryTheory.Functor.whiskeringLeftLeftLinear`:
  the evaluations `(evaluation J D).obj j` and the functors `(whiskeringLeft K J D).obj G` of
  restriction along `G : K ⥤ J` are left-linear, with identity lineators.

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

/-- Evaluation at an object of `J` is left-linear for the pointwise action, with identity
lineators. -/
instance evaluationLeftLinear (j : J) : ((evaluation J D).obj j).LeftLinear C where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

variable {C J D} in
/-- The lineator `μₗ` of the evaluation at `j` is the identity. -/
@[simp]
theorem evaluation_μₗ (j : J) (c : C) (F : J ⥤ D) : μₗ ((evaluation J D).obj j) c F = 𝟙 _ := (rfl)

variable {C J D} in
/-- The lineator `δₗ` of the evaluation at `j` is the identity. -/
@[simp]
theorem evaluation_δₗ (j : J) (c : C) (F : J ⥤ D) : δₗ ((evaluation J D).obj j) c F = 𝟙 _ := (rfl)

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

end CategoryTheory.Functor
