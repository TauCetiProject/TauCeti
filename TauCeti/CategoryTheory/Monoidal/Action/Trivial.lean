/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.TensorAction.Basic

/-!
# The trivial action of a monoidal category

Every monoidal category `S` acts on any category `C` by the identity functor.
Use `open scoped TauCeti.TrivialAction` to select `monoidalLeftAction`.
When `C` is monoidal, `tensorAction` makes this an action by monoidal functors.
-/

public section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor

namespace TrivialAction

variable (S C : Type*) [Category* S] [MonoidalCategory S] [Category* C]

-- The body is exposed: users of the action need that `s ⊙ₗ X` is `X` by definition.
/-- The **trivial action** of a monoidal category `S` on a category `C`: `s ⊙ₗ X = X`. -/
@[instance_reducible, expose]
def monoidalLeftAction : MonoidalLeftAction S C where
  actionObj _ X := X
  actionHomLeft _ X := 𝟙 X
  actionHomRight _ _ _ f := f
  actionHom _ g := g
  actionAssocIso _ _ X := Iso.refl X
  actionUnitIso X := Iso.refl X

attribute [scoped instance] monoidalLeftAction

variable {S C}

@[simp]
theorem actionObj_eq (s : S) (X : C) : s ⊙ₗ X = X := rfl

@[simp]
theorem actionHomRight_eq (s : S) {X Y : C} (f : X ⟶ Y) : s ⊴ₗ f = f := rfl

@[simp]
theorem actionHomLeft_eq {s t : S} (f : s ⟶ t) (X : C) : f ⊵ₗ X = 𝟙 X := rfl

@[simp]
theorem actionHom_eq {s t : S} (f : s ⟶ t) {X Y : C} (g : X ⟶ Y) : f ⊙ₗₘ g = g := rfl

@[simp]
theorem actionAssocIso_eq (s t : S) (X : C) : αₗ s t X = Iso.refl X := rfl

@[simp]
theorem actionUnitIso_eq (X : C) : (λₗ X : 𝟙_ S ⊙ₗ X ≅ X) = Iso.refl X := rfl

variable [MonoidalCategory C]

/-- The functors of the trivial action are monoidal: each of them is the identity functor. -/
instance monoidalActionLeft (s : S) : (actionLeft C s).Monoidal :=
  inferInstanceAs (𝟭 C).Monoidal

/-- The trivial action is an action by monoidal functors. -/
instance tensorAction : TensorAction S C where
  monoidal := monoidalActionLeft
  isMonoidal_map _ := inferInstanceAs (NatTrans.IsMonoidal (𝟙 (𝟭 C)))
  isMonoidal_assoc s t := by
    have h : (actionLeftTensorIso C s t).hom = (𝟭 C).leftUnitor.inv := by
      ext X
      -- Both components are identity morphisms for the trivial action.
      rw [actionLeftTensorIso_hom_app]
      rfl
    rw [h]
    exact inferInstanceAs (NatTrans.IsMonoidal (𝟭 C).leftUnitor.inv)

-- Each comparison below reduces to the identity functor comparison after the projection.
/-- The unit comparison of the trivial action is the identity. -/
@[simp]
theorem actionTensorUnitIso_hom (s : S) : (TensorAction.actionTensorUnitIso C s).hom =
    𝟙 (𝟙_ C) := by
  rw [TensorAction.actionTensorUnitIso_hom]
  rfl

/-- The inverse unit comparison of the trivial action is the identity. -/
@[simp]
theorem actionTensorUnitIso_inv (s : S) : (TensorAction.actionTensorUnitIso C s).inv =
    𝟙 (𝟙_ C) := by
  rw [TensorAction.actionTensorUnitIso_inv]
  rfl

/-- The tensor comparison of the trivial action is the identity. -/
@[simp]
theorem actionTensorObjIso_hom (s : S) (X Y : C) :
    (TensorAction.actionTensorObjIso s X Y).hom = 𝟙 (X ⊗ Y) := by
  rw [TensorAction.actionTensorObjIso_hom]
  rfl

/-- The inverse tensor comparison of the trivial action is the identity. -/
@[simp]
theorem actionTensorObjIso_inv (s : S) (X Y : C) :
    (TensorAction.actionTensorObjIso s X Y).inv = 𝟙 (X ⊗ Y) := by
  rw [TensorAction.actionTensorObjIso_inv]
  rfl

end TrivialAction

end TauCeti
