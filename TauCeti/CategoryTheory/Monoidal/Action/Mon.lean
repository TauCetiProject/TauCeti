/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Mon
public import TauCeti.CategoryTheory.Monoidal.Action.TensorAction.Basic

/-!
# The action on monoid objects

Let a monoidal category `S` act on a monoidal category `C` by monoidal functors. A monoidal functor
sends monoid objects to monoid objects, so `S` acts on the category `Mon C` of monoid objects of
`C`: an object `s` sends a monoid object `A` to `s ⊙ₗ A`. The multiplication is the composite
`(s ⊙ₗ A) ⊗ (s ⊙ₗ A) ≅ s ⊙ₗ (A ⊗ A) ⟶ s ⊙ₗ A`. The forgetful functor from `Mon C` to `C` commutes
with the two actions.

## Main definitions

* `TauCeti.TensorAction.instMonoidalLeftActionMon`: the action of `S` on `Mon C`.
* `TauCeti.TensorAction.instLeftLinearMonForget`: the forgetful functor `Mon C ⥤ C` commutes with
  the actions of `S`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), Definition 2.7.1.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor MonObj

namespace TauCeti.TensorAction

variable {S C : Type*} [Category* S] [MonoidalCategory S] [Category* C] [MonoidalCategory C]
  [MonoidalLeftAction S C] [TensorAction S C]

/-- The associator of the action is a morphism of monoid objects, if the action functors transport
the monoid structure. -/
instance isMonHom_actionAssocIso_hom (s t : S) (A : Mon C) :
    IsMonHom (M := ((actionLeft C (s ⊗ t)).mapMon.obj A).X)
      (N := ((actionLeft C s).mapMon.obj ((actionLeft C t).mapMon.obj A)).X)
      (αₗ s t A.X).hom := by
  have h : (actionLeftTensorIso C s t).hom.app A.X ≫ 𝟙 _ = (αₗ s t A.X).hom := by
    rw [Category.comp_id, actionLeftTensorIso_hom_app]
  rw [← h]
  exact ((mapMonNatIso (actionLeftTensorIso C s t) ≪≫ mapMonCompIso).app A).hom.isMonHom_hom

/-- The unitor of the action is a morphism of monoid objects, if the action functors transport the
monoid structure. -/
instance _root_.CategoryTheory.Mon.isMonHom_actionUnitIso_hom (A : Mon C) :
    IsMonHom (M := ((actionLeft C (𝟙_ S)).mapMon.obj A).X) (N := A.X) (λₗ[S] A.X).hom := by
  rw [← Category.comp_id (λₗ[S] A.X).hom]
  exact ((mapMonNatIso (actionUnitNatIso S C) ≪≫ mapMonIdIso).app A).hom.isMonHom_hom

/-- **The action on monoid objects.** An action of `S` on `C` by monoidal functors induces an action
of `S` on the category of monoid objects of `C`. The underlying objects and morphisms are those of
the action on `C`. -/
instance instMonoidalLeftActionMon : MonoidalLeftAction S (Mon C) where
  actionObj s A := (actionLeft C s).mapMon.obj A
  actionHomLeft f A := (mapMonNatTrans ((curriedAction S C).map f)).app A
  actionHomRight s _ _ f := (actionLeft C s).mapMon.map f
  actionHom {_ t} {A _} f g :=
    (mapMonNatTrans ((curriedAction S C).map f)).app A ≫ (actionLeft C t).mapMon.map g
  actionAssocIso s t A := Mon.mkIso' (M := ((actionLeft C (s ⊗ t)).mapMon.obj A).X)
    (N := ((actionLeft C s).mapMon.obj ((actionLeft C t).mapMon.obj A)).X) (αₗ s t A.X)
  actionUnitIso A :=
    Mon.mkIso' (M := ((actionLeft C (𝟙_ S)).mapMon.obj A).X) (N := A.X) (λₗ A.X)
  actionHom_def _ _ := rfl
  actionHomRight_id s A := (actionLeft C s).mapMon.map_id A
  id_actionHomLeft s A := Mon.Hom.ext (id_actionHomLeft s A.X)
  actionHom_comp f₁ f₂ g₁ g₂ := Mon.Hom.ext <| by
    have k := actionHom_comp f₁ f₂ g₁.hom g₂.hom
    simp only [actionHom_def] at k
    exact k
  actionAssocIso_hom_naturality f g h := Mon.Hom.ext <| by
    have k := actionAssocIso_hom_naturality f g h.hom
    simp only [actionHom_def] at k
    exact k
  actionUnitIso_hom_naturality f :=
    Mon.Hom.ext (actionUnitIso_hom_naturality (C := S) f.hom)
  whiskerLeft_actionHomLeft s _ _ f A := Mon.Hom.ext (whiskerLeft_actionHomLeft s f A.X)
  whiskerRight_actionHomLeft s f A := Mon.Hom.ext (whiskerRight_actionHomLeft s f A.X)
  associator_actionHom r s t A := Mon.Hom.ext (associator_actionHom r s t A.X)
  leftUnitor_actionHom s A := Mon.Hom.ext (leftUnitor_actionHom s A.X)
  rightUnitor_actionHom s A := Mon.Hom.ext (rightUnitor_actionHom s A.X)

/-- The underlying object of `s ⊙ₗ A` is the action of `s` on the underlying object. -/
@[simp]
theorem actionObj_mon_X (s : S) (A : Mon C) : (s ⊙ₗ A).X = s ⊙ₗ A.X := rfl

/-- The unit of `s ⊙ₗ A` is the unit of `A`, after the unit comparison of the action. -/
theorem actionObj_mon_one (s : S) (A : Mon C) :
    η[(s ⊙ₗ A).X] = (actionTensorUnitIso C s).inv ≫ s ⊴ₗ η[A.X] := by
  rw [actionTensorUnitIso_inv]
  rfl

/-- The multiplication of `s ⊙ₗ A` is the multiplication of `A`, after the tensor comparison of the
action. -/
theorem actionObj_mon_mul (s : S) (A : Mon C) :
    μ[(s ⊙ₗ A).X] = (actionTensorObjIso s A.X A.X).inv ≫ s ⊴ₗ μ[A.X] := by
  rw [actionTensorObjIso_inv]
  rfl

/-- The action on the underlying morphism of a morphism of monoid objects. -/
@[simp]
theorem actionHomRight_mon_hom (s : S) {A B : Mon C} (f : A ⟶ B) :
    (s ⊴ₗ f).hom = s ⊴ₗ f.hom := rfl

/-- The underlying morphism of the action of a morphism of `S`. -/
@[simp]
theorem actionHomLeft_mon_hom {s t : S} (f : s ⟶ t) (A : Mon C) :
    (f ⊵ₗ A).hom = f ⊵ₗ A.X := rfl

/-- The underlying morphism of the associator of the action on monoid objects. -/
@[simp]
theorem actionAssocIso_mon_hom_hom (s t : S) (A : Mon C) :
    (αₗ s t A).hom.hom = (αₗ s t A.X).hom := rfl

/-- The underlying morphism of the inverse of the associator of the action on monoid objects. -/
@[simp]
theorem actionAssocIso_mon_inv_hom (s t : S) (A : Mon C) :
    (αₗ s t A).inv.hom = (αₗ s t A.X).inv := rfl

/-- The underlying morphism of the unitor of the action on monoid objects. -/
@[simp]
theorem _root_.CategoryTheory.Mon.actionUnitIso_hom_hom (A : Mon C) :
    (λₗ[S] A).hom.hom = (λₗ[S] A.X).hom := rfl

/-- The underlying morphism of the inverse of the unitor of the action on monoid objects. -/
@[simp]
theorem _root_.CategoryTheory.Mon.actionUnitIso_inv_hom (A : Mon C) :
    (λₗ[S] A).inv.hom = (λₗ[S] A.X).inv := rfl

/-- The forgetful functor from monoid objects commutes with the actions of `S`. -/
instance instLeftLinearMonForget : (Mon.forget C).LeftLinear S where
  μₗ s A := 𝟙 (s ⊙ₗ A.X)
  δₗ s A := 𝟙 (s ⊙ₗ A.X)
  μₗ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_associativity s t A := (Category.id_comp _).trans <|
    ((congrArg ((αₗ s t A.X).hom ≫ ·) ((Category.comp_id _).trans
      (actionHomRight_id s (t ⊙ₗ A.X)))).trans (Category.comp_id _)).symm
  μₗ_unitality _ := (Category.id_comp _).symm
  δₗ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_associativity s t A := (Category.id_comp _).trans <|
    ((congrArg ((αₗ s t A.X).hom ≫ ·) ((Category.id_comp _).trans
      (actionHomRight_id s (t ⊙ₗ A.X)))).trans (Category.comp_id _)).symm
  δₗ_unitality_inv _ := (Category.comp_id _).symm
  μₗ_comp_δₗ _ _ := Category.comp_id _
  δₗ_comp_μₗ _ _ := Category.comp_id _

/-- The comparison `s ⊙ₗ (Mon.forget C).obj A ⟶ (Mon.forget C).obj (s ⊙ₗ A)` is the identity. -/
@[simp]
theorem μₗ_monForget (s : S) (A : Mon C) :
    LaxLeftLinear.μₗ (Mon.forget C) s A = 𝟙 (s ⊙ₗ A.X) :=
  (rfl)

/-- The comparison `(Mon.forget C).obj (s ⊙ₗ A) ⟶ s ⊙ₗ (Mon.forget C).obj A` is the identity. -/
@[simp]
theorem δₗ_monForget (s : S) (A : Mon C) :
    OplaxLeftLinear.δₗ (Mon.forget C) s A = 𝟙 (s ⊙ₗ A.X) :=
  (rfl)

end TauCeti.TensorAction
