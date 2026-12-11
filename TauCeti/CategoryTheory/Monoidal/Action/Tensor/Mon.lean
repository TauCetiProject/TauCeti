/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.Tensor.Basic

/-!
# Tensor actions on monoid objects

A tensor action is a coherent left action whose action functors are strong monoidal and
whose comparison maps are monoidal natural transformations. Such an action lifts to monoid
objects: the multiplication on the translate of an algebra is its transported multiplication,
using the tensorator of the action functor. The lifted associator and unit comparison have the
same underlying maps as the original action, so the lift retains all action coherence.

The acting category can be any monoidal category. For a group `G`, take `Discrete G`; the
lift then acts by equivalences with inverse given by the inverse group element.
No finiteness, linearity or semisimplicity assumptions are needed for this construction.

The construction uses Mathlib's `Functor.mapMon`, `Functor.mapMonNatIso`, and their identity
and composition comparisons. The tensor-action convention follows Etingof, Gelaki, Nikshych
and Ostrik, *Tensor Categories* (2015), Definitions 2.7.1 and 4.15.1.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace TauCeti

variable (S C : Type*) [Category* S] [MonoidalCategory S] [Category* C]
  [MonoidalCategory C] [MonoidalLeftAction S C]

namespace TensorAction

variable [TensorAction S C]

/-- A tensor action lifts to the category of monoid objects, by transporting their unit and
multiplication along the action functors. -/
@[simps! actionObj_X actionHomLeft_hom actionHomRight_hom actionHom_hom
  actionAssocIso_hom_hom actionAssocIso_inv_hom actionUnitIso_hom_hom actionUnitIso_inv_hom]
instance monStruct : MonoidalLeftActionStruct S (Mon C) where
  actionObj s A := (actionLeft C s).mapMon.obj A
  actionHomLeft f A := (Functor.mapMonNatTrans ((curriedAction S C).map f)).app A
  actionHomRight s _ _ f := (actionLeft C s).mapMon.map f
  actionAssocIso s t A :=
    ((Functor.mapMonNatIso (actionLeftTensorIso C s t)) ≪≫ Functor.mapMonCompIso).app A
  actionUnitIso A :=
    (Functor.mapMonNatIso (actionUnitNatIso S C) ≪≫ Functor.mapMonIdIso).app A

/-- The lifted action retains the associativity and unit coherence of the original action. -/
instance mon : MonoidalLeftAction S (Mon C) where
  actionHom_def f g := by ext; rfl
  actionHomRight_id s A := by ext; simp; rfl
  id_actionHomLeft s A := by ext; simp; rfl
  actionHom_comp f₁ f₂ g₁ g₂ := by
    ext
    simp only [Mon.comp_hom', monStruct_actionHom_hom]
    -- Normalize the objects of `mapMon` before using the underlying bifunctor law.
    dsimp only [MonoidalLeftActionStruct.actionObj, monStruct, Functor.mapMon,
      actionLeft, curriedAction]
    simpa only [actionHom_def] using actionHom_comp f₁ f₂ g₁.hom g₂.hom
  actionAssocIso_hom_naturality f g h := by
    ext
    simp only [Mon.comp_hom', monStruct_actionHom_hom, monStruct_actionAssocIso_hom_hom]
    -- Reduce the source and target objects of the lifted maps before applying coherence.
    dsimp only [MonoidalLeftActionStruct.actionObj, monStruct, Functor.mapMon,
      actionLeft, curriedAction]
    simpa only [actionHom_def] using actionAssocIso_hom_naturality f g h.hom
  actionUnitIso_hom_naturality f := by
    ext
    simp only [Mon.comp_hom', monStruct_actionUnitIso_hom_hom, monStruct_actionHomRight_hom]
    exact actionUnitIso_hom_naturality f.hom
  whiskerLeft_actionHomLeft s _ _ f A := by ext; simp; rfl
  whiskerRight_actionHomLeft t f A := by
    ext
    simp only [Mon.comp_hom', monStruct_actionHomLeft_hom,
      monStruct_actionAssocIso_hom_hom, monStruct_actionAssocIso_inv_hom]
    exact whiskerRight_actionHomLeft t f A.X
  associator_actionHom s t u A := by
    ext
    simp only [Mon.comp_hom', monStruct_actionHomLeft_hom, monStruct_actionHomRight_hom,
      monStruct_actionAssocIso_hom_hom]
    exact associator_actionHom s t u A.X
  leftUnitor_actionHom s A := by ext; simp; rfl
  rightUnitor_actionHom s A := by ext; simp; rfl

/-- The unit of a translated algebra is transported using the unit comparison of the
action functor. -/
@[simp]
lemma action_one (s : S) (A : Mon C) :
    η[(s ⊙ₗ A).X] = Functor.LaxMonoidal.ε (actionLeft C s) ≫ (actionLeft C s).map η[A.X] := by
  rfl

/-- The multiplication of a translated algebra is transported using the tensorator of the
action functor. -/
@[simp]
lemma action_mul (s : S) (A : Mon C) :
    μ[(s ⊙ₗ A).X] =
      Functor.LaxMonoidal.μ (actionLeft C s) A.X A.X ≫ (actionLeft C s).map μ[A.X] := by
  rfl

/-- The forgetful functor from algebras intertwines the lifted action with the original
one, including its associator and unit comparison. Its comparison maps are identities. -/
-- Normalize the lifted objects so the identity comparisons have the ambient sources
-- and targets before simplifying their coherence equations.
instance forgetLeftLinear : (Mon.forget C).LeftLinear S where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_naturality_left f A := by
    dsimp [Mon.forget, MonoidalLeftActionStruct.actionObj, mon, monStruct,
      Functor.mapMon, actionLeft, curriedAction]
    simp
  μₗ_naturality_right s _ _ f := by
    dsimp [Mon.forget, MonoidalLeftActionStruct.actionObj, mon, monStruct,
      Functor.mapMon, actionLeft, curriedAction]
    simp
  μₗ_associativity s t A := by
    dsimp [Mon.forget, MonoidalLeftActionStruct.actionObj, mon, monStruct,
      Functor.mapMon, actionLeft, curriedAction]
    simp
  μₗ_unitality A := by
    dsimp [Mon.forget, MonoidalLeftActionStruct.actionObj, mon, monStruct,
      Functor.mapMon, actionLeft, curriedAction]
    simp
  δₗ_naturality_left f A := by
    dsimp [Mon.forget, MonoidalLeftActionStruct.actionObj, mon, monStruct,
      Functor.mapMon, actionLeft, curriedAction]
    simp
  δₗ_naturality_right s _ _ f := by
    dsimp [Mon.forget, MonoidalLeftActionStruct.actionObj, mon, monStruct,
      Functor.mapMon, actionLeft, curriedAction]
    simp
  δₗ_associativity s t A := by
    dsimp [Mon.forget, MonoidalLeftActionStruct.actionObj, mon, monStruct,
      Functor.mapMon, actionLeft, curriedAction]
    simp
  δₗ_unitality_inv A := by
    dsimp [Mon.forget, MonoidalLeftActionStruct.actionObj, mon, monStruct,
      Functor.mapMon, actionLeft, curriedAction]
    simp
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

@[simp]
lemma forget_μₗ (s : S) (A : Mon C) :
    Functor.LaxLeftLinear.μₗ (Mon.forget C) s A = 𝟙 _ := by
  rfl

@[simp]
lemma forget_δₗ (s : S) (A : Mon C) :
    Functor.OplaxLeftLinear.δₗ (Mon.forget C) s A = 𝟙 _ := by
  rfl

end TensorAction
end TauCeti
