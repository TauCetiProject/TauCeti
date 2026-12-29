/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.Basic
public import TauCeti.CategoryTheory.Monoidal.Functor.LiftFaithful

/-!
# Lifting a curried action to module endofunctors

Let monoidal categories `C` and `D` act on the left on `M`, and let `P : J ⥤ C` be a functor.
Suppose that every action functor `P j ⊙ₗ -` carries a `D`-linear structure for which each
transformation `P f ⊵ₗ -` is `D`-linear. Then `j ↦ P j ⊙ₗ -` is a functor
`TauCeti.curriedModuleAction` from `J` to the module endofunctors `ModuleFunctor R D M M`; it
recovers `P ⋙ curriedAction C M` after forgetting the lineators.

If `P` is monoidal, consider the comparisons `m ⟶ P (𝟙_ J) ⊙ₗ m` and
`P j ⊙ₗ P j' ⊙ₗ m ⟶ P (j ⊗ j') ⊙ₗ m` given by the inverse action unitor and associator followed by
the action of the unit and tensorator of `P`. When they are `D`-linear, they make the lifted
functor monoidal (`TauCeti.curriedModuleActionCoreMonoidal`).

This is applied with `P` the identity of `C`, giving the canonical functor `TauCeti.toDoubleDual`
from `C` to the module endofunctors over its dual category, and with `P` the forgetful functor of
the Drinfeld centre, giving its action `CategoryTheory.Center.actionFunctor` and hence
alpha-induction.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear

variable (R : Type*) [Semiring R] {J : Type*} [Category* J] (C D : Type*) [Category* C]
  [MonoidalCategory C] [Category* D] [MonoidalCategory D] (M : Type*) [Category* M]
  [Preadditive M] [Linear R M] [MonoidalLeftAction C M] [MonoidalLeftAction D M]
  [∀ c : C, (actionLeft M c).Additive] [∀ c : C, (actionLeft M c).Linear R]
  (P : J ⥤ C) (L : ∀ j : J, (actionLeft M (P.obj j)).LeftLinear D)
  (hmap : ∀ ⦃j j' : J⦄ (f : j ⟶ j'),
    letI := L j
    letI := L j'
    NatTrans.IsLeftLinear ((curriedAction C M).map (P.map f)) D)

/-- Lift the curried `C`-action, restricted along `P`, to `D`-module endofunctors using the given
lineators: `j` goes to the action functor of `P j`. -/
@[expose] def curriedModuleAction : J ⥤ ModuleFunctor R D M M where
  obj j := ⟨actionLeft M (P.obj j), inferInstance, inferInstance, L j⟩
  map f := ⟨(curriedAction C M).map (P.map f), hmap f⟩
  map_id j := ModuleFunctor.hom_ext
    (((curriedAction C M).congr_map (P.map_id j)).trans ((curriedAction C M).map_id _))
  map_comp f g := ModuleFunctor.hom_ext
    (((curriedAction C M).congr_map (P.map_comp f g)).trans ((curriedAction C M).map_comp _ _))

variable {R C D M P L hmap}

/-- The underlying functor of the lifted action at `j` is the action functor of `P j`. -/
@[simp] theorem curriedModuleAction_obj_toFunctor (j : J) :
    ((curriedModuleAction R C D M P L hmap).obj j).toFunctor = actionLeft M (P.obj j) := (rfl)

/-- The lax lineator at `j` is the one supplied by `L j`. -/
@[simp] theorem curriedModuleAction_obj_μₗ (j : J) (d : D) (m : M) :
    letI := L j
    μₗ ((curriedModuleAction R C D M P L hmap).obj j).toFunctor d m =
      μₗ (actionLeft M (P.obj j)) d m := (rfl)

/-- The oplax lineator at `j` is the one supplied by `L j`. -/
@[simp] theorem curriedModuleAction_obj_δₗ (j : J) (d : D) (m : M) :
    letI := L j
    Functor.OplaxLeftLinear.δₗ ((curriedModuleAction R C D M P L hmap).obj j).toFunctor d m =
      Functor.OplaxLeftLinear.δₗ (actionLeft M (P.obj j)) d m := (rfl)

/-- The lifted action sends a morphism `f` to the action transformation of `P f`. -/
@[simp] theorem curriedModuleAction_map_val {j j' : J} (f : j ⟶ j') :
    ((curriedModuleAction R C D M P L hmap).map f).val = (curriedAction C M).map (P.map f) :=
  (rfl)

variable (R C D M P L hmap)

/-- Forgetting the lineators of the lifted action recovers the curried action restricted
along `P`. -/
theorem curriedModuleAction_comp_forget :
    curriedModuleAction R C D M P L hmap ⋙ ModuleFunctor.forget = P ⋙ curriedAction C M :=
  (rfl)

section Monoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable [MonoidalCategory J] [P.Monoidal]
  (hunit : letI := L (𝟙_ J)
    ∀ (d : D) (m : M), (λₗ[C] (d ⊙ₗ m)).inv ≫ ε P ⊵ₗ (d ⊙ₗ m) =
      d ⊴ₗ ((λₗ[C] m).inv ≫ ε P ⊵ₗ m) ≫ μₗ (actionLeft M (P.obj (𝟙_ J))) d m)
  (htensor : ∀ (j j' : J),
    letI := L j
    letI := L j'
    letI := L (j ⊗ j')
    ∀ (d : D) (m : M),
      (μₗ (actionLeft M (P.obj j)) d (P.obj j' ⊙ₗ m) ≫
          P.obj j ⊴ₗ μₗ (actionLeft M (P.obj j')) d m) ≫
        (αₗ (P.obj j) (P.obj j') (d ⊙ₗ m)).inv ≫ μ P j j' ⊵ₗ (d ⊙ₗ m) =
      d ⊴ₗ ((αₗ (P.obj j) (P.obj j') m).inv ≫ μ P j j' ⊵ₗ m) ≫
        μₗ (actionLeft M (P.obj (j ⊗ j'))) d m)

attribute [local instance] endofunctorMonoidalCategory

/- The goals below are typed by the `ModuleFunctor` wrappers: objects such as
`((curriedModuleAction ..).obj j ⊗ (curriedModuleAction ..).obj j').toFunctor.obj m` and the
evaluation action of `ModuleFunctor R D M M` reduce to `P j ⊙ₗ P j' ⊙ₗ m` and to `m` only at
default transparency. `simp` and `rw` work at reducible transparency and cannot rewrite under
these types, so each `change` states the underlying action morphisms first. -/

include hunit in
/-- The unit of the lifted action, `m ≅ P (𝟙_ J) ⊙ₗ m`: the inverse action unitor followed by
the action of the unit of `P`, which is `D`-linear by `hunit`. -/
private def curriedModuleActionUnitIso :
    𝟙_ (ModuleFunctor R D M M) ≅ (curriedModuleAction R C D M P L hmap).obj (𝟙_ J) :=
  ModuleFunctor.isoMk ((actionUnitNatIso C M).symm ≪≫ (curriedAction C M).mapIso (εIso P))
    ⟨fun d m => by
      rw [ModuleFunctor.tensorUnit_μₗ]
      -- The unit's component at `x` is `(λₗ x).inv ≫ ε P ⊵ₗ x` by definition, but its type is
      -- that of the tensor-unit wrapper, so `rw [Category.id_comp]` cannot reach it and
      -- `hunit` is matched up to that unfolding.
      exact (Category.id_comp _).trans (hunit d m)⟩

include htensor in
/-- The tensorator of the lifted action, `P j ⊙ₗ P j' ⊙ₗ m ≅ P (j ⊗ j') ⊙ₗ m`: the inverse action
associator followed by the action of the tensorator of `P`, which is `D`-linear by `htensor`. -/
private def curriedModuleActionTensorIso (j j' : J) :
    (curriedModuleAction R C D M P L hmap).obj j ⊗ (curriedModuleAction R C D M P L hmap).obj j' ≅
      (curriedModuleAction R C D M P L hmap).obj (j ⊗ j') :=
  ModuleFunctor.isoMk
    (NatIso.ofComponents (fun m => (αₗ (P.obj j) (P.obj j') m).symm ≪≫
        ((curriedAction C M).mapIso (μIso P j j')).app m)
      (fun {x y} f => by
        -- The tensor-product wrapper hides that it acts on `f` by `P j ⊴ₗ P j' ⊴ₗ f`.
        change P.obj j ⊴ₗ P.obj j' ⊴ₗ f ≫ (αₗ (P.obj j) (P.obj j') y).inv ≫ μ P j j' ⊵ₗ y =
          ((αₗ (P.obj j) (P.obj j') x).inv ≫ μ P j j' ⊵ₗ x) ≫ P.obj (j ⊗ j') ⊴ₗ f
        simp [← action_exchange, tensor_actionHomRight]))
    ⟨fun d m => by
      rw [ModuleFunctor.tensorObj_μₗ]
      -- The two lineators of the tensor-product wrapper and the tensorator's components are
      -- those in `htensor` by definition; `exact` matches them up to this unfolding.
      exact htensor j j' d m⟩

include hunit htensor in
/-- The monoidal structure of the lifted action. Its unit `m ⟶ P (𝟙_ J) ⊙ₗ m` and tensorator
`P j ⊙ₗ P j' ⊙ₗ m ⟶ P (j ⊗ j') ⊙ₗ m` are the inverse action unitor and associator followed by
the action of the unit and tensorator of `P`; the hypotheses `hunit` and `htensor` are precisely
their `D`-linearity. -/
def curriedModuleActionCoreMonoidal : (curriedModuleAction R C D M P L hmap).CoreMonoidal :=
  Functor.CoreMonoidal.ofFaithful
    (W := curriedActionMop (ModuleFunctor R D M M) M) (G := P ⋙ curriedActionMop C M)
    -- After forgetting the lineators, the lifted action is `P ⋙ curriedAction C M` on the nose.
    (Iso.refl (P ⋙ curriedActionMop C M))
    (curriedModuleActionUnitIso R C D M P L hmap hunit)
    (curriedModuleActionTensorIso R C D M P L hmap htensor)
    (by
      simp only [Iso.refl_hom, NatTrans.id_app]
      apply MonoidalOpposite.hom_ext
      ext m
      -- The unit of the curried evaluation action is the identity of `m`, and the unit of
      -- `P ⋙ curriedActionMop C M` is `(λₗ m).inv ≫ ε P ⊵ₗ m`, by the definitions of their
      -- monoidal structures.
      change 𝟙 m ≫ ((λₗ[C] m).inv ≫ ε P ⊵ₗ m) ≫ 𝟙 _ = (λₗ[C] m).inv ≫ ε P ⊵ₗ m
      simp)
    (fun j j' => by
      dsimp only [Iso.refl_hom, NatTrans.id_app]
      -- The identity components of `Iso.refl` are typed by `(P ⋙ curriedActionMop C M).obj j`,
      -- while `⊗ₘ` records their source as `(curriedModuleAction .. ⋙ curriedActionMop ..).obj j`.
      -- These agree only after unfolding, so `rw` cannot match `id_tensorHom_id`.
      erw [id_tensorHom_id]
      apply MonoidalOpposite.hom_ext
      ext m
      -- The tensorator of the curried evaluation action is the identity, and that of
      -- `P ⋙ curriedActionMop C M` is the inverse action associator followed by `μ P j j' ⊵ₗ m`,
      -- by the definitions of their monoidal structures.
      change 𝟙 _ ≫ ((αₗ (P.obj j) (P.obj j') m).inv ≫ μ P j j' ⊵ₗ m) ≫ 𝟙 _ =
        𝟙 _ ≫ (αₗ (P.obj j) (P.obj j') m).inv ≫ μ P j j' ⊵ₗ m
      simp)

variable {R C D M P L hmap}

/-! `Functor.CoreMonoidal.ofFaithful` is not exposed, so the components below are read off with
`Functor.CoreMonoidal.ofFaithful_εIso` and `Functor.CoreMonoidal.ofFaithful_μIso`. -/

/-- The unit of the lifted action is the inverse action unitor followed by the unit of `P`. -/
@[simp] theorem curriedModuleActionCoreMonoidal_εIso_hom_val_app (m : M) :
    (curriedModuleActionCoreMonoidal R C D M P L hmap hunit htensor).εIso.hom.val.app m =
      (λₗ[C] m).inv ≫ ε P ⊵ₗ m :=
  congrArg (fun e : 𝟙_ (ModuleFunctor R D M M) ≅
      (curriedModuleAction R C D M P L hmap).obj (𝟙_ J) => e.hom.val.app m)
    (Functor.CoreMonoidal.ofFaithful_εIso ..)

/-- The inverse unit of the lifted action is the counit of `P` followed by the action unitor. -/
@[simp] theorem curriedModuleActionCoreMonoidal_εIso_inv_val_app (m : M) :
    (curriedModuleActionCoreMonoidal R C D M P L hmap hunit htensor).εIso.inv.val.app m =
      η P ⊵ₗ m ≫ (λₗ[C] m).hom :=
  congrArg (fun e : 𝟙_ (ModuleFunctor R D M M) ≅
      (curriedModuleAction R C D M P L hmap).obj (𝟙_ J) => e.inv.val.app m)
    (Functor.CoreMonoidal.ofFaithful_εIso ..)

/-- The tensorator of the lifted action is the inverse action associator followed by the
tensorator of `P`. -/
@[simp] theorem curriedModuleActionCoreMonoidal_μIso_hom_val_app (j j' : J) (m : M) :
    ((curriedModuleActionCoreMonoidal R C D M P L hmap hunit htensor).μIso j j').hom.val.app m =
      (αₗ (P.obj j) (P.obj j') m).inv ≫ μ P j j' ⊵ₗ m :=
  congrArg (fun e : (curriedModuleAction R C D M P L hmap).obj j ⊗
      (curriedModuleAction R C D M P L hmap).obj j' ≅
        (curriedModuleAction R C D M P L hmap).obj (j ⊗ j') => e.hom.val.app m)
    (Functor.CoreMonoidal.ofFaithful_μIso ..)

/-- The inverse tensorator of the lifted action is the inverse tensorator of `P` followed by the
action associator. -/
@[simp] theorem curriedModuleActionCoreMonoidal_μIso_inv_val_app (j j' : J) (m : M) :
    ((curriedModuleActionCoreMonoidal R C D M P L hmap hunit htensor).μIso j j').inv.val.app m =
      δ P j j' ⊵ₗ m ≫ (αₗ (P.obj j) (P.obj j') m).hom :=
  congrArg (fun e : (curriedModuleAction R C D M P L hmap).obj j ⊗
      (curriedModuleAction R C D M P L hmap).obj j' ≅
        (curriedModuleAction R C D M P L hmap).obj (j ⊗ j') => e.inv.val.app m)
    (Functor.CoreMonoidal.ofFaithful_μIso ..)

end Monoidal

end TauCeti
