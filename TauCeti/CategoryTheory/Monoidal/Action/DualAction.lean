/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.End
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor

/-!
# The action of the dual category and the canonical functor to the double dual

Let `M` be a left module category over a monoidal category `C`, and let
`D = ModuleFunctor R C M M` be the monoidal category of module endofunctors of `M`, with tensor
product `F ⊗ G = G ⋙ F`. Then `D` acts on the left on `M` by evaluation, `F ⊙ₗ m = F m`, with
identity associator and unitor; the curried action `D ⥤ (M ⥤ M)ᴹᵒᵖ` forgets the lineators.

For an object `c` of `C`, the action functor `c ⊙ₗ -` is then a module endofunctor of `M` for the
action of `D`: its lineator at a module functor `F`, from `F (c ⊙ₗ m)` to `c ⊙ₗ F m`, is the
oplax lineator of `F`. This gives the canonical functor `C ⥤ ModuleFunctor R D M M` to the
module endofunctors over the dual category, which is monoidal with tensorator the inverse action
associator.

## Main definitions

* `TauCeti.ModuleFunctor.evaluationAction`: the left action of `ModuleFunctor R C M M` on `M`
  by evaluation.
* `TauCeti.actionDualModuleFunctor R M c`: the action functor `c ⊙ₗ -` as a module endofunctor
  for the action of the dual category.
* `TauCeti.toDoubleDual R C M : C ⥤ ModuleFunctor R (ModuleFunctor R C M M) M M`, with its
  monoidal structure.

The canonical functor is the comparison `C ⥤ (C*_M)*_M` whose equivalence for exact
indecomposable `M` is the double-centralizer theorem; that theorem is not proved here.
-/

@[expose] public section

noncomputable section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction

variable (R : Type*) [Semiring R] (C : Type*) [Category* C] [MonoidalCategory C]
  (M : Type*) [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]

namespace ModuleFunctor

/-- The module endofunctors of `M` act on the left on `M` by evaluation, `F ⊙ₗ m = F m`, with
identity associator and unitor: the tensor product `F ⊗ G = G ⋙ F` evaluates as `F (G m)`. -/
instance evaluationAction : MonoidalLeftAction (ModuleFunctor R C M M) M where
  actionObj F m := F.toFunctor.obj m
  actionHomLeft τ m := τ.val.app m
  actionHomRight F _ _ f := F.toFunctor.map f
  actionAssocIso _ _ _ := Iso.refl _
  actionUnitIso _ := Iso.refl _
  whiskerLeft_actionHomLeft _ _ _ _ _ := by erw [Category.id_comp, Category.comp_id]; rfl
  whiskerRight_actionHomLeft _ _ _ := by erw [Category.id_comp, Category.comp_id]; rfl

variable {R C M}

/-- The curried evaluation action forgets the lineators. -/
theorem curriedActionMop_evaluationAction :
    curriedActionMop (ModuleFunctor R C M M) M = forget ⋙ mopFunctor (M ⥤ M) := (rfl)

/-- A module endofunctor acts on `m` by evaluation. -/
@[simp] theorem evaluationAction_actionObj (F : ModuleFunctor R C M M) (m : M) :
    F ⊙ₗ m = F.toFunctor.obj m := (rfl)

/-- An equivariant transformation acts by its component. -/
@[simp] theorem evaluationAction_actionHomLeft {F G : ModuleFunctor R C M M} (τ : F ⟶ G)
    (m : M) : τ ⊵ₗ m = τ.val.app m := (rfl)

/-- A module endofunctor acts on morphisms by its underlying functor. -/
@[simp] theorem evaluationAction_actionHomRight (F : ModuleFunctor R C M M) {m m' : M}
    (f : m ⟶ m') : F ⊴ₗ f = F.toFunctor.map f := (rfl)

/-- The associator of the evaluation action is the identity of `F (G m)`. -/
@[simp] theorem evaluationAction_actionAssocIso_hom (F G : ModuleFunctor R C M M) (m : M) :
    (αₗ F G m).hom = 𝟙 (F.toFunctor.obj (G.toFunctor.obj m)) := (rfl)

/-- The inverse associator of the evaluation action is the identity of `F (G m)`. -/
@[simp] theorem evaluationAction_actionAssocIso_inv (F G : ModuleFunctor R C M M) (m : M) :
    (αₗ F G m).inv = 𝟙 (F.toFunctor.obj (G.toFunctor.obj m)) := (rfl)

/-- The unitor of the evaluation action is the identity of `m`. -/
@[simp] theorem evaluationAction_actionUnitIso_hom (m : M) :
    (λₗ[ModuleFunctor R C M M] m).hom = 𝟙 m := (rfl)

/-- The inverse unitor of the evaluation action is the identity of `m`. -/
@[simp] theorem evaluationAction_actionUnitIso_inv (m : M) :
    (λₗ[ModuleFunctor R C M M] m).inv = 𝟙 m := (rfl)

/-- The action functor of a module endofunctor for the evaluation action is additive. -/
instance (F : ModuleFunctor R C M M) : (actionLeft M F).Additive :=
  inferInstanceAs F.toFunctor.Additive

/-- The action functor of a module endofunctor for the evaluation action is linear. -/
instance (F : ModuleFunctor R C M M) : (actionLeft M F).Linear R :=
  inferInstanceAs (F.toFunctor.Linear R)

end ModuleFunctor

section DoubleDual

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {R C M}

omit [Preadditive M] in
/-- The oplax lineators of a left-linear functor intertwine the action associators. -/
theorem δₗ_comp_actionAssocIso_inv (F : M ⥤ M) [F.LeftLinear C] (c c' : C) (m : M) :
    (δₗ F c (c' ⊙ₗ m) ≫ c ⊴ₗ δₗ F c' m) ≫ (αₗ c c' (F.obj m)).inv =
      F.map (αₗ c c' m).inv ≫ δₗ F (c ⊗ c') m := by
  have h : F.map (αₗ c c' m).hom ≫ δₗ F c (c' ⊙ₗ m) ≫ c ⊴ₗ δₗ F c' m =
      δₗ F (c ⊗ c') m ≫ (αₗ c c' (F.obj m)).hom := (δₗ_associativity F c c' m).symm
  rw [← cancel_epi (F.map (αₗ c c' m).hom), Category.assoc, reassoc_of% h]
  simp

variable (R M)

/-- The lax lineator of `c ⊙ₗ -` for the evaluation action of the module endofunctors: at a module
endofunctor `F` it is the oplax lineator `F (c ⊙ₗ m) ⟶ c ⊙ₗ F m` of `F`. -/
@[instance_reducible] def actionLeftDualLaxLeftLinear (c : C) :
    (actionLeft M c).LaxLeftLinear (ModuleFunctor R C M M) where
  μₗ F m := δₗ F.toFunctor c m
  μₗ_naturality_left τ m := NatTrans.IsLeftLinear.app_comp_δₗ τ.val c m
  μₗ_naturality_right F _ _ f := δₗ_naturality_right F.toFunctor c f
  μₗ_associativity F G m := by
    change δₗ (F ⊗ G).toFunctor c m ≫ c ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ F.toFunctor.map (δₗ G.toFunctor c m) ≫ δₗ F.toFunctor c (G.toFunctor.obj m)
    rw [ModuleFunctor.tensorObj_δₗ]
    simp
  μₗ_unitality m := by
    exact (show 𝟙 (c ⊙ₗ m) = 𝟙 (c ⊙ₗ m) ≫ c ⊴ₗ 𝟙 m by simp)

/-- The lineators of `actionLeftDualLaxLeftLinear` are invertible, with inverses the lax lineators
of the module endofunctors. -/
theorem isIso_actionLeftDualLaxLeftLinear_μₗ (c : C) :
    letI := actionLeftDualLaxLeftLinear R M c
    ∀ (F : ModuleFunctor R C M M) (m : M), IsIso (μₗ (actionLeft M c) F m) := fun F m =>
  ⟨⟨μₗ F.toFunctor c m, Functor.LeftLinear.δₗ_comp_μₗ F.toFunctor c m,
    Functor.LeftLinear.μₗ_comp_δₗ F.toFunctor c m⟩⟩

/-- The action functor `c ⊙ₗ -` is left-linear for the evaluation action of the module
endofunctors of `M`. -/
@[instance_reducible] noncomputable def actionLeftDualLeftLinear (c : C) :
    (actionLeft M c).LeftLinear (ModuleFunctor R C M M) :=
  letI := actionLeftDualLaxLeftLinear R M c
  haveI := isIso_actionLeftDualLaxLeftLinear_μₗ R M c
  Functor.LeftLinear.ofLaxLeftLinear (C := ModuleFunctor R C M M) (actionLeft M c)

/-- The lax lineator of `actionLeftDualLeftLinear R M c` at `F` is the oplax lineator of `F`. -/
theorem actionLeftDualLeftLinear_μₗ (c : C) (F : ModuleFunctor R C M M) (m : M) :
    letI := actionLeftDualLeftLinear R M c
    μₗ (actionLeft M c) F m = δₗ F.toFunctor c m :=
  letI := actionLeftDualLaxLeftLinear R M c
  haveI := isIso_actionLeftDualLaxLeftLinear_μₗ R M c
  Functor.LeftLinear.ofLaxLeftLinear_μₗ (C := ModuleFunctor R C M M) (actionLeft M c) F m

variable [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft M X).Linear R]

/-- The action functor `c ⊙ₗ -` as a module endofunctor of `M` over the module endofunctors of
`M`: its lineator at `F` is the oplax lineator of `F`. -/
noncomputable def actionDualModuleFunctor (c : C) :
    ModuleFunctor R (ModuleFunctor R C M M) M M where
  toFunctor := actionLeft M c
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear := actionLeftDualLeftLinear R M c

variable {R M}

/-- The underlying functor of `actionDualModuleFunctor R M c` is the action functor of `c`. -/
@[simp] theorem actionDualModuleFunctor_toFunctor (c : C) :
    (actionDualModuleFunctor R M c).toFunctor = actionLeft M c := (rfl)

/-- The lax lineator of `actionDualModuleFunctor R M c` at `F` is the oplax lineator
`F (c ⊙ₗ m) ⟶ c ⊙ₗ F m` of `F`. -/
@[simp] theorem actionDualModuleFunctor_μₗ (c : C) (F : ModuleFunctor R C M M) (m : M) :
    μₗ (actionDualModuleFunctor R M c).toFunctor F m = δₗ F.toFunctor c m :=
  actionLeftDualLeftLinear_μₗ R M c F m

/-- The oplax lineator of `actionDualModuleFunctor R M c` at `F` is the lax lineator
`c ⊙ₗ F m ⟶ F (c ⊙ₗ m)` of `F`. -/
@[simp] theorem actionDualModuleFunctor_δₗ (c : C) (F : ModuleFunctor R C M M) (m : M) :
    δₗ (actionDualModuleFunctor R M c).toFunctor F m = μₗ F.toFunctor c m := by
  let := actionLeftDualLaxLeftLinear R M c
  have := isIso_actionLeftDualLaxLeftLinear_μₗ R M c
  exact (Functor.LeftLinear.ofLaxLeftLinear_δₗ (C := ModuleFunctor R C M M) (actionLeft M c)
    F m).trans (IsIso.inv_eq_of_hom_inv_id (Functor.LeftLinear.δₗ_comp_μₗ F.toFunctor c m))

/-- For `f : c ⟶ c'`, the transformation `f ⊵ₗ -` is left-linear over the module endofunctors:
the oplax lineators of module endofunctors are natural in the acting object. -/
theorem isLeftLinear_curriedAction_map_dual {c c' : C} (f : c ⟶ c') :
    NatTrans.IsLeftLinear (F₁ := (actionDualModuleFunctor R M c).toFunctor)
      (F₂ := (actionDualModuleFunctor R M c').toFunctor) ((curriedAction C M).map f)
      (ModuleFunctor R C M M) :=
  ⟨fun F m => by
    rw [actionDualModuleFunctor_μₗ, actionDualModuleFunctor_μₗ]
    exact (δₗ_naturality_left F.toFunctor f m).symm⟩

variable (R C M)

/-- The canonical functor `C ⥤ ModuleFunctor R (ModuleFunctor R C M M) M M` from `C` to the
module endofunctors of `M` over the dual category: it sends `c` to the action functor `c ⊙ₗ -`. -/
noncomputable def toDoubleDual : C ⥤ ModuleFunctor R (ModuleFunctor R C M M) M M where
  obj c := actionDualModuleFunctor R M c
  map f := ⟨(curriedAction C M).map f, isLeftLinear_curriedAction_map_dual f⟩
  map_id c := ModuleFunctor.hom_ext ((curriedAction C M).map_id c)
  map_comp f g := ModuleFunctor.hom_ext ((curriedAction C M).map_comp f g)

variable {R C M}

/-- The canonical functor sends `c` to the action functor of `c`. -/
@[simp] theorem toDoubleDual_obj (c : C) :
    (toDoubleDual R C M).obj c = actionDualModuleFunctor R M c := (rfl)

/-- The canonical functor sends `f` to the transformation `f ⊵ₗ -`. -/
@[simp] theorem toDoubleDual_map_val {c c' : C} (f : c ⟶ c') :
    ((toDoubleDual R C M).map f).val = (curriedAction C M).map f := (rfl)

variable (R C M)

/-- Forgetting lineators, the canonical functor is the curried action functor. -/
theorem toDoubleDual_comp_forget :
    toDoubleDual R C M ⋙ ModuleFunctor.forget = curriedAction C M := (rfl)

attribute [local instance] endofunctorMonoidalCategory in
/-- The monoidal structure of the canonical functor: its tensorator `c ⊙ₗ c' ⊙ₗ m ⟶ (c ⊗ c') ⊙ₗ m`
and unit `m ⟶ 𝟙_ C ⊙ₗ m` are the inverse action associator and unitor. They are left-linear over
the module endofunctors by the associativity and unitality of oplax lineators. -/
noncomputable def toDoubleDualCoreMonoidal : (toDoubleDual R C M).CoreMonoidal where
  εIso := ModuleFunctor.isoMk (actionUnitNatIso C M).symm ⟨fun F m => by
    rw [ModuleFunctor.tensorUnit_μₗ]
    change 𝟙 (F.toFunctor.obj m) ≫ (λₗ (F.toFunctor.obj m)).inv =
      F.toFunctor.map (λₗ m).inv ≫ μₗ (actionDualModuleFunctor R M (𝟙_ C)).toFunctor F m
    rw [Category.id_comp, actionDualModuleFunctor_μₗ]
    exact δₗ_unitality_inv F.toFunctor m⟩
  μIso c c' := ModuleFunctor.isoMk
    (NatIso.ofComponents (fun m => (αₗ c c' m).symm) fun {m m'} f => by
      change c ⊴ₗ c' ⊴ₗ f ≫ (αₗ c c' m').inv = (αₗ c c' m).inv ≫ (c ⊗ c') ⊴ₗ f
      simp) ⟨fun F m => by
    rw [ModuleFunctor.tensorObj_μₗ]
    change (μₗ (actionDualModuleFunctor R M c).toFunctor F (c' ⊙ₗ m) ≫
        c ⊴ₗ μₗ (actionDualModuleFunctor R M c').toFunctor F m) ≫
        (αₗ c c' (F.toFunctor.obj m)).inv = F.toFunctor.map (αₗ c c' m).inv ≫
          μₗ (actionDualModuleFunctor R M (c ⊗ c')).toFunctor F m
    simp only [actionDualModuleFunctor_μₗ]
    exact δₗ_comp_actionAssocIso_inv F.toFunctor c c' m⟩
  μIso_hom_natural_left {c c'} f c'' := by
    ext m
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.μ_natural_left (curriedActionMop C M) f c'')
  μIso_hom_natural_right {c c'} c'' f := by
    ext m
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.μ_natural_right (curriedActionMop C M) c'' f)
  associativity c c' c'' := by
    ext m
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.associativity (curriedActionMop C M) c c' c'')
  left_unitality c := by
    ext m
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.left_unitality (curriedActionMop C M) c)
  right_unitality c := by
    ext m
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.right_unitality (curriedActionMop C M) c)

noncomputable instance instMonoidalToDoubleDual : (toDoubleDual R C M).Monoidal :=
  (toDoubleDualCoreMonoidal R C M).toMonoidal

variable {R C M}

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The unit of the canonical functor is the inverse action unitor. -/
@[simp] theorem toDoubleDual_ε_val_app (m : M) :
    (ε (toDoubleDual R C M)).val.app m = (λₗ m).inv := by
  rfl

/-- The tensorator of the canonical functor is the inverse action associator. -/
@[simp] theorem toDoubleDual_μ_val_app (c c' : C) (m : M) :
    (μ (toDoubleDual R C M) c c').val.app m = (αₗ c c' m).inv := by
  rfl

/-- The inverse unit of the canonical functor is the action unitor. -/
@[simp] theorem toDoubleDual_η_val_app (m : M) :
    (η (toDoubleDual R C M)).val.app m = (λₗ m).hom := by
  rfl

/-- The inverse tensorator of the canonical functor is the action associator. -/
@[simp] theorem toDoubleDual_δ_val_app (c c' : C) (m : M) :
    (δ (toDoubleDual R C M) c c').val.app m = (αₗ c c' m).hom := by
  rfl

end DoubleDual

end TauCeti
