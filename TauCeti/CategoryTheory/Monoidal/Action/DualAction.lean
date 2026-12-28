/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.End
public import TauCeti.CategoryTheory.Monoidal.Action.CurriedModuleAction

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

The canonical functor is the comparison `C ⥤ (C*_M)*_M`. For a finite multitensor category
`C` and an exact faithful `C`-module category `M`, this comparison is a tensor equivalence
by the double-centralizer theorem [egno15, Theorem 7.12.11]. In particular, this applies to a
finite tensor category `C` and a nonzero exact indecomposable `C`-module category `M`.
The equivalence theorem is not proved here; the construction below only assumes a monoidal `C`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, [egno15],
  §7.12, especially Theorem 7.12.11, pp. 155–157.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction

variable (R : Type*) [Semiring R] (C : Type*) [Category* C] [MonoidalCategory C]
  (M : Type*) [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]

section DoubleDual

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {R C M}

variable (R M)

/-- The lax lineator of `c ⊙ₗ -` for the evaluation action of the module endofunctors: at a module
endofunctor `F` it is the oplax lineator `F (c ⊙ₗ m) ⟶ c ⊙ₗ F m` of `F`. -/
@[instance_reducible] private def actionLeftDualLaxLeftLinear (c : C) :
    (actionLeft M c).LaxLeftLinear (ModuleFunctor R C M M) where
  μₗ F m := δₗ F.toFunctor c m
  μₗ_naturality_left τ m := NatTrans.IsLeftLinear.app_comp_δₗ τ.val c m
  μₗ_naturality_right F _ _ f := δₗ_naturality_right F.toFunctor c f
  μₗ_associativity F G m := by
    -- As in `curriedModuleActionCoreMonoidal`, reducible transparency does not expose the
    -- evaluation action and bundled functors to rewriting, so restate their components first.
    change δₗ (F ⊗ G).toFunctor c m ≫ c ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ F.toFunctor.map (δₗ G.toFunctor c m) ≫ δₗ F.toFunctor c (G.toFunctor.obj m)
    rw [ModuleFunctor.tensorObj_δₗ]
    simp
  μₗ_unitality m := by
    -- Keep the tensor-unit oplax lineator visible after exposing evaluation's identity unitor.
    change 𝟙 (c ⊙ₗ m) =
      δₗ (𝟙_ (ModuleFunctor R C M M)).toFunctor c m ≫ c ⊴ₗ 𝟙 m
    rw [ModuleFunctor.tensorUnit_δₗ]
    -- Expose the tensor-unit functor's value as `m` so `simp` can cancel both identities.
    change 𝟙 (c ⊙ₗ m) = 𝟙 (c ⊙ₗ m) ≫ c ⊴ₗ 𝟙 m
    simp

/-- The lineators of `actionLeftDualLaxLeftLinear` are invertible, with inverses the lax lineators
of the module endofunctors. -/
private theorem isIso_actionLeftDualLaxLeftLinear_μₗ (c : C) :
    letI := actionLeftDualLaxLeftLinear R M c
    ∀ (F : ModuleFunctor R C M M) (m : M), IsIso (μₗ (actionLeft M c) F m) := fun F m =>
  inferInstanceAs (IsIso (δₗ F.toFunctor c m))

/-- The action functor `c ⊙ₗ -` is left-linear for the evaluation action of the module
endofunctors of `M`. -/
@[instance_reducible] noncomputable def actionLeftDualLeftLinear (c : C) :
    (actionLeft M c).LeftLinear (ModuleFunctor R C M M) :=
  letI := actionLeftDualLaxLeftLinear R M c
  haveI := isIso_actionLeftDualLaxLeftLinear_μₗ R M c
  Functor.LeftLinear.ofLaxLeftLinear (C := ModuleFunctor R C M M) (actionLeft M c)

/-- The lax lineator of `actionLeftDualLeftLinear R M c` at `F` is the oplax lineator of `F`. -/
@[simp] theorem actionLeftDualLeftLinear_μₗ (c : C) (F : ModuleFunctor R C M M) (m : M) :
    letI := actionLeftDualLeftLinear R M c
    μₗ (actionLeft M c) F m = δₗ F.toFunctor c m :=
  letI := actionLeftDualLaxLeftLinear R M c
  haveI := isIso_actionLeftDualLaxLeftLinear_μₗ R M c
  Functor.LeftLinear.ofLaxLeftLinear_μₗ (C := ModuleFunctor R C M M) (actionLeft M c) F m

/-- The oplax lineator of `actionLeftDualLeftLinear R M c` at `F` is the lax lineator of `F`. -/
@[simp] theorem actionLeftDualLeftLinear_δₗ (c : C) (F : ModuleFunctor R C M M) (m : M) :
    letI := actionLeftDualLeftLinear R M c
    δₗ (actionLeft M c) F m = μₗ F.toFunctor c m :=
  letI := actionLeftDualLaxLeftLinear R M c
  haveI := isIso_actionLeftDualLaxLeftLinear_μₗ R M c
  (Functor.LeftLinear.ofLaxLeftLinear_δₗ (C := ModuleFunctor R C M M) (actionLeft M c)
    F m).trans (Functor.LeftLinear.inv_δₗ F.toFunctor c m)

variable [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft M X).Linear R]

/-- The action functor `c ⊙ₗ -` as a module endofunctor of `M` over the module endofunctors of
`M`: its lineator at `F` is the oplax lineator of `F`. -/
@[expose] noncomputable def actionDualModuleFunctor (c : C) :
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
    δₗ (actionDualModuleFunctor R M c).toFunctor F m = μₗ F.toFunctor c m :=
  actionLeftDualLeftLinear_δₗ R M c F m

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
@[expose] noncomputable def toDoubleDual : C ⥤ ModuleFunctor R (ModuleFunctor R C M M) M M :=
  curriedModuleAction R C (ModuleFunctor R C M M) M (actionLeftDualLeftLinear R M)
    (isLeftLinear_curriedAction_map_dual)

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

/-- The monoidal structure of the canonical functor: its tensorator and unit are the inverse
 action associator and unitor. -/
noncomputable def toDoubleDualCoreMonoidal : (toDoubleDual R C M).CoreMonoidal :=
  curriedModuleActionCoreMonoidal R C (ModuleFunctor R C M M) M
    (actionLeftDualLeftLinear R M) isLeftLinear_curriedAction_map_dual
    (fun F m => by
      -- As in `curriedModuleActionCoreMonoidal`, rewriting cannot see through the bundled
      -- functor, so expose the chosen dual lineator before using its characteristic lemma.
      change (λₗ (F.toFunctor.obj m)).inv = F.toFunctor.map (λₗ m).inv ≫
        μₗ (actionDualModuleFunctor R M (𝟙_ C)).toFunctor F m
      rw [actionDualModuleFunctor_μₗ]
      exact δₗ_unitality_inv F.toFunctor m)
    (fun c c' F m => by
      -- The same bundled-functor boundary requires exposing both chosen dual lineators.
      change (μₗ (actionDualModuleFunctor R M c).toFunctor F (c' ⊙ₗ m) ≫
          c ⊴ₗ μₗ (actionDualModuleFunctor R M c').toFunctor F m) ≫
          (αₗ c c' (F.toFunctor.obj m)).inv = F.toFunctor.map (αₗ c c' m).inv ≫
            μₗ (actionDualModuleFunctor R M (c ⊗ c')).toFunctor F m
      simp only [actionDualModuleFunctor_μₗ]
      -- The field keeps the first two arrows left-associated; `rw` cannot change that shape
      -- across its dependent endpoints, so compose the explicit associativity equality.
      exact (Category.assoc _ _ _).trans (δₗ_associativity_inv F.toFunctor c c' m))

noncomputable instance instMonoidalToDoubleDual : (toDoubleDual R C M).Monoidal :=
  (toDoubleDualCoreMonoidal R C M).toMonoidal

variable {R C M}

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The unit of the canonical functor is the inverse action unitor. -/
@[simp] theorem toDoubleDual_ε_val_app (m : M) :
    (ε (toDoubleDual R C M)).val.app m = (λₗ m).inv := by
  rw [instMonoidalToDoubleDual,
    Functor.CoreMonoidal.toMonoidal_toLaxMonoidal,
    Functor.CoreMonoidal.toLaxMonoidal_ε]
  apply curriedModuleActionCoreMonoidal_εIso_hom_val_app

/-- The tensorator of the canonical functor is the inverse action associator. -/
@[simp] theorem toDoubleDual_μ_val_app (c c' : C) (m : M) :
    (μ (toDoubleDual R C M) c c').val.app m = (αₗ c c' m).inv := by
  rw [instMonoidalToDoubleDual,
    Functor.CoreMonoidal.toMonoidal_toLaxMonoidal,
    Functor.CoreMonoidal.toLaxMonoidal_μ]
  apply curriedModuleActionCoreMonoidal_μIso_hom_val_app

/-- The inverse unit of the canonical functor is the action unitor. -/
@[simp] theorem toDoubleDual_η_val_app (m : M) :
    (η (toDoubleDual R C M)).val.app m = (λₗ m).hom := by
  rw [instMonoidalToDoubleDual,
    Functor.CoreMonoidal.toMonoidal_toOplaxMonoidal,
    Functor.CoreMonoidal.toOplaxMonoidal_η]
  apply curriedModuleActionCoreMonoidal_εIso_inv_val_app

/-- The inverse tensorator of the canonical functor is the action associator. -/
@[simp] theorem toDoubleDual_δ_val_app (c c' : C) (m : M) :
    (δ (toDoubleDual R C M) c c').val.app m = (αₗ c c' m).hom := by
  rw [instMonoidalToDoubleDual,
    Functor.CoreMonoidal.toMonoidal_toOplaxMonoidal,
    Functor.CoreMonoidal.toOplaxMonoidal_δ]
  apply curriedModuleActionCoreMonoidal_μIso_inv_val_app

end DoubleDual

end TauCeti
