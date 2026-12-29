/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.CurriedModuleAction

/-!
# The action of the dual category and the canonical functor to the double dual

Let `M` be a left module category over a monoidal category `C`, and let
`D = ModuleFunctor R C M M` be the monoidal category of module endofunctors of `M`, with tensor
product `F ⊗ G = G ⋙ F`. Then `D` acts on the left on `M` by evaluation, `F ⊙ₗ m = F m`, with
identity associator and unitor; this is the instance `TauCeti.ModuleFunctor.evaluationAction`,
imported from `TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.Basic`.

For an object `c` of `C`, the action functor `c ⊙ₗ -` is then a module endofunctor of `M` for the
action of `D`: its lineator at a module functor `F`, from `F (c ⊙ₗ m)` to `c ⊙ₗ F m`, is the
oplax lineator of `F`. This gives the canonical functor `C ⥤ ModuleFunctor R D M M` to the
module endofunctors over the dual category, which is monoidal with tensorator the inverse action
associator. It is the lift `TauCeti.curriedModuleAction` of the curried action of `C`, with
the identity of `C` as the restricting functor.

## Main definitions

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
    -- The evaluation action's identity associator and its action on morphisms by `F.map`, and
    -- the underlying functor of the tensor product `F ⊗ G`, unfold only at default
    -- transparency, so `rw` cannot reach them; restate the goal with these components first.
    change δₗ (F ⊗ G).toFunctor c m ≫ c ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ F.toFunctor.map (δₗ G.toFunctor c m) ≫ δₗ F.toFunctor c (G.toFunctor.obj m)
    rw [ModuleFunctor.tensorObj_δₗ]
    simp
  μₗ_unitality m := by
    -- The evaluation action's identity unitor unfolds only at default transparency, so `rw`
    -- cannot reach it; expose it while keeping the tensor-unit oplax lineator visible.
    change 𝟙 (c ⊙ₗ m) =
      δₗ (𝟙_ (ModuleFunctor R C M M)).toFunctor c m ≫ c ⊴ₗ 𝟙 m
    rw [ModuleFunctor.tensorUnit_δₗ]
    -- The tensor-unit functor's value at `m` is `m` only after unfolding the tensor-unit
    -- wrapper; expose it so that `simp` can cancel both identities.
    change 𝟙 (c ⊙ₗ m) = 𝟙 (c ⊙ₗ m) ≫ c ⊴ₗ 𝟙 m
    simp

/-- The lineators of `actionLeftDualLaxLeftLinear` are invertible. -/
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
  curriedModuleAction R C (ModuleFunctor R C M M) M (𝟭 C) (actionLeftDualLeftLinear R M)
    (fun _ _ f => isLeftLinear_curriedAction_map_dual f)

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
  curriedModuleActionCoreMonoidal R C (ModuleFunctor R C M M) M (𝟭 C)
    (actionLeftDualLeftLinear R M) (fun _ _ f => isLeftLinear_curriedAction_map_dual f)
    (fun F m => by
      -- The unit `ε (𝟭 C)` is `𝟙 (𝟙_ C)` by definition. The evaluation action, its action on
      -- morphisms by `F.map` and the chosen dual lineator at `𝟙_ C` unfold only at default
      -- transparency, so `rw` cannot reach them; restate the goal with these components,
      -- through the bundled functor `actionDualModuleFunctor R M (𝟙_ C)`.
      change (λₗ (F.toFunctor.obj m)).inv ≫ 𝟙 (𝟙_ C) ⊵ₗ F.toFunctor.obj m =
        F.toFunctor.map ((λₗ m).inv ≫ 𝟙 (𝟙_ C) ⊵ₗ m) ≫
          μₗ (actionDualModuleFunctor R M (𝟙_ C)).toFunctor F m
      simp only [id_actionHomLeft, Category.comp_id, actionDualModuleFunctor_μₗ]
      exact δₗ_unitality_inv F.toFunctor m)
    (fun c c' F m => by
      -- As for the unit: the tensorator `μ (𝟭 C) c c'` is `𝟙 (c ⊗ c')` by definition, and the
      -- goal is restated through the bundled functors `actionDualModuleFunctor R M c`.
      change (μₗ (actionDualModuleFunctor R M c).toFunctor F (c' ⊙ₗ m) ≫
          c ⊴ₗ μₗ (actionDualModuleFunctor R M c').toFunctor F m) ≫
          (αₗ c c' (F.toFunctor.obj m)).inv ≫ 𝟙 (c ⊗ c') ⊵ₗ F.toFunctor.obj m =
        F.toFunctor.map ((αₗ c c' m).inv ≫ 𝟙 (c ⊗ c') ⊵ₗ m) ≫
          μₗ (actionDualModuleFunctor R M (c ⊗ c')).toFunctor F m
      simp only [actionDualModuleFunctor_μₗ]
      -- `change` takes the implicit objects of the composites from the wrapped goal, so
      -- `Category.comp_id` cannot match there; prove the equation with its own objects instead.
      have h : (δₗ F.toFunctor c (c' ⊙ₗ m) ≫ c ⊴ₗ δₗ F.toFunctor c' m) ≫
          (αₗ c c' (F.toFunctor.obj m)).inv ≫ 𝟙 (c ⊗ c') ⊵ₗ F.toFunctor.obj m =
          F.toFunctor.map ((αₗ c c' m).inv ≫ 𝟙 (c ⊗ c') ⊵ₗ m) ≫ δₗ F.toFunctor (c ⊗ c') m := by
        simp only [id_actionHomLeft, Category.comp_id, Category.assoc]
        exact δₗ_associativity_inv F.toFunctor c c' m
      exact h)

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
  -- The unit of `𝟭 C` is an identity by definition, which acts trivially.
  exact ((curriedModuleActionCoreMonoidal_εIso_hom_val_app _ _ m).trans
    ((λₗ m).inv ≫= id_actionHomLeft (𝟙_ C) m)).trans (Category.comp_id _)

/-- The tensorator of the canonical functor is the inverse action associator. -/
@[simp] theorem toDoubleDual_μ_val_app (c c' : C) (m : M) :
    (μ (toDoubleDual R C M) c c').val.app m = (αₗ c c' m).inv := by
  rw [instMonoidalToDoubleDual,
    Functor.CoreMonoidal.toMonoidal_toLaxMonoidal,
    Functor.CoreMonoidal.toLaxMonoidal_μ]
  -- The tensorator of `𝟭 C` is an identity by definition, which acts trivially.
  exact ((curriedModuleActionCoreMonoidal_μIso_hom_val_app _ _ c c' m).trans
    ((αₗ c c' m).inv ≫= id_actionHomLeft (c ⊗ c') m)).trans (Category.comp_id _)

/-- The inverse unit of the canonical functor is the action unitor. -/
@[simp] theorem toDoubleDual_η_val_app (m : M) :
    (η (toDoubleDual R C M)).val.app m = (λₗ m).hom := by
  rw [instMonoidalToDoubleDual,
    Functor.CoreMonoidal.toMonoidal_toOplaxMonoidal,
    Functor.CoreMonoidal.toOplaxMonoidal_η]
  -- The counit of `𝟭 C` is an identity by definition, which acts trivially.
  exact ((curriedModuleActionCoreMonoidal_εIso_inv_val_app _ _ m).trans
    (id_actionHomLeft (𝟙_ C) m =≫ (λₗ m).hom)).trans (Category.id_comp _)

/-- The inverse tensorator of the canonical functor is the action associator. -/
@[simp] theorem toDoubleDual_δ_val_app (c c' : C) (m : M) :
    (δ (toDoubleDual R C M) c c').val.app m = (αₗ c c' m).hom := by
  rw [instMonoidalToDoubleDual,
    Functor.CoreMonoidal.toMonoidal_toOplaxMonoidal,
    Functor.CoreMonoidal.toOplaxMonoidal_δ]
  -- The inverse tensorator of `𝟭 C` is an identity by definition, which acts trivially.
  exact ((curriedModuleActionCoreMonoidal_μIso_inv_val_app _ _ c c' m).trans
    (id_actionHomLeft (c ⊗ c') m =≫ (αₗ c c' m).hom)).trans (Category.id_comp _)

end DoubleDual

end TauCeti
