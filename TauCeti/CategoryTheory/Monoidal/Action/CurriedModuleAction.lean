/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.End
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor
public import TauCeti.CategoryTheory.Monoidal.Functor.LiftFaithful

/-!
# Lifting a curried action to module endofunctors

An action of `C` on `M` lifts to module endofunctors for another action of `D` when its
functors, action transformations, inverse unitor and inverse associator are `D`-linear.
`curriedModuleAction` and `curriedModuleActionCoreMonoidal` share the underlying functor
and the monoidal coherence of alpha-induction and the double-dual comparison.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear

variable (R : Type*) [Semiring R] (C D : Type*) [Category* C] [MonoidalCategory C]
  [Category* D] [MonoidalCategory D] (M : Type*) [Category* M] [Preadditive M] [Linear R M]
  [MonoidalLeftAction C M] [MonoidalLeftAction D M]
  [∀ c : C, (actionLeft M c).Additive] [∀ c : C, (actionLeft M c).Linear R]
  (L : ∀ c : C, (actionLeft M c).LeftLinear D)
  (hmap : ∀ {c c' : C} (f : c ⟶ c'),
    letI := L c
    letI := L c'
    NatTrans.IsLeftLinear ((curriedAction C M).map f) D)

/-- Lift the curried `C`-action to `D`-module endofunctors using the given lineators. -/
@[expose] def curriedModuleAction : C ⥤ ModuleFunctor R D M M where
  obj c := ⟨actionLeft M c, inferInstance, inferInstance, L c⟩
  map f := ⟨(curriedAction C M).map f, hmap f⟩
  map_id c := ModuleFunctor.hom_ext ((curriedAction C M).map_id c)
  map_comp f g := ModuleFunctor.hom_ext ((curriedAction C M).map_comp f g)

variable {R C D M L hmap}

/-- The underlying functor of the lifted action at `c` is the action functor of `c`. -/
@[simp] theorem curriedModuleAction_obj_toFunctor (c : C) :
    ((curriedModuleAction R C D M L hmap).obj c).toFunctor = actionLeft M c := (rfl)

/-- The lax lineator at `c` is the one supplied by `L c`. -/
@[simp] theorem curriedModuleAction_obj_μₗ (c : C) (d : D) (m : M) :
    letI := L c
    Functor.LaxLeftLinear.μₗ ((curriedModuleAction R C D M L hmap).obj c).toFunctor d m =
      Functor.LaxLeftLinear.μₗ (actionLeft M c) d m := (rfl)

/-- The oplax lineator at `c` is the one supplied by `L c`. -/
@[simp] theorem curriedModuleAction_obj_δₗ (c : C) (d : D) (m : M) :
    letI := L c
    Functor.OplaxLeftLinear.δₗ ((curriedModuleAction R C D M L hmap).obj c).toFunctor d m =
      Functor.OplaxLeftLinear.δₗ (actionLeft M c) d m := (rfl)

/-- The lifted action sends a morphism to its action natural transformation. -/
@[simp] theorem curriedModuleAction_map_val {c c' : C} (f : c ⟶ c') :
    ((curriedModuleAction R C D M L hmap).map f).val = (curriedAction C M).map f := (rfl)

variable (R C D M L hmap)

/-- Forgetting the lineators of the lifted action recovers the curried action. -/
theorem curriedModuleAction_comp_forget :
    curriedModuleAction R C D M L hmap ⋙ ModuleFunctor.forget = curriedAction C M := (rfl)

attribute [local instance] endofunctorMonoidalCategory

/-- The composite with the curried evaluation action carries the original action's monoidal
structure. -/
instance curriedModuleActionCompMonoidal :
    (curriedModuleAction R C D M L hmap ⋙
      curriedActionMop (ModuleFunctor R D M M) M).Monoidal :=
  inferInstanceAs ((curriedActionMop C M).Monoidal)

/-- The inverse action unitor and associator give the monoidal structure of the lifted
curried action. The two compatibility hypotheses are precisely their `D`-linearity. -/
def curriedModuleActionCoreMonoidal
    (hunit : letI := L (𝟙_ C)
      ∀ (d : D) (m : M), (λₗ[C] (d ⊙ₗ m)).inv =
        d ⊴ₗ (λₗ[C] m).inv ≫ μₗ (actionLeft M (𝟙_ C)) d m)
    (htensor : ∀ (c c' : C),
      letI := L c
      letI := L c'
      letI := L (c ⊗ c')
      ∀ (d : D) (m : M),
        (μₗ (actionLeft M c) d (c' ⊙ₗ m) ≫ c ⊴ₗ μₗ (actionLeft M c') d m) ≫
          (αₗ c c' (d ⊙ₗ m)).inv = d ⊴ₗ (αₗ c c' m).inv ≫
            μₗ (actionLeft M (c ⊗ c')) d m) :
    (curriedModuleAction R C D M L hmap).CoreMonoidal := by
  let e : 𝟙_ (ModuleFunctor R D M M) ≅
      (curriedModuleAction R C D M L hmap).obj (𝟙_ C) :=
    ModuleFunctor.isoMk (actionUnitNatIso C M).symm ⟨fun d m => by
    rw [ModuleFunctor.tensorUnit_μₗ]
    change 𝟙 (d ⊙ₗ m) ≫ (λₗ[C] (d ⊙ₗ m)).inv =
      d ⊴ₗ (λₗ[C] m).inv ≫ μₗ (actionLeft M (𝟙_ C)) d m
    simpa only [Category.id_comp] using hunit d m⟩
  let m (c c' : C) :
      (curriedModuleAction R C D M L hmap).obj c ⊗
          (curriedModuleAction R C D M L hmap).obj c' ≅
        (curriedModuleAction R C D M L hmap).obj (c ⊗ c') := ModuleFunctor.isoMk
    (NatIso.ofComponents (fun x => (αₗ c c' x).symm) fun {x y} f => by
      change c ⊴ₗ c' ⊴ₗ f ≫ (αₗ c c' y).inv =
        (αₗ c c' x).inv ≫ (c ⊗ c') ⊴ₗ f
      simp) ⟨fun d x => by
        rw [ModuleFunctor.tensorObj_μₗ]
        exact htensor c c' d x⟩
  let i : curriedModuleAction R C D M L hmap ⋙
      curriedActionMop (ModuleFunctor R D M M) M ≅
        curriedModuleAction R C D M L hmap ⋙
          curriedActionMop (ModuleFunctor R D M M) M := Iso.refl _
  letI : (mopFunctor (M ⥤ M)).Faithful :=
    { map_injective :=
        (MonoidalOpposite.mopEquiv (M ⥤ M)).fullyFaithfulFunctor.map_injective }
  letI : (curriedActionMop (ModuleFunctor R D M M) M).Faithful := by
    rw [ModuleFunctor.curriedActionMop_evaluationAction]
    infer_instance
  exact Functor.CoreMonoidal.ofFaithful
    (W := curriedActionMop (ModuleFunctor R D M M) M)
    (G := curriedModuleAction R C D M L hmap ⋙
      curriedActionMop (ModuleFunctor R D M M) M)
    i e m
    (by
      apply MonoidalOpposite.hom_ext
      ext x
      change 𝟙 x ≫ (λₗ[C] x).inv ≫ 𝟙 _ = (λₗ[C] x).inv
      simp)
    (fun c c' => by
      dsimp [i]
      simp only [Category.comp_id, id_tensorHom_id, Category.id_comp]
      apply (MonoidalOpposite.mopEquiv (M ⥤ M)).fullyFaithfulInverse.map_injective
      ext x
      change 𝟙 _ ≫ (αₗ c c' x).inv = (αₗ c c' x).inv
      simp)


variable {R C D M L hmap}

/-- The unit of the core monoidal structure is the inverse action unitor. -/
@[simp] theorem curriedModuleActionCoreMonoidal_εIso_hom_val_app
    (hunit : letI := L (𝟙_ C)
      ∀ (d : D) (m : M), (λₗ[C] (d ⊙ₗ m)).inv =
        d ⊴ₗ (λₗ[C] m).inv ≫ μₗ (actionLeft M (𝟙_ C)) d m)
    (htensor : ∀ (c c' : C),
      letI := L c
      letI := L c'
      letI := L (c ⊗ c')
      ∀ (d : D) (m : M),
        (μₗ (actionLeft M c) d (c' ⊙ₗ m) ≫ c ⊴ₗ μₗ (actionLeft M c') d m) ≫
          (αₗ c c' (d ⊙ₗ m)).inv = d ⊴ₗ (αₗ c c' m).inv ≫
            μₗ (actionLeft M (c ⊗ c')) d m)
    (m : M) :
    (curriedModuleActionCoreMonoidal R C D M L hmap hunit htensor).εIso.hom.val.app m =
      (λₗ[C] m).inv := by
  rw [curriedModuleActionCoreMonoidal, Functor.CoreMonoidal.ofFaithful_εIso]
  rfl

/-- The inverse unit of the core monoidal structure is the action unitor. -/
@[simp] theorem curriedModuleActionCoreMonoidal_εIso_inv_val_app
    (hunit : letI := L (𝟙_ C)
      ∀ (d : D) (m : M), (λₗ[C] (d ⊙ₗ m)).inv =
        d ⊴ₗ (λₗ[C] m).inv ≫ μₗ (actionLeft M (𝟙_ C)) d m)
    (htensor : ∀ (c c' : C),
      letI := L c
      letI := L c'
      letI := L (c ⊗ c')
      ∀ (d : D) (m : M),
        (μₗ (actionLeft M c) d (c' ⊙ₗ m) ≫ c ⊴ₗ μₗ (actionLeft M c') d m) ≫
          (αₗ c c' (d ⊙ₗ m)).inv = d ⊴ₗ (αₗ c c' m).inv ≫
            μₗ (actionLeft M (c ⊗ c')) d m)
    (m : M) :
    (curriedModuleActionCoreMonoidal R C D M L hmap hunit htensor).εIso.inv.val.app m =
      (λₗ[C] m).hom := by
  rw [curriedModuleActionCoreMonoidal, Functor.CoreMonoidal.ofFaithful_εIso]
  rfl

/-- The tensorator of the core monoidal structure is the inverse action associator. -/
@[simp] theorem curriedModuleActionCoreMonoidal_μIso_hom_val_app
    (hunit : letI := L (𝟙_ C)
      ∀ (d : D) (m : M), (λₗ[C] (d ⊙ₗ m)).inv =
        d ⊴ₗ (λₗ[C] m).inv ≫ μₗ (actionLeft M (𝟙_ C)) d m)
    (htensor : ∀ (c c' : C),
      letI := L c
      letI := L c'
      letI := L (c ⊗ c')
      ∀ (d : D) (m : M),
        (μₗ (actionLeft M c) d (c' ⊙ₗ m) ≫ c ⊴ₗ μₗ (actionLeft M c') d m) ≫
          (αₗ c c' (d ⊙ₗ m)).inv = d ⊴ₗ (αₗ c c' m).inv ≫
            μₗ (actionLeft M (c ⊗ c')) d m)
    (c c' : C) (m : M) :
    ((curriedModuleActionCoreMonoidal R C D M L hmap hunit htensor).μIso c c').hom.val.app m =
      (αₗ c c' m).inv := by
  rw [curriedModuleActionCoreMonoidal, Functor.CoreMonoidal.ofFaithful_μIso]
  rfl

/-- The inverse tensorator of the core monoidal structure is the action associator. -/
@[simp] theorem curriedModuleActionCoreMonoidal_μIso_inv_val_app
    (hunit : letI := L (𝟙_ C)
      ∀ (d : D) (m : M), (λₗ[C] (d ⊙ₗ m)).inv =
        d ⊴ₗ (λₗ[C] m).inv ≫ μₗ (actionLeft M (𝟙_ C)) d m)
    (htensor : ∀ (c c' : C),
      letI := L c
      letI := L c'
      letI := L (c ⊗ c')
      ∀ (d : D) (m : M),
        (μₗ (actionLeft M c) d (c' ⊙ₗ m) ≫ c ⊴ₗ μₗ (actionLeft M c') d m) ≫
          (αₗ c c' (d ⊙ₗ m)).inv = d ⊴ₗ (αₗ c c' m).inv ≫
            μₗ (actionLeft M (c ⊗ c')) d m)
    (c c' : C) (m : M) :
    ((curriedModuleActionCoreMonoidal R C D M L hmap hunit htensor).μIso c c').inv.val.app m =
      (αₗ c c' m).hom := by
  rw [curriedModuleActionCoreMonoidal, Functor.CoreMonoidal.ofFaithful_μIso]
  rfl

end TauCeti
