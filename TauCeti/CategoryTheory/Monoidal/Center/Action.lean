/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Coherence
public import TauCeti.CategoryTheory.Monoidal.Action.CurriedModuleAction
public import TauCeti.CategoryTheory.Monoidal.Center.Basic

/-!
# The action of the Drinfeld centre by module endofunctors

Let a monoidal category `C` act on the left on a category `M`. For an object `X : C` with a
half-braiding `b`, the action functor `X ⊙ₗ -` commutes with the action of `C`: the lineator
`c ⊙ₗ X ⊙ₗ m ⟶ X ⊙ₗ c ⊙ₗ m` regroups to `(c ⊗ X) ⊙ₗ m`, moves `c` past `X` with the inverse
half-braiding `(b.β c)⁻¹ : c ⊗ X ⟶ X ⊗ c`, and regroups again. Its naturality, associativity and
unitality come
from those of the half-braiding (`CategoryTheory.HalfBraiding.monoidal_inv`,
`CategoryTheory.HalfBraiding.naturality_inv`, `CategoryTheory.HalfBraiding.β_tensorUnit_inv`),
so `X ⊙ₗ -` is left-linear (`CategoryTheory.HalfBraiding.actionLeftLeftLinear`). A morphism
commuting with half-braidings acts by a left-linear transformation.

For an `R`-linear action this gives a functor `CategoryTheory.Center.actionFunctor R C M` from the
Drinfeld centre to the monoidal category `ModuleFunctor R C M M` of module endofunctors (with
composition as tensor product), and it is monoidal, with tensorator and unit the inverse action
associator and unitor. It is the lift `TauCeti.curriedModuleAction` of the curried action of `C`
along the forgetful functor `Center.forget C`, whose monoidal structure
`TauCeti.curriedModuleActionCoreMonoidal` is shared with the canonical functor
`TauCeti.toDoubleDual`. For a braided category and the lift `Center.ofBraided`, the lineators are
those of the alpha-induction functor `TauCeti.alphaInductionMinus`; for the regular action of `C`
on itself the action functor of `Z` is tensoring on the left by `Z.1`. Nothing here uses a
braiding of `C`.

## Main declarations

* `CategoryTheory.HalfBraiding.actionLeftLeftLinear`: the left-linear structure on `X ⊙ₗ -`
  induced by a half-braiding on `X`, with characteristic lemmas for both lineators;
* `CategoryTheory.Center.actionModuleFunctor` and `CategoryTheory.Center.actionFunctor`: the
  action of the centre on `M` by module endofunctors, and its monoidal structure
  `CategoryTheory.Center.actionFunctorCoreMonoidal`.

## References

This construction generalises alpha-induction (`TauCeti.alphaInductionMinus`) from a braiding
to a half-braiding.

* A. Davydov, D. Nikshych, *The Picard crossed module of a braided tensor category*,
  Algebra Number Theory 7 (2013), arXiv:1202.0061, §2.9 (alpha-induction).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace CategoryTheory.HalfBraiding

variable {C : Type*} [Category C] [MonoidalCategory C] {M : Type*} [Category M]
  [MonoidalLeftAction C M]

section Lineator

variable {X : C} (b : HalfBraiding X)

/-- The lineator `c ⊙ₗ X ⊙ₗ m ⟶ X ⊙ₗ c ⊙ₗ m` moving `c` past `X` with `(b.β c)⁻¹`. -/
private def actionLineator (c : C) (m : M) : c ⊙ₗ X ⊙ₗ m ⟶ X ⊙ₗ c ⊙ₗ m :=
  (αₗ c X m).inv ≫ (b.β c).inv ⊵ₗ m ≫ (αₗ X c m).hom

/-- The inverse of `actionLineator`, moving `c` back with the half-braiding. -/
private def actionLineatorInv (c : C) (m : M) : X ⊙ₗ c ⊙ₗ m ⟶ c ⊙ₗ X ⊙ₗ m :=
  (αₗ X c m).inv ≫ (b.β c).hom ⊵ₗ m ≫ (αₗ c X m).hom

/-- The lineator is natural in the acting object. -/
private theorem actionLineator_naturality_left {c c' : C} (f : c ⟶ c') (m : M) :
    f ⊵ₗ (X ⊙ₗ m) ≫ actionLineator b c' m = actionLineator b c m ≫ X ⊴ₗ f ⊵ₗ m := by
  unfold actionLineator
  rw [actionHomRight_actionHomLeft, actionHomLeft_action_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc,
    naturality_inv]

/-- The lineator is natural in the module object. -/
private theorem actionLineator_naturality_right (c : C) {m m' : M} (f : m ⟶ m') :
    c ⊴ₗ X ⊴ₗ f ≫ actionLineator b c m' = actionLineator b c m ≫ X ⊴ₗ c ⊴ₗ f := by
  unfold actionLineator
  have h₁ := actionAssocIso_inv_naturality (𝟙 c) (𝟙 X) f
  have h₂ := actionAssocIso_hom_naturality (𝟙 X) (𝟙 c) f
  simp only [id_actionHom, id_tensorHom_id] at h₁ h₂
  rw [reassoc_of% h₁, action_exchange_assoc, h₂]
  simp only [Category.assoc]

/-- The lineator at a tensor product is the composite of the factor lineators up to associators. -/
private theorem actionLineator_associativity (c c' : C) (m : M) :
    actionLineator b (c ⊗ c') m ≫ X ⊴ₗ (αₗ c c' m).hom =
      (αₗ c c' (X ⊙ₗ m)).hom ≫ c ⊴ₗ actionLineator b c' m ≫
        actionLineator b c (c' ⊙ₗ m) := by
  -- Left: expand the trailing action associator by the action pentagon.
  have hL : (αₗ X (c ⊗ c') m).hom ≫ X ⊴ₗ (αₗ c c' m).hom =
      (α_ X c c').inv ⊵ₗ m ≫ (αₗ (X ⊗ c) c' m).hom ≫ (αₗ X c (c' ⊙ₗ m)).hom := by
    rw [← associator_actionHom, inv_hom_actionHomLeft_assoc]
  simp only [actionLineator, Category.assoc, actionHomRight_comp]
  -- Left: apply that pentagon; right: move the half-braiding through the action associator.
  rw [hL, actionHomLeft_action]
  -- Right: the action pentagon gives the common leading inverse associator.
  rw [← associator_actionHom_hom_inv_assoc]
  -- Right: transport the second half-braiding through the action.
  rw [actionHomRight_actionHomLeft_assoc, Iso.hom_inv_id_assoc]
  simp only [Category.assoc]
  -- Right: expand the remaining action pentagon before applying the half-braiding hexagon.
  rw [← associator_actionHom_inv_hom_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, monoidal_inv, comp_actionHomLeft,
    hom_inv_actionHomLeft_assoc]

/-- The lineator at the tensor unit is compatible with the action unitors. -/
private theorem actionLineator_unitality (m : M) :
    (λₗ (X ⊙ₗ m)).hom = actionLineator b (𝟙_ C) m ≫ X ⊴ₗ (λₗ m).hom := by
  unfold actionLineator
  simp [rightUnitor_inv_actionHom]

/-- The inverse lineator is a right inverse of the lineator. -/
private theorem actionLineator_hom_inv (c : C) (m : M) :
    actionLineator b c m ≫ actionLineatorInv b c m = 𝟙 _ := by
  unfold actionLineator actionLineatorInv
  simp

/-- The inverse lineator is a left inverse of the lineator. -/
private theorem actionLineator_inv_hom (c : C) (m : M) :
    actionLineatorInv b c m ≫ actionLineator b c m = 𝟙 _ := by
  unfold actionLineator actionLineatorInv
  simp

/-- A morphism commuting with half-braidings commutes with the lineators. -/
private theorem actionLineator_comp_actionHomLeft {Y : C} (b' : HalfBraiding Y) (f : X ⟶ Y)
    (hf : ∀ U, f ▷ U ≫ (b'.β U).hom = (b.β U).hom ≫ U ◁ f) (c : C) (m : M) :
    actionLineator b c m ≫ f ⊵ₗ (c ⊙ₗ m) = c ⊴ₗ f ⊵ₗ m ≫ actionLineator b' c m := by
  have hf' : c ◁ f ≫ (b'.β c).inv = (b.β c).inv ≫ f ▷ c := by
    rw [Iso.comp_inv_eq, Category.assoc, hf, Iso.inv_hom_id_assoc]
  unfold actionLineator
  rw [actionHomRight_actionHomLeft, actionHomLeft_action]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc, hf']

/-- Compatibility of the lineators with tensor products, for a half-braiding `γ` on `X ⊗ Y` whose
inverse is computed from those of `b` and `b'` as in the centre. -/
private theorem actionLineator_tensor {Y : C} (b' : HalfBraiding Y) (γ : HalfBraiding (X ⊗ Y))
    (hγ : ∀ c, (γ.β c).inv = (α_ c X Y).inv ≫ (b.β c).inv ▷ Y ≫ (α_ X c Y).hom ≫
      X ◁ (b'.β c).inv ≫ (α_ X Y c).inv) (c : C) (m : M) :
    actionLineator b c (Y ⊙ₗ m) ≫ X ⊴ₗ actionLineator b' c m ≫ (αₗ X Y (c ⊙ₗ m)).inv =
      c ⊴ₗ (αₗ X Y m).inv ≫ actionLineator γ c m := by
  unfold actionLineator
  -- Right: expand the inverse action associator using the action pentagon.
  have h : c ⊴ₗ (αₗ X Y m).inv = (αₗ c X (Y ⊙ₗ m)).inv ≫ (αₗ (c ⊗ X) Y m).inv ≫
      (α_ c X Y).hom ⊵ₗ m ≫ (αₗ c (X ⊗ Y) m).hom := by
    rw [associator_actionHom_hom_inv]
    simp
  rw [h]
  simp only [Category.assoc, actionHomRight_comp, actionHomLeft_action]
  -- Left: the pentagon transports the two half-braidings into morphisms acting on `m`.
  rw [← associator_actionHom_hom_inv_assoc X c Y m, Iso.hom_inv_id_assoc,
    actionHomRight_actionHomLeft_assoc, Iso.hom_inv_id_assoc]
  -- Left: expand the trailing pentagon, then substitute the tensor half-braiding formula.
  rw [← associator_actionHom_inv_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hγ, comp_actionHomLeft,
    hom_inv_actionHomLeft_assoc]

/-- Compatibility of the lineator of a half-braiding on the unit given by the unitors. -/
private theorem actionLineator_tensorUnit (γ : HalfBraiding (𝟙_ C))
    (hγ : ∀ c, (γ.β c).inv = (ρ_ c).hom ≫ (λ_ c).inv) (c : C) (m : M) :
    (λₗ (c ⊙ₗ m)).inv = c ⊴ₗ (λₗ m).inv ≫ actionLineator γ c m := by
  unfold actionLineator
  simp [hγ, leftUnitor_inv_actionHom]

end Lineator

section LeftLinear

variable (M) {X : C} (b : HalfBraiding X)

/-- The lax left-linear structure on `actionLeft M X` from the inverse half-braiding. -/
@[instance_reducible] private def actionLeftLaxLeftLinear : (actionLeft M X).LaxLeftLinear C where
  μₗ c m := actionLineator b c m
  μₗ_naturality_left f m := actionLineator_naturality_left b f m
  μₗ_naturality_right c _ _ f := actionLineator_naturality_right b c f
  μₗ_associativity c c' m := actionLineator_associativity b c c' m
  μₗ_unitality m := actionLineator_unitality b m

/-- The lax lineator is invertible, with the explicit half-braiding inverse lineator. -/
private theorem isIso_actionLeftLaxLeftLinear_μₗ :
    letI := actionLeftLaxLeftLinear M b
    ∀ (c : C) (m : M), IsIso (Functor.LaxLeftLinear.μₗ (actionLeft M X) c m) := fun c m =>
  ⟨⟨actionLineatorInv b c m, actionLineator_hom_inv b c m, actionLineator_inv_hom b c m⟩⟩

/-- The left-linear structure on the action functor `X ⊙ₗ -` for a half-braiding `b` on `X`.
The lax lineator uses `(b.β c).inv` to move `c ⊗ X` to `X ⊗ c`, and the oplax lineator
uses `(b.β c).hom` to move back. -/
@[instance_reducible] noncomputable def actionLeftLeftLinear : (actionLeft M X).LeftLinear C :=
  letI := actionLeftLaxLeftLinear M b
  haveI := isIso_actionLeftLaxLeftLinear_μₗ M b
  Functor.LeftLinear.ofLaxLeftLinear (C := C) (actionLeft M X)

variable {M} in
/-- The lax lineator of `actionLeftLeftLinear M b` moves `c` past `X` with `(b.β c)⁻¹`. -/
@[simp] theorem actionLeftLeftLinear_μₗ (c : C) (m : M) :
    letI := actionLeftLeftLinear M b
    Functor.LaxLeftLinear.μₗ (actionLeft M X) c m =
      (αₗ c X m).inv ≫ (b.β c).inv ⊵ₗ m ≫ (αₗ X c m).hom :=
  letI := actionLeftLaxLeftLinear M b
  haveI := isIso_actionLeftLaxLeftLinear_μₗ M b
  Functor.LeftLinear.ofLaxLeftLinear_μₗ (C := C) (actionLeft M X) c m

variable {M} in
/-- The oplax lineator moves the acting object back with the half-braiding. -/
@[simp] theorem actionLeftLeftLinear_δₗ (c : C) (m : M) :
    letI := actionLeftLeftLinear M b
    Functor.OplaxLeftLinear.δₗ (actionLeft M X) c m =
      (αₗ X c m).inv ≫ (b.β c).hom ⊵ₗ m ≫ (αₗ c X m).hom :=
  letI := actionLeftLaxLeftLinear M b
  haveI := isIso_actionLeftLaxLeftLinear_μₗ M b
  (Functor.LeftLinear.ofLaxLeftLinear_δₗ (C := C) (actionLeft M X) c m).trans
    (IsIso.inv_eq_of_hom_inv_id (actionLineator_hom_inv b c m))

/-- A morphism commuting with half-braidings induces a left-linear transformation of action
functors, for any monoidal left action. -/
theorem isLeftLinear_curriedAction_map {Y : C} (b' : HalfBraiding Y) (f : X ⟶ Y)
    (hf : ∀ U, f ▷ U ≫ (b'.β U).hom = (b.β U).hom ≫ U ◁ f) :
    letI := actionLeftLeftLinear M b
    letI := actionLeftLeftLinear M b'
    NatTrans.IsLeftLinear (F₁ := actionLeft M X) (F₂ := actionLeft M Y)
      ((curriedAction C M).map f) C :=
  letI := actionLeftLeftLinear M b
  letI := actionLeftLeftLinear M b'
  ⟨fun c m => by
    rw [curriedAction_map_app, curriedAction_map_app, actionLeftLeftLinear_μₗ,
      actionLeftLeftLinear_μₗ]
    exact actionLineator_comp_actionHomLeft b b' f hf c m⟩

end LeftLinear

end CategoryTheory.HalfBraiding

namespace CategoryTheory.Center

open TauCeti

variable (R : Type*) [Semiring R] (C : Type*) [Category C] [MonoidalCategory C]
  (M : Type*) [Category M] [Preadditive M] [Linear R M]
  [MonoidalLeftAction C M] [∀ X : C, (actionLeft M X).Additive]
  [∀ X : C, (actionLeft M X).Linear R]

variable {C} in
/-- The action functor `Z.1 ⊙ₗ -` of a central object `Z`, as a module endofunctor of `M`.
Its lax lineator moves the acting object past `Z.1` with the inverse half-braiding, and its
oplax lineator moves back with the half-braiding. -/
@[expose] noncomputable def actionModuleFunctor (Z : Center C) : ModuleFunctor R C M M where
  toFunctor := actionLeft M Z.1
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear := HalfBraiding.actionLeftLeftLinear M Z.2

variable {C M} in
/-- The underlying functor of `actionModuleFunctor R M Z` is the action of `Z.1`. -/
@[simp] theorem actionModuleFunctor_toFunctor (Z : Center C) :
    (actionModuleFunctor R M Z).toFunctor = actionLeft M Z.1 := (rfl)

variable {C M} in
/-- The lineator of `actionModuleFunctor R M Z` moves the acting object past `Z.1` with the
inverse half-braiding. -/
@[simp] theorem actionModuleFunctor_μₗ (Z : Center C) (c : C) (m : M) :
    Functor.LaxLeftLinear.μₗ (actionModuleFunctor R M Z).toFunctor c m =
      (αₗ c Z.1 m).inv ≫ (Z.2.β c).inv ⊵ₗ m ≫ (αₗ Z.1 c m).hom :=
  HalfBraiding.actionLeftLeftLinear_μₗ Z.2 c m

variable {C M} in
/-- The oplax lineator of the central module functor moves back with the half-braiding. -/
@[simp] theorem actionModuleFunctor_δₗ (Z : Center C) (c : C) (m : M) :
    Functor.OplaxLeftLinear.δₗ (actionModuleFunctor R M Z).toFunctor c m =
      (αₗ Z.1 c m).inv ≫ (Z.2.β c).hom ⊵ₗ m ≫ (αₗ c Z.1 m).hom :=
  HalfBraiding.actionLeftLeftLinear_δₗ Z.2 c m

/-- The functor from the Drinfeld centre to the module endofunctors of `M`, sending `Z` to the
action of `Z.1` and a morphism of the centre to the induced transformation of action functors. -/
@[expose] noncomputable def actionFunctor : Center C ⥤ ModuleFunctor R C M M :=
  curriedModuleAction R C C M (Center.forget C) (fun Z => HalfBraiding.actionLeftLeftLinear M Z.2)
    (fun Z Z' f => HalfBraiding.isLeftLinear_curriedAction_map M Z.2 Z'.2 f.f f.comm)

variable {C M} in
/-- The central action sends `Z` to the action functor of `Z.1` with its central lineators. -/
@[simp] theorem actionFunctor_obj (Z : Center C) :
    (actionFunctor R C M).obj Z = actionModuleFunctor R M Z := (rfl)

variable {C M} in
/-- The central action sends a morphism `f` of the centre to `f.f ⊵ₗ -`. -/
@[simp] theorem actionFunctor_map_val {Z Z' : Center C} (f : Z ⟶ Z') :
    ((actionFunctor R C M).map f).val = (curriedAction C M).map f.f := (rfl)

/-- Forgetting lineators recovers the curried action of the underlying centre object. -/
theorem actionFunctor_comp_forget :
    actionFunctor R C M ⋙ ModuleFunctor.forget = Center.forget C ⋙ curriedAction C M := (rfl)

/-- The monoidal structure of the central action: its tensorator and unit are the inverse action
associator and unitor. -/
noncomputable def actionFunctorCoreMonoidal : (actionFunctor R C M).CoreMonoidal :=
  curriedModuleActionCoreMonoidal R C C M (Center.forget C)
    (fun Z => HalfBraiding.actionLeftLeftLinear M Z.2)
    (fun Z Z' f => HalfBraiding.isLeftLinear_curriedAction_map M Z.2 Z'.2 f.f f.comm)
    (fun c m => by
      -- The unit `ε (Center.forget C)` is `𝟙 (𝟙_ C)` by definition, and the chosen lineator at
      -- the unit is that of the bundled functor `actionModuleFunctor R M (𝟙_ (Center C))`. These
      -- unfold only at default transparency, so the equation is proved with its own objects and
      -- matched with the goal up to that unfolding.
      have h : (λₗ (c ⊙ₗ m)).inv ≫ 𝟙 (𝟙_ C) ⊵ₗ (c ⊙ₗ m) = c ⊴ₗ ((λₗ m).inv ≫ 𝟙 (𝟙_ C) ⊵ₗ m) ≫
          Functor.LaxLeftLinear.μₗ (actionModuleFunctor R M (𝟙_ (Center C))).toFunctor c m := by
        simp only [id_actionHomLeft, Category.comp_id, actionModuleFunctor_μₗ]
        exact HalfBraiding.actionLineator_tensorUnit _ (fun c ↦ by simp) c m
      exact h)
    (fun Z Z' c m => by
      -- As for the unit: the tensorator `μ (Center.forget C) Z Z'` is `𝟙 (Z.1 ⊗ Z'.1)` by
      -- definition, and the chosen lineators are those of the bundled functors
      -- `actionModuleFunctor R M Z`.
      -- The ascriptions keep the objects of the identity composites as `(Z.1 ⊗ Z'.1) ⊙ₗ _`, so
      -- that `Category.comp_id` matches them.
      have h : (Functor.LaxLeftLinear.μₗ (actionModuleFunctor R M Z).toFunctor c (Z'.1 ⊙ₗ m) ≫
          Z.1 ⊴ₗ Functor.LaxLeftLinear.μₗ (actionModuleFunctor R M Z').toFunctor c m) ≫
          ((αₗ Z.1 Z'.1 (c ⊙ₗ m)).inv ≫ 𝟙 (Z.1 ⊗ Z'.1) ⊵ₗ (c ⊙ₗ m) :
            _ ⟶ (Z.1 ⊗ Z'.1) ⊙ₗ c ⊙ₗ m) =
          c ⊴ₗ ((αₗ Z.1 Z'.1 m).inv ≫ 𝟙 (Z.1 ⊗ Z'.1) ⊵ₗ m : _ ⟶ (Z.1 ⊗ Z'.1) ⊙ₗ m) ≫
            Functor.LaxLeftLinear.μₗ (actionModuleFunctor R M (Z ⊗ Z')).toFunctor c m := by
        simp only [id_actionHomLeft, Category.comp_id, actionModuleFunctor_μₗ]
        -- `rw [Category.assoc]` does not unfold the private lineator of `HalfBraiding`; explicit
        -- transitivity applies associativity at default transparency before the lineator law.
        exact (Category.assoc _ _ _).trans
          (HalfBraiding.actionLineator_tensor Z.2 Z'.2 (Z ⊗ Z').2 (fun c ↦ by simp) c m)
      exact h)

noncomputable instance instMonoidalActionFunctor : (actionFunctor R C M).Monoidal :=
  (actionFunctorCoreMonoidal R C M).toMonoidal

open Functor.LaxMonoidal in
variable {C M} in
/-- The tensorator of the central action is the inverse action associator. -/
@[simp] theorem actionFunctor_μ_val_app (Z Z' : Center C) (m : M) :
    (μ (actionFunctor R C M) Z Z').val.app m = (αₗ Z.1 Z'.1 m).inv := by
  rw [instMonoidalActionFunctor, Functor.CoreMonoidal.toMonoidal_toLaxMonoidal,
    Functor.CoreMonoidal.toLaxMonoidal_μ]
  -- The tensorator of `Center.forget C` is an identity by definition, which acts trivially.
  exact ((curriedModuleActionCoreMonoidal_μIso_hom_val_app _ _ Z Z' m).trans
    ((αₗ Z.1 Z'.1 m).inv ≫= id_actionHomLeft (Z.1 ⊗ Z'.1) m)).trans (Category.comp_id _)

open Functor.LaxMonoidal in
variable {C M} in
/-- The unit of the central action is the inverse action unitor. -/
@[simp] theorem actionFunctor_ε_val_app (m : M) :
    (ε (actionFunctor R C M)).val.app m = (λₗ m).inv := by
  rw [instMonoidalActionFunctor, Functor.CoreMonoidal.toMonoidal_toLaxMonoidal,
    Functor.CoreMonoidal.toLaxMonoidal_ε]
  -- The unit of `Center.forget C` is an identity by definition, which acts trivially.
  exact ((curriedModuleActionCoreMonoidal_εIso_hom_val_app _ _ m).trans
    ((λₗ m).inv ≫= id_actionHomLeft (𝟙_ C) m)).trans (Category.comp_id _)

open Functor.OplaxMonoidal in
variable {C M} in
/-- The inverse tensorator of the central action is the action associator. -/
@[simp] theorem actionFunctor_δ_val_app (Z Z' : Center C) (m : M) :
    (δ (actionFunctor R C M) Z Z').val.app m = (αₗ Z.1 Z'.1 m).hom := by
  rw [instMonoidalActionFunctor, Functor.CoreMonoidal.toMonoidal_toOplaxMonoidal,
    Functor.CoreMonoidal.toOplaxMonoidal_δ]
  -- The inverse tensorator of `Center.forget C` is an identity by definition, which acts
  -- trivially.
  exact ((curriedModuleActionCoreMonoidal_μIso_inv_val_app _ _ Z Z' m).trans
    (id_actionHomLeft (Z.1 ⊗ Z'.1) m =≫ (αₗ Z.1 Z'.1 m).hom)).trans (Category.id_comp _)

open Functor.OplaxMonoidal in
variable {C M} in
/-- The counit of the central action is the action unitor. -/
@[simp] theorem actionFunctor_η_val_app (m : M) :
    (η (actionFunctor R C M)).val.app m = (λₗ m).hom := by
  rw [instMonoidalActionFunctor, Functor.CoreMonoidal.toMonoidal_toOplaxMonoidal,
    Functor.CoreMonoidal.toOplaxMonoidal_η]
  -- The counit of `Center.forget C` is an identity by definition, which acts trivially.
  exact ((curriedModuleActionCoreMonoidal_εIso_inv_val_app _ _ m).trans
    (id_actionHomLeft (𝟙_ C) m =≫ (λₗ m).hom)).trans (Category.id_comp _)

end CategoryTheory.Center

end
