/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Coherence
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor

/-!
# Alpha-induction

Let `B` be a braided monoidal category acting on the left on a category `M`. For an object `X` of
`B`, the action functor `X ⊙ₗ -` commutes with the action of `B` up to the braiding: the lineator
`c ⊙ₗ X ⊙ₗ m ⟶ X ⊙ₗ c ⊙ₗ m` regroups to `(c ⊗ X) ⊙ₗ m`, applies `β_ c X`, and regroups again.
This makes `X ⊙ₗ -` a module endofunctor of `M`, and `X ↦ X ⊙ₗ -` a monoidal functor
`α⁺ : B ⥤ Fun_B(M, M)` into the module endofunctors of `M`, whose tensor product is composition.
Moving `c` past `X` with the inverse braiding `(β_ X c)⁻¹` instead gives the second
alpha-induction functor `α⁻`, which is `α⁺` for the reverse braiding; the two functors agree when
`B` is symmetric. Conventions in the literature differ by exchanging `α⁺` and `α⁻`.

For an invertible module category over a braided fusion category the two functors are
equivalences, and `(α⁻)⁻¹ ∘ α⁺` is the braided autoequivalence attached to it [Davydov–Nikshych];
this file constructs the two functors and their monoidal structures.

## Main definitions

* `MonoidalLeftAction.actionLeftLeftLinear M X`: the left-linear structure on `actionLeft M X`
  whose lineators are built from the braiding.
* `TauCeti.actionLeftModuleFunctor R M X`: the action functor of `X` as a module endofunctor.
* `TauCeti.alphaInductionPlus R B M : B ⥤ ModuleFunctor R B M M`, with its monoidal structure,
  whose tensorator and unit are the inverse action associator and unitor.
* `TauCeti.alphaInductionMinus R B M`: the same construction for the reverse braiding.

## References

* A. Davydov, D. Nikshych, *The Picard crossed module of a braided tensor category*,
  Algebra Number Theory 7 (2013), arXiv:1202.0061, §2.9.
-/

public section

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

open BraidedCategory

variable {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
  {M : Type*} [Category* M] [MonoidalLeftAction B M]

section Lineator

variable (X : B)

/-- The braiding lineator `c ⊙ₗ X ⊙ₗ m ⟶ X ⊙ₗ c ⊙ₗ m`, which moves `c` past `X` with `β_ c X`. -/
private def braidingLineator (c : B) (m : M) : c ⊙ₗ X ⊙ₗ m ⟶ X ⊙ₗ c ⊙ₗ m :=
  (αₗ c X m).inv ≫ (β_ c X).hom ⊵ₗ m ≫ (αₗ X c m).hom

@[reassoc] private theorem braidingLineator_naturality_left {c c' : B} (f : c ⟶ c') (m : M) :
    f ⊵ₗ (X ⊙ₗ m) ≫ braidingLineator X c' m = braidingLineator X c m ≫ X ⊴ₗ f ⊵ₗ m := by
  unfold braidingLineator
  rw [actionHomRight_actionHomLeft, actionHomLeft_action_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc,
    braiding_naturality_left]

@[reassoc] private theorem braidingLineator_naturality_right (c : B) {m m' : M} (f : m ⟶ m') :
    c ⊴ₗ X ⊴ₗ f ≫ braidingLineator X c m' = braidingLineator X c m ≫ X ⊴ₗ c ⊴ₗ f := by
  unfold braidingLineator
  have h₁ := actionAssocIso_inv_naturality (𝟙 c) (𝟙 X) f
  have h₂ := actionAssocIso_hom_naturality (𝟙 X) (𝟙 c) f
  simp only [id_actionHom, id_tensorHom_id] at h₁ h₂
  rw [reassoc_of% h₁, action_exchange_assoc, h₂]
  simp only [Category.assoc]

@[reassoc] private theorem braidingLineator_associativity (c c' : B) (m : M) :
    braidingLineator X (c ⊗ c') m ≫ X ⊴ₗ (αₗ c c' m).hom =
      (αₗ c c' (X ⊙ₗ m)).hom ≫ c ⊴ₗ braidingLineator X c' m ≫
        braidingLineator X c (c' ⊙ₗ m) := by
  have hL : (αₗ X (c ⊗ c') m).hom ≫ X ⊴ₗ (αₗ c c' m).hom =
      (α_ X c c').inv ⊵ₗ m ≫ (αₗ (X ⊗ c) c' m).hom ≫ (αₗ X c (c' ⊙ₗ m)).hom := by
    rw [← associator_actionHom, inv_hom_actionHomLeft_assoc]
  simp only [braidingLineator, Category.assoc, actionHomRight_comp]
  rw [hL, actionHomLeft_action, ← associator_actionHom_hom_inv_assoc,
    actionHomRight_actionHomLeft_assoc, Iso.hom_inv_id_assoc]
  simp only [Category.assoc]
  rw [← associator_actionHom_inv_hom_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, braiding_tensor_left_hom, comp_actionHomLeft,
    hom_inv_actionHomLeft_assoc]

private theorem braidingLineator_unitality (m : M) :
    (λₗ (X ⊙ₗ m)).hom = braidingLineator X (𝟙_ B) m ≫ X ⊴ₗ (λₗ m).hom := by
  unfold braidingLineator
  simp [braiding_tensorUnit_left, rightUnitor_inv_actionHom]

private theorem braidingLineator_comp_actionHomLeft {Y : B} (f : X ⟶ Y) (c : B) (m : M) :
    braidingLineator X c m ≫ f ⊵ₗ (c ⊙ₗ m) = c ⊴ₗ f ⊵ₗ m ≫ braidingLineator Y c m := by
  unfold braidingLineator
  rw [actionHomRight_actionHomLeft, actionHomLeft_action]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc,
    braiding_naturality_right]

private theorem braidingLineator_tensor (Y c : B) (m : M) :
    (braidingLineator X c (Y ⊙ₗ m) ≫ X ⊴ₗ braidingLineator Y c m) ≫ (αₗ X Y (c ⊙ₗ m)).inv =
      c ⊴ₗ (αₗ X Y m).inv ≫ braidingLineator (X ⊗ Y) c m := by
  unfold braidingLineator
  have h : c ⊴ₗ (αₗ X Y m).inv = (αₗ c X (Y ⊙ₗ m)).inv ≫ (αₗ (c ⊗ X) Y m).inv ≫
      (α_ c X Y).hom ⊵ₗ m ≫ (αₗ c (X ⊗ Y) m).hom := by
    rw [associator_actionHom_hom_inv]
    simp
  rw [h]
  simp only [Category.assoc, actionHomRight_comp, actionHomLeft_action]
  rw [← associator_actionHom_hom_inv_assoc X c Y m, Iso.hom_inv_id_assoc,
    actionHomRight_actionHomLeft_assoc, Iso.hom_inv_id_assoc,
    ← associator_actionHom_inv_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, braiding_tensor_right_hom, comp_actionHomLeft,
    hom_inv_actionHomLeft_assoc]

private theorem braidingLineator_tensorUnit (c : B) (m : M) :
    𝟙 (c ⊙ₗ m) ≫ (λₗ (c ⊙ₗ m)).inv = c ⊴ₗ (λₗ m).inv ≫ braidingLineator (𝟙_ B) c m := by
  unfold braidingLineator
  simp [braiding_tensorUnit_right, leftUnitor_inv_actionHom]

/-- The inverse of the braiding lineator, which moves `c` back past `X` with `(β_ c X).inv`. -/
private def braidingLineatorInv (c : B) (m : M) : X ⊙ₗ c ⊙ₗ m ⟶ c ⊙ₗ X ⊙ₗ m :=
  (αₗ X c m).inv ≫ (β_ c X).inv ⊵ₗ m ≫ (αₗ c X m).hom

@[reassoc] private theorem braidingLineator_hom_inv (c : B) (m : M) :
    braidingLineator X c m ≫ braidingLineatorInv X c m = 𝟙 _ := by
  unfold braidingLineator braidingLineatorInv
  simp

@[reassoc] private theorem braidingLineator_inv_hom (c : B) (m : M) :
    braidingLineatorInv X c m ≫ braidingLineator X c m = 𝟙 _ := by
  unfold braidingLineator braidingLineatorInv
  simp

private instance (c : B) (m : M) : IsIso (braidingLineator X c m) :=
  ⟨⟨braidingLineatorInv X c m, braidingLineator_hom_inv X c m, braidingLineator_inv_hom X c m⟩⟩

private theorem braidingLineatorInv_naturality_left {c c' : B} (f : c ⟶ c') (m : M) :
    X ⊴ₗ f ⊵ₗ m ≫ braidingLineatorInv X c' m = braidingLineatorInv X c m ≫ f ⊵ₗ (X ⊙ₗ m) := by
  rw [← cancel_epi (braidingLineator X c m), ← braidingLineator_naturality_left_assoc,
    braidingLineator_hom_inv, braidingLineator_hom_inv_assoc, Category.comp_id]

private theorem braidingLineatorInv_naturality_right (c : B) {m m' : M} (f : m ⟶ m') :
    X ⊴ₗ c ⊴ₗ f ≫ braidingLineatorInv X c m' = braidingLineatorInv X c m ≫ c ⊴ₗ X ⊴ₗ f := by
  rw [← cancel_epi (braidingLineator X c m), ← braidingLineator_naturality_right_assoc,
    braidingLineator_hom_inv, braidingLineator_hom_inv_assoc, Category.comp_id]

private theorem braidingLineatorInv_associativity (c c' : B) (m : M) :
    braidingLineatorInv X (c ⊗ c') m ≫ (αₗ c c' (X ⊙ₗ m)).hom =
      X ⊴ₗ (αₗ c c' m).hom ≫ braidingLineatorInv X c (c' ⊙ₗ m) ≫
        c ⊴ₗ braidingLineatorInv X c' m := by
  rw [← cancel_epi (braidingLineator X (c ⊗ c') m), braidingLineator_hom_inv_assoc,
    braidingLineator_associativity_assoc, braidingLineator_hom_inv_assoc,
    ← actionHomRight_comp, braidingLineator_hom_inv, actionHomRight_id, Category.comp_id]

private theorem braidingLineatorInv_unitality (m : M) :
    (λₗ (X ⊙ₗ m)).inv = X ⊴ₗ (λₗ m).inv ≫ braidingLineatorInv X (𝟙_ B) m := by
  rw [← cancel_epi (λₗ[B] (X ⊙ₗ m)).hom, Iso.hom_inv_id, braidingLineator_unitality,
    Category.assoc, ← actionHomRight_comp_assoc, Iso.hom_inv_id, actionHomRight_id,
    Category.id_comp, braidingLineator_hom_inv]

end Lineator

variable (M) in
/-- In a braided monoidal category `B` acting on `M`, the action functor `X ⊙ₗ -` is
left-linear: its lineator `c ⊙ₗ X ⊙ₗ m ⟶ X ⊙ₗ c ⊙ₗ m` moves `c` past `X` using the braiding
`β_ c X`, and its inverse moves `c` back with `(β_ c X).inv`. -/
@[instance_reducible] def actionLeftLeftLinear (X : B) : (actionLeft M X).LeftLinear B where
  μₗ c m := (αₗ c X m).inv ≫ (β_ c X).hom ⊵ₗ m ≫ (αₗ X c m).hom
  μₗ_naturality_left f m := braidingLineator_naturality_left X f m
  μₗ_naturality_right c _ _ f := braidingLineator_naturality_right X c f
  μₗ_associativity c c' m := braidingLineator_associativity X c c' m
  μₗ_unitality m := braidingLineator_unitality X m
  δₗ c m := (αₗ X c m).inv ≫ (β_ c X).inv ⊵ₗ m ≫ (αₗ c X m).hom
  δₗ_naturality_left f m := braidingLineatorInv_naturality_left X f m
  δₗ_naturality_right c _ _ f := braidingLineatorInv_naturality_right X c f
  δₗ_associativity c c' m := braidingLineatorInv_associativity X c c' m
  δₗ_unitality_inv m := braidingLineatorInv_unitality X m
  μₗ_comp_δₗ c m := braidingLineator_hom_inv X c m
  δₗ_comp_μₗ c m := braidingLineator_inv_hom X c m

/-- The lax lineator of `actionLeftLeftLinear` moves `c` past `X` with the braiding. -/
theorem actionLeftLeftLinear_μₗ (X c : B) (m : M) :
    letI := actionLeftLeftLinear M X
    Functor.LaxLeftLinear.μₗ (actionLeft M X) c m =
      (αₗ c X m).inv ≫ (β_ c X).hom ⊵ₗ m ≫ (αₗ X c m).hom := by
  rfl

/-- The oplax lineator of `actionLeftLeftLinear` moves `c` back past `X` with the inverse
braiding. -/
theorem actionLeftLeftLinear_δₗ (X c : B) (m : M) :
    letI := actionLeftLeftLinear M X
    Functor.OplaxLeftLinear.δₗ (actionLeft M X) c m =
      (αₗ X c m).inv ≫ (β_ c X).inv ⊵ₗ m ≫ (αₗ c X m).hom := by
  rfl

end CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction BraidedCategory

variable (R : Type*) [Semiring R] (B : Type*) [Category* B] [MonoidalCategory B]
  (M : Type*) [Category* M] [Preadditive M] [Linear R M]
  [MonoidalLeftAction B M] [∀ X : B, (actionLeft M X).Additive]
  [∀ X : B, (actionLeft M X).Linear R]

section Braided

variable [BraidedCategory B]

variable {B} in
/-- The action functor `X ⊙ₗ -` of an object `X` of a braided monoidal category `B` acting on `M`,
as a module endofunctor of `M` with the lineators `actionLeftLeftLinear M X` built from the
braiding. -/
@[expose] def actionLeftModuleFunctor (X : B) : ModuleFunctor R B M M where
  toFunctor := actionLeft M X
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear := actionLeftLeftLinear M X

variable {B} in
/-- For a morphism `f : X ⟶ Y` of a braided monoidal category `B` acting on `M`, the natural
transformation `f ⊵ₗ -` between the action functors is left-linear for their braided lineators. -/
theorem isLeftLinear_curriedAction_map {X Y : B} (f : X ⟶ Y) :
    NatTrans.IsLeftLinear (F₁ := (actionLeftModuleFunctor R M X).toFunctor)
      (F₂ := (actionLeftModuleFunctor R M Y).toFunctor) ((curriedAction B M).map f) B :=
  ⟨fun c m => braidingLineator_comp_actionHomLeft X f c m⟩

/-- The alpha-induction functor `α⁺ : B ⥤ Fun_B(M, M)` of a braided monoidal category `B` acting
on `M`: it sends `X` to the action functor `X ⊙ₗ -`, made a module functor by moving the acting
object past `X` with the braiding. -/
@[expose] def alphaInductionPlus : B ⥤ ModuleFunctor R B M M where
  obj X := actionLeftModuleFunctor R M X
  map f := ⟨(curriedAction B M).map f, isLeftLinear_curriedAction_map R M f⟩
  map_id X := ModuleFunctor.hom_ext ((curriedAction B M).map_id X)
  map_comp f g := ModuleFunctor.hom_ext ((curriedAction B M).map_comp f g)

variable {B M}

/-- The underlying functor of `actionLeftModuleFunctor R M X` is the action functor of `X`. -/
@[simp] theorem actionLeftModuleFunctor_toFunctor (X : B) :
    (actionLeftModuleFunctor R M X).toFunctor = actionLeft M X := (rfl)

/-- The lax lineator of `actionLeftModuleFunctor R M X` moves the acting object past `X` with the
braiding. -/
@[simp] theorem actionLeftModuleFunctor_μₗ (X c : B) (m : M) :
    Functor.LaxLeftLinear.μₗ (actionLeftModuleFunctor R M X).toFunctor c m =
      (αₗ c X m).inv ≫ (β_ c X).hom ⊵ₗ m ≫ (αₗ X c m).hom := by
  rfl

/-- The oplax lineator of `actionLeftModuleFunctor R M X` moves the acting object back past `X`
with the inverse braiding. -/
@[simp] theorem actionLeftModuleFunctor_δₗ (X c : B) (m : M) :
    Functor.OplaxLeftLinear.δₗ (actionLeftModuleFunctor R M X).toFunctor c m =
      (αₗ X c m).inv ≫ (β_ c X).inv ⊵ₗ m ≫ (αₗ c X m).hom := by
  rfl

/-- Alpha-induction sends `X` to the action functor of `X` with its braided lineators. -/
@[simp] theorem alphaInductionPlus_obj (X : B) :
    (alphaInductionPlus R B M).obj X = actionLeftModuleFunctor R M X := (rfl)

/-- Alpha-induction sends a morphism `f` to the natural transformation `f ⊵ₗ -`. -/
@[simp] theorem alphaInductionPlus_map_val {X Y : B} (f : X ⟶ Y) :
    ((alphaInductionPlus R B M).map f).val = (curriedAction B M).map f := (rfl)

variable (B M)

/-- Forgetting the lineators, alpha-induction is the curried action functor. -/
theorem alphaInductionPlus_comp_forget :
    alphaInductionPlus R B M ⋙ ModuleFunctor.forget = curriedAction B M := (rfl)

/-- The monoidal structure of alpha-induction: its tensorator `X ⊙ₗ Y ⊙ₗ m ⟶ (X ⊗ Y) ⊙ₗ m` and
unit `m ⟶ 𝟙_ B ⊙ₗ m` are the inverse action associator and unitor. -/
def alphaInductionPlusCoreMonoidal : (alphaInductionPlus R B M).CoreMonoidal where
  εIso := ModuleFunctor.isoMk (actionUnitNatIso B M).symm
    ⟨fun c m => braidingLineator_tensorUnit c m⟩
  μIso X Y := ModuleFunctor.isoMk
    (NatIso.ofComponents (fun m => (αₗ X Y m).symm) fun {m m'} f =>
      (by simp : X ⊴ₗ Y ⊴ₗ f ≫ (αₗ X Y m').inv = (αₗ X Y m).inv ≫ (X ⊗ Y) ⊴ₗ f))
    ⟨fun c m => braidingLineator_tensor X Y c m⟩
  -- Each coherence law is stated on components as an identity of the action of `B` on `M`;
  -- the components of the structure maps are action associators and unitors by definition.
  μIso_hom_natural_left {X Y} f X' := by
    ext m
    exact (by simp : f ⊵ₗ (X' ⊙ₗ m) ≫ (αₗ Y X' m).inv = (αₗ X X' m).inv ≫ (f ▷ X') ⊵ₗ m)
  μIso_hom_natural_right {X Y} X' f := by
    ext m
    exact (by simp : X' ⊴ₗ f ⊵ₗ m ≫ (αₗ X' Y m).inv = (αₗ X' X m).inv ≫ (X' ◁ f) ⊵ₗ m)
  associativity X Y Z := by
    ext m
    refine (cancel_mono (αₗ X (Y ⊗ Z) m).hom).1 ?_
    exact (by simp [associator_actionHom_hom_inv] :
      ((αₗ X Y (Z ⊙ₗ m)).inv ≫ (αₗ (X ⊗ Y) Z m).inv ≫ (α_ X Y Z).hom ⊵ₗ m) ≫
          (αₗ X (Y ⊗ Z) m).hom =
        (𝟙 _ ≫ X ⊴ₗ (αₗ Y Z m).inv ≫ (αₗ X (Y ⊗ Z) m).inv) ≫ (αₗ X (Y ⊗ Z) m).hom)
  left_unitality X := by
    ext m
    exact (by simp :
      𝟙 (X ⊙ₗ m) = (λₗ (X ⊙ₗ m)).inv ≫ (αₗ (𝟙_ B) X m).inv ≫ (λ_ X).hom ⊵ₗ m)
  right_unitality X := by
    ext m
    exact (by simp : 𝟙 (X ⊙ₗ m) = X ⊴ₗ (λₗ m).inv ≫ (αₗ X (𝟙_ B) m).inv ≫ (ρ_ X).hom ⊵ₗ m)

instance instMonoidalAlphaInductionPlus : (alphaInductionPlus R B M).Monoidal :=
  (alphaInductionPlusCoreMonoidal R B M).toMonoidal

variable {B M}

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The unit of alpha-induction is the inverse action unitor. -/
@[simp] theorem alphaInductionPlus_ε_val_app (m : M) :
    (ε (alphaInductionPlus R B M)).val.app m = (λₗ m).inv := by
  rfl

/-- The tensorator of alpha-induction is the inverse action associator. -/
@[simp] theorem alphaInductionPlus_μ_val_app (X Y : B) (m : M) :
    (μ (alphaInductionPlus R B M) X Y).val.app m = (αₗ X Y m).inv := by
  rfl

/-- The inverse unit of alpha-induction is the action unitor. -/
@[simp] theorem alphaInductionPlus_η_val_app (m : M) :
    (η (alphaInductionPlus R B M)).val.app m = (λₗ m).hom := by
  rfl

/-- The inverse tensorator of alpha-induction is the action associator. -/
@[simp] theorem alphaInductionPlus_δ_val_app (X Y : B) (m : M) :
    (δ (alphaInductionPlus R B M) X Y).val.app m = (αₗ X Y m).hom := by
  rfl

section Minus

variable (B M)

/-- The alpha-induction functor `α⁻ : B ⥤ Fun_B(M, M)`: it sends `X` to the action functor
`X ⊙ₗ -`, made a module functor by moving the acting object `c` past `X` with the inverse braiding
`(β_ X c)⁻¹`. It is `alphaInductionPlus` for the reverse braiding of `B`. -/
@[expose] def alphaInductionMinus : B ⥤ ModuleFunctor R B M M :=
  letI := reverseBraiding B
  alphaInductionPlus R B M

instance instMonoidalAlphaInductionMinus : (alphaInductionMinus R B M).Monoidal :=
  letI := reverseBraiding B
  instMonoidalAlphaInductionPlus R B M

variable {B M}

/-- The underlying functor of `α⁻ X` is the action functor of `X`. -/
@[simp] theorem alphaInductionMinus_obj_toFunctor (X : B) :
    ((alphaInductionMinus R B M).obj X).toFunctor = actionLeft M X := (rfl)

/-- The lax lineator of `α⁻ X` moves the acting object `c` past `X` with `(β_ X c)⁻¹`. -/
@[simp] theorem alphaInductionMinus_obj_μₗ (X c : B) (m : M) :
    Functor.LaxLeftLinear.μₗ ((alphaInductionMinus R B M).obj X).toFunctor c m =
      (αₗ c X m).inv ≫ (β_ X c).inv ⊵ₗ m ≫ (αₗ X c m).hom := by
  rfl

/-- The oplax lineator of `α⁻ X` moves the acting object `c` back past `X` with `β_ X c`. -/
@[simp] theorem alphaInductionMinus_obj_δₗ (X c : B) (m : M) :
    Functor.OplaxLeftLinear.δₗ ((alphaInductionMinus R B M).obj X).toFunctor c m =
      (αₗ X c m).inv ≫ (β_ X c).hom ⊵ₗ m ≫ (αₗ c X m).hom := by
  rfl

/-- The negative alpha-induction functor sends a morphism `f` to the natural transformation
`f ⊵ₗ -`. -/
@[simp] theorem alphaInductionMinus_map_val {X Y : B} (f : X ⟶ Y) :
    ((alphaInductionMinus R B M).map f).val = (curriedAction B M).map f := (rfl)

/-- The unit of the negative alpha-induction functor is the inverse action unitor. -/
@[simp] theorem alphaInductionMinus_ε_val_app (m : M) :
    (ε (alphaInductionMinus R B M)).val.app m = (λₗ m).inv := by
  rfl

/-- The tensorator of the negative alpha-induction functor is the inverse action associator. -/
@[simp] theorem alphaInductionMinus_μ_val_app (X Y : B) (m : M) :
    (μ (alphaInductionMinus R B M) X Y).val.app m = (αₗ X Y m).inv := by
  rfl

/-- The inverse unit of the negative alpha-induction functor is the action unitor. -/
@[simp] theorem alphaInductionMinus_η_val_app (m : M) :
    (η (alphaInductionMinus R B M)).val.app m = (λₗ m).hom := by
  rfl

/-- The inverse tensorator of the negative alpha-induction functor is the action associator. -/
@[simp] theorem alphaInductionMinus_δ_val_app (X Y : B) (m : M) :
    (δ (alphaInductionMinus R B M) X Y).val.app m = (αₗ X Y m).hom := by
  rfl

variable (B M)

/-- Forgetting the lineators, the negative alpha-induction functor is the curried action
functor. -/
theorem alphaInductionMinus_comp_forget :
    alphaInductionMinus R B M ⋙ ModuleFunctor.forget = curriedAction B M := (rfl)

end Minus

end Braided

/-- For a symmetric monoidal category the two alpha-induction functors coincide. -/
theorem alphaInductionMinus_eq_alphaInductionPlus [SymmetricCategory B] :
    alphaInductionMinus R B M = alphaInductionPlus R B M := by
  unfold alphaInductionMinus
  rw [SymmetricCategory.reverseBraiding_eq]

end TauCeti
