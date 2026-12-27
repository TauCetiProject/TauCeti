/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Coherence
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.Basic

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

private theorem braidingLineator_naturality_left {c c' : B} (f : c ⟶ c') (m : M) :
    f ⊵ₗ (X ⊙ₗ m) ≫ braidingLineator X c' m = braidingLineator X c m ≫ X ⊴ₗ f ⊵ₗ m := by
  unfold braidingLineator
  rw [actionHomRight_actionHomLeft, actionHomLeft_action_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc,
    braiding_naturality_left]

private theorem braidingLineator_naturality_right (c : B) {m m' : M} (f : m ⟶ m') :
    c ⊴ₗ X ⊴ₗ f ≫ braidingLineator X c m' = braidingLineator X c m ≫ X ⊴ₗ c ⊴ₗ f := by
  unfold braidingLineator
  have h₁ := actionAssocIso_inv_naturality (𝟙 c) (𝟙 X) f
  have h₂ := actionAssocIso_hom_naturality (𝟙 X) (𝟙 c) f
  simp only [id_actionHom, id_tensorHom_id] at h₁ h₂
  rw [reassoc_of% h₁, action_exchange_assoc, h₂]
  simp only [Category.assoc]

private theorem braidingLineator_associativity (c c' : B) (m : M) :
    braidingLineator X (c ⊗ c') m ≫ X ⊴ₗ (αₗ c c' m).hom =
      (αₗ c c' (X ⊙ₗ m)).hom ≫ c ⊴ₗ braidingLineator X c' m ≫
        braidingLineator X c (c' ⊙ₗ m) := by
  /- Both sides are rewritten into paths of action associators around morphisms acting on `m`,
  and then compared using the hexagon identity `braiding_tensor_left_hom` for `β_ (c ⊗ c') X`. -/
  -- The action pentagon, used to move the trailing `X ⊴ₗ (αₗ c c' m).hom` on the left.
  have hL : (αₗ X (c ⊗ c') m).hom ≫ X ⊴ₗ (αₗ c c' m).hom =
      (α_ X c c').inv ⊵ₗ m ≫ (αₗ (X ⊗ c) c' m).hom ≫ (αₗ X c (c' ⊙ₗ m)).hom := by
    rw [← associator_actionHom, inv_hom_actionHomLeft_assoc]
  simp only [braidingLineator, Category.assoc, actionHomRight_comp]
  -- Left: apply `hL`. Right: write `(β_ c X).hom ⊵ₗ (c' ⊙ₗ m)` as `((β_ c X).hom ▷ c') ⊵ₗ m`
  -- between action associators.
  rw [hL, actionHomLeft_action]
  -- Right: the leading `(αₗ c c' (X ⊙ₗ m)).hom ≫ c ⊴ₗ (αₗ c' X m).inv` is a pentagon
  -- composite starting with `(αₗ (c ⊗ c') X m).inv`, which now also starts the left side.
  rw [← associator_actionHom_hom_inv_assoc]
  -- Right: write `c ⊴ₗ (β_ c' X).hom ⊵ₗ m` as `(c ◁ (β_ c' X).hom) ⊵ₗ m` between associators.
  rw [actionHomRight_actionHomLeft_assoc, Iso.hom_inv_id_assoc]
  simp only [Category.assoc]
  -- Right: expand `c ⊴ₗ (αₗ X c' m).hom ≫ (αₗ c X (c' ⊙ₗ m)).inv` by the pentagon, so that only
  -- morphisms `_ ⊵ₗ m` remain between cancelling associators.
  rw [← associator_actionHom_inv_hom_assoc]
  -- Cancel the associators, apply the hexagon, and collect the morphisms acting on `m`.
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
    braidingLineator X c (Y ⊙ₗ m) ≫ X ⊴ₗ braidingLineator Y c m ≫ (αₗ X Y (c ⊙ₗ m)).inv =
      c ⊴ₗ (αₗ X Y m).inv ≫ braidingLineator (X ⊗ Y) c m := by
  /- Both sides are rewritten into paths of action associators around morphisms acting on `m`,
  and then compared using the hexagon identity `braiding_tensor_right_hom` for `β_ c (X ⊗ Y)`. -/
  unfold braidingLineator
  -- The action pentagon, used to expand `c ⊴ₗ (αₗ X Y m).inv` on the right.
  have h : c ⊴ₗ (αₗ X Y m).inv = (αₗ c X (Y ⊙ₗ m)).inv ≫ (αₗ (c ⊗ X) Y m).inv ≫
      (α_ c X Y).hom ⊵ₗ m ≫ (αₗ c (X ⊗ Y) m).hom := by
    rw [associator_actionHom_hom_inv]
    simp
  rw [h]
  -- Left: write `(β_ c X).hom ⊵ₗ (Y ⊙ₗ m)` as `((β_ c X).hom ▷ Y) ⊵ₗ m` between associators.
  simp only [Category.assoc, actionHomRight_comp, actionHomLeft_action]
  -- Left: replace `(αₗ (X ⊗ c) Y m).hom ≫ (αₗ X c (Y ⊙ₗ m)).hom ≫ X ⊴ₗ (αₗ c Y m).inv` by
  -- the pentagon, then write `X ⊴ₗ (β_ c Y).hom ⊵ₗ m` as `(X ◁ (β_ c Y).hom) ⊵ₗ m`.
  rw [← associator_actionHom_hom_inv_assoc X c Y m, Iso.hom_inv_id_assoc,
    actionHomRight_actionHomLeft_assoc, Iso.hom_inv_id_assoc]
  -- Left: expand the trailing `X ⊴ₗ (αₗ Y c m).hom ≫ (αₗ X Y (c ⊙ₗ m)).inv` by the pentagon.
  rw [← associator_actionHom_inv_hom]
  -- Cancel the associators, apply the hexagon, and collect the morphisms acting on `m`.
  simp only [Category.assoc, Iso.hom_inv_id_assoc, braiding_tensor_right_hom, comp_actionHomLeft,
    hom_inv_actionHomLeft_assoc]

private theorem braidingLineator_tensorUnit (c : B) (m : M) :
    (λₗ (c ⊙ₗ m)).inv = c ⊴ₗ (λₗ m).inv ≫ braidingLineator (𝟙_ B) c m := by
  unfold braidingLineator
  simp [braiding_tensorUnit_right, leftUnitor_inv_actionHom]

/-- The inverse of the braiding lineator, which moves `c` back past `X` with `(β_ c X).inv`. -/
private def braidingLineatorInv (c : B) (m : M) : X ⊙ₗ c ⊙ₗ m ⟶ c ⊙ₗ X ⊙ₗ m :=
  (αₗ X c m).inv ≫ (β_ c X).inv ⊵ₗ m ≫ (αₗ c X m).hom

private theorem braidingLineator_hom_inv (c : B) (m : M) :
    braidingLineator X c m ≫ braidingLineatorInv X c m = 𝟙 _ := by
  unfold braidingLineator braidingLineatorInv
  simp

private theorem braidingLineator_inv_hom (c : B) (m : M) :
    braidingLineatorInv X c m ≫ braidingLineator X c m = 𝟙 _ := by
  unfold braidingLineator braidingLineatorInv
  simp

end Lineator

variable (M) in
/-- The lax left-linear structure on `actionLeft M X` whose lineator is the braiding lineator. -/
@[instance_reducible] private def actionLeftLaxLeftLinear (X : B) :
    (actionLeft M X).LaxLeftLinear B where
  μₗ c m := braidingLineator X c m
  μₗ_naturality_left f m := braidingLineator_naturality_left X f m
  μₗ_naturality_right c _ _ f := braidingLineator_naturality_right X c f
  μₗ_associativity c c' m := braidingLineator_associativity X c c' m
  μₗ_unitality m := braidingLineator_unitality X m

variable (M) in
/-- The braiding lineator is invertible, with inverse `braidingLineatorInv`. -/
private theorem isIso_actionLeftLaxLeftLinear_μₗ (X : B) :
    letI := actionLeftLaxLeftLinear M X
    ∀ (c : B) (m : M), IsIso (Functor.LaxLeftLinear.μₗ (actionLeft M X) c m) := fun c m =>
  ⟨⟨braidingLineatorInv X c m, braidingLineator_hom_inv X c m, braidingLineator_inv_hom X c m⟩⟩

variable (M) in
/-- In a braided monoidal category `B` acting on `M`, the action functor `X ⊙ₗ -` is
left-linear: its lineator `c ⊙ₗ X ⊙ₗ m ⟶ X ⊙ₗ c ⊙ₗ m` moves `c` past `X` using the braiding
`β_ c X`, and its inverse moves `c` back with `(β_ c X).inv`. -/
@[instance_reducible] noncomputable def actionLeftLeftLinear (X : B) :
    (actionLeft M X).LeftLinear B :=
  letI := actionLeftLaxLeftLinear M X
  haveI := isIso_actionLeftLaxLeftLinear_μₗ M X
  Functor.LeftLinear.ofLaxLeftLinear (C := B) (actionLeft M X)

/-- The lax lineator of `actionLeftLeftLinear M X` moves the acting object past `X` with the
braiding. -/
@[simp] theorem actionLeftLeftLinear_μₗ (X c : B) (m : M) :
    letI := actionLeftLeftLinear M X
    Functor.LaxLeftLinear.μₗ (actionLeft M X) c m =
      (αₗ c X m).inv ≫ (β_ c X).hom ⊵ₗ m ≫ (αₗ X c m).hom :=
  letI := actionLeftLaxLeftLinear M X
  haveI := isIso_actionLeftLaxLeftLinear_μₗ M X
  Functor.LeftLinear.ofLaxLeftLinear_μₗ (C := B) (actionLeft M X) c m

/-- The oplax lineator of `actionLeftLeftLinear M X` moves the acting object back past `X` with
the inverse braiding. -/
@[simp] theorem actionLeftLeftLinear_δₗ (X c : B) (m : M) :
    letI := actionLeftLeftLinear M X
    Functor.OplaxLeftLinear.δₗ (actionLeft M X) c m =
      (αₗ X c m).inv ≫ (β_ c X).inv ⊵ₗ m ≫ (αₗ c X m).hom :=
  letI := actionLeftLaxLeftLinear M X
  haveI := isIso_actionLeftLaxLeftLinear_μₗ M X
  (Functor.LeftLinear.ofLaxLeftLinear_δₗ (C := B) (actionLeft M X) c m).trans
    (IsIso.inv_eq_of_hom_inv_id (braidingLineator_hom_inv X c m))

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
@[expose] noncomputable def actionLeftModuleFunctor (X : B) : ModuleFunctor R B M M where
  toFunctor := actionLeft M X
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear := actionLeftLeftLinear M X

section

variable {B M}

/-- The underlying functor of `actionLeftModuleFunctor R M X` is the action functor of `X`. -/
@[simp] theorem actionLeftModuleFunctor_toFunctor (X : B) :
    (actionLeftModuleFunctor R M X).toFunctor = actionLeft M X := (rfl)

/-- The lax lineator of `actionLeftModuleFunctor R M X` moves the acting object past `X` with the
braiding. -/
@[simp] theorem actionLeftModuleFunctor_μₗ (X c : B) (m : M) :
    Functor.LaxLeftLinear.μₗ (actionLeftModuleFunctor R M X).toFunctor c m =
      (αₗ c X m).inv ≫ (β_ c X).hom ⊵ₗ m ≫ (αₗ X c m).hom :=
  actionLeftLeftLinear_μₗ X c m

/-- The oplax lineator of `actionLeftModuleFunctor R M X` moves the acting object back past `X`
with the inverse braiding. -/
@[simp] theorem actionLeftModuleFunctor_δₗ (X c : B) (m : M) :
    Functor.OplaxLeftLinear.δₗ (actionLeftModuleFunctor R M X).toFunctor c m =
      (αₗ X c m).inv ≫ (β_ c X).inv ⊵ₗ m ≫ (αₗ c X m).hom :=
  actionLeftLeftLinear_δₗ X c m

end

variable {B} in
/-- For a morphism `f : X ⟶ Y` of a braided monoidal category `B` acting on `M`, the natural
transformation `f ⊵ₗ -` between the action functors is left-linear for their braided lineators. -/
theorem isLeftLinear_curriedAction_map {X Y : B} (f : X ⟶ Y) :
    NatTrans.IsLeftLinear (F₁ := (actionLeftModuleFunctor R M X).toFunctor)
      (F₂ := (actionLeftModuleFunctor R M Y).toFunctor) ((curriedAction B M).map f) B :=
  ⟨fun c m => by
    rw [curriedAction_map_app, curriedAction_map_app, actionLeftModuleFunctor_μₗ,
      actionLeftModuleFunctor_μₗ]
    exact braidingLineator_comp_actionHomLeft X f c m⟩

/-- The alpha-induction functor `α⁺ : B ⥤ Fun_B(M, M)` of a braided monoidal category `B` acting
on `M`: it sends `X` to the action functor `X ⊙ₗ -`, made a module functor by moving the acting
object past `X` with the braiding. -/
@[expose] noncomputable def alphaInductionPlus : B ⥤ ModuleFunctor R B M M where
  obj X := actionLeftModuleFunctor R M X
  map f := ⟨(curriedAction B M).map f, isLeftLinear_curriedAction_map R M f⟩
  map_id X := ModuleFunctor.hom_ext ((curriedAction B M).map_id X)
  map_comp f g := ModuleFunctor.hom_ext ((curriedAction B M).map_comp f g)

variable {B M}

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

attribute [local instance] endofunctorMonoidalCategory in
/-- The monoidal structure of alpha-induction: its tensorator `X ⊙ₗ Y ⊙ₗ m ⟶ (X ⊗ Y) ⊙ₗ m` and
unit `m ⟶ 𝟙_ B ⊙ₗ m` are the inverse action associator and unitor. -/
noncomputable def alphaInductionPlusCoreMonoidal : (alphaInductionPlus R B M).CoreMonoidal where
  /- The goals of the lineator fields of `εIso` and `μIso` are typed by objects such as
  `(F ⊗ G).toFunctor.obj m` and `((alphaInductionPlus R B M).obj X).toFunctor.obj m`. These equal
  the action objects `X ⊙ₗ Y ⊙ₗ m` only after unfolding the non-reducible `alphaInductionPlus`
  and the `ModuleFunctor` monoidal structure. `simp` and `rw` match at reducible transparency,
  so on the goal as stated even `Category.id_comp` and `alphaInductionPlus_obj` fail to apply.
  These fields therefore first restate their goal with `change`, in terms of the lineators of
  `actionLeftModuleFunctor`, and then rewrite with `actionLeftModuleFunctor_μₗ`.
  The tensorator and unit have the same components as those of Mathlib's
  `curriedActionMopMonoidal` (the order `F ⊗ G = G ⋙ F` is that of `(M ⥤ M)ᴹᵒᵖ`), so the
  naturality, associativity and unitality fields are its laws evaluated at `m`. -/
  εIso := ModuleFunctor.isoMk (actionUnitNatIso B M).symm ⟨fun c m => by
    rw [ModuleFunctor.tensorUnit_μₗ]
    change 𝟙 (c ⊙ₗ m) ≫ (λₗ (c ⊙ₗ m)).inv = c ⊴ₗ (λₗ m).inv ≫
      Functor.LaxLeftLinear.μₗ (actionLeftModuleFunctor R M (𝟙_ B)).toFunctor c m
    rw [Category.id_comp, actionLeftModuleFunctor_μₗ]
    exact braidingLineator_tensorUnit c m⟩
  μIso X Y := ModuleFunctor.isoMk
    (NatIso.ofComponents (fun m => (αₗ X Y m).symm) fun {m m'} f => by
      change X ⊴ₗ Y ⊴ₗ f ≫ (αₗ X Y m').inv = (αₗ X Y m).inv ≫ (X ⊗ Y) ⊴ₗ f
      simp) ⟨fun c m => by
    rw [ModuleFunctor.tensorObj_μₗ]
    change (Functor.LaxLeftLinear.μₗ (actionLeftModuleFunctor R M X).toFunctor c (Y ⊙ₗ m) ≫
        X ⊴ₗ Functor.LaxLeftLinear.μₗ (actionLeftModuleFunctor R M Y).toFunctor c m) ≫
        (αₗ X Y (c ⊙ₗ m)).inv = c ⊴ₗ (αₗ X Y m).inv ≫
          Functor.LaxLeftLinear.μₗ (actionLeftModuleFunctor R M (X ⊗ Y)).toFunctor c m
    simp only [actionLeftModuleFunctor_μₗ]
    -- `rw [Category.assoc]` fails here: the composites are still typed by the objects
    -- `(actionLeftModuleFunctor R M X).toFunctor.obj _`, which it does not unfold.
    exact (Category.assoc _ _ _).trans (braidingLineator_tensor X Y c m)⟩
  μIso_hom_natural_left {X Y} f X' := by
    ext m
    simp only [ModuleFunctor.comp_val, ModuleFunctor.whiskerRight_val]
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.μ_natural_left (curriedActionMop B M) f X')
  μIso_hom_natural_right {X Y} X' f := by
    ext m
    simp only [ModuleFunctor.comp_val, ModuleFunctor.whiskerLeft_val]
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.μ_natural_right (curriedActionMop B M) X' f)
  associativity X Y Z := by
    ext m
    simp only [ModuleFunctor.comp_val, ModuleFunctor.whiskerRight_val,
      ModuleFunctor.associator_hom_val, ModuleFunctor.whiskerLeft_val]
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.associativity (curriedActionMop B M) X Y Z)
  left_unitality X := by
    ext m
    simp only [ModuleFunctor.comp_val, ModuleFunctor.leftUnitor_hom_val,
      ModuleFunctor.whiskerRight_val]
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.left_unitality (curriedActionMop B M) X)
  right_unitality X := by
    ext m
    simp only [ModuleFunctor.comp_val, ModuleFunctor.rightUnitor_hom_val,
      ModuleFunctor.whiskerLeft_val]
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.right_unitality (curriedActionMop B M) X)

noncomputable instance instMonoidalAlphaInductionPlus : (alphaInductionPlus R B M).Monoidal :=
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
@[expose] noncomputable def alphaInductionMinus : B ⥤ ModuleFunctor R B M M :=
  letI := reverseBraiding B
  alphaInductionPlus R B M

/-- The negative alpha-induction functor is the alpha-induction functor for the reverse
braiding of `B`. -/
theorem alphaInductionMinus_def :
    alphaInductionMinus R B M = letI := reverseBraiding B; alphaInductionPlus R B M := (rfl)

noncomputable instance instMonoidalAlphaInductionMinus : (alphaInductionMinus R B M).Monoidal :=
  letI := reverseBraiding B
  instMonoidalAlphaInductionPlus R B M

variable {B M}

/-- The underlying functor of `α⁻ X` is the action functor of `X`. -/
@[simp] theorem alphaInductionMinus_obj_toFunctor (X : B) :
    ((alphaInductionMinus R B M).obj X).toFunctor = actionLeft M X := (rfl)

/-- The lax lineator of `α⁻ X` moves the acting object `c` past `X` with `(β_ X c)⁻¹`. -/
@[simp] theorem alphaInductionMinus_obj_μₗ (X c : B) (m : M) :
    Functor.LaxLeftLinear.μₗ ((alphaInductionMinus R B M).obj X).toFunctor c m =
      (αₗ c X m).inv ≫ (β_ X c).inv ⊵ₗ m ≫ (αₗ X c m).hom :=
  letI := reverseBraiding B
  actionLeftModuleFunctor_μₗ (R := R) (M := M) X c m

/-- The oplax lineator of `α⁻ X` moves the acting object `c` back past `X` with `β_ X c`. -/
@[simp] theorem alphaInductionMinus_obj_δₗ (X c : B) (m : M) :
    Functor.OplaxLeftLinear.δₗ ((alphaInductionMinus R B M).obj X).toFunctor c m =
      (αₗ X c m).inv ≫ (β_ X c).hom ⊵ₗ m ≫ (αₗ c X m).hom :=
  letI := reverseBraiding B
  actionLeftModuleFunctor_δₗ (R := R) (M := M) X c m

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
  rw [alphaInductionMinus_def, SymmetricCategory.reverseBraiding_eq]

end TauCeti
