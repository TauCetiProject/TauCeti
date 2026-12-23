/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.UnitEvaluation
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Module functors out of the regular module category

Let `C` be a monoidal category which is linear over a semiring `R`, regarded as a left module
category over itself by the tensor product. A module functor `F` from `C` to a module category `M`
is determined by the object `F 𝟙`, so the module functors `C ⥤ M` form a category equivalent to
`M`. For `M = C` the equivalence sends `X` to `- ⊗ X`, and `(- ⊗ X) ∘ (- ⊗ Y)` is
`- ⊗ (Y ⊗ X)`. Hence the category of module endofunctors of the regular module category, with
composition `F ⊗ G = F ∘ G` as tensor product, is monoidally equivalent to `C` with the reversed
tensor product, Mathlib's `Cᴹᵒᵖ`. This is the dual category of `C` with respect to its regular
module category.

Only the additivity and linearity of `- ⊙ₗ m` are assumed. For the regular module category
they follow from `MonoidalPreadditive C` and `MonoidalLinear R C`.

## Main definitions

* `TauCeti.actionRightModuleFunctor R C m`: the module functor `c ↦ c ⊙ₗ m`.
* `TauCeti.ModuleFunctor.unitValueEquivalence R C M : M ≌ ModuleFunctor R C C M`.
* `TauCeti.ModuleFunctor.regularEquivalence R C : Cᴹᵒᵖ ≌ ModuleFunctor R C C C`, a monoidal
  equivalence.

## Main results

* `TauCeti.ModuleFunctor.regularEquivalence_functor_μ_val_app`: the tensorator of the functor
  `X ↦ - ⊗ X` is the associator.
* `TauCeti.ModuleFunctor.regularEquivalence_inverse_μ_unmop`: the tensorator of the inverse
  `F ↦ F 𝟙` is the lineator isomorphism `G 𝟙 ⊗ F 𝟙 ≅ F (G 𝟙)`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.12.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LeftLinear

section Module

variable (R : Type*) [Semiring R] (C : Type*) [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear R C]
  {M : Type*} [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  [∀ m : M, (actionRight C m).Additive] [∀ m : M, (actionRight C m).Linear R]

/-- The module functor `c ↦ c ⊙ₗ m` out of the regular module category, with the action
associators as lineators. -/
-- Exposed: the types of later lemmas mention values of its underlying functor.
@[expose] def actionRightModuleFunctor (m : M) : ModuleFunctor R C C M where
  toFunctor := actionRight C m
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear := actionRightLeftLinear m

/-- The underlying functor of `actionRightModuleFunctor R C m` is `c ↦ c ⊙ₗ m`. -/
@[simp]
theorem actionRightModuleFunctor_toFunctor (m : M) :
    (actionRightModuleFunctor R C m).toFunctor = actionRight C m := (rfl)

/-- The lax lineator of `c ↦ c ⊙ₗ m` is the inverse action associator. -/
@[simp]
theorem actionRightModuleFunctor_μₗ (m : M) (c d : C) :
    Functor.LaxLeftLinear.μₗ (actionRightModuleFunctor R C m).toFunctor c d = (αₗ c d m).inv :=
  actionRightLeftLinear_μₗ m c d

/-- The oplax lineator of `c ↦ c ⊙ₗ m` is the action associator. -/
@[simp]
theorem actionRightModuleFunctor_δₗ (m : M) (c d : C) :
    Functor.OplaxLeftLinear.δₗ (actionRightModuleFunctor R C m).toFunctor c d =
      (αₗ c d m).hom :=
  actionRightLeftLinear_δₗ m c d

/-- For a morphism `f : m ⟶ m'`, the natural transformation `c ⊴ₗ f` between the module functors
`c ↦ c ⊙ₗ m` and `c ↦ c ⊙ₗ m'` is left-linear. -/
theorem isLeftLinear_curriedAction_flip_map {m m' : M} (f : m ⟶ m') :
    NatTrans.IsLeftLinear (F₁ := (actionRightModuleFunctor R C m).toFunctor)
      (F₂ := (actionRightModuleFunctor R C m').toFunctor) ((curriedAction C M).flip.map f) C :=
  ⟨fun c d ↦ by
    rw [actionRightModuleFunctor_μₗ, actionRightModuleFunctor_μₗ]
    -- By definition, `(curriedAction C M).flip.map f` has the component `c ⊴ₗ f` at `c`.
    change (αₗ c d m).inv ≫ (c ⊗ d) ⊴ₗ f = c ⊴ₗ d ⊴ₗ f ≫ (αₗ c d m').inv
    simp⟩

/-- For the module functor `c ↦ c ⊙ₗ m`, the isomorphism `μₗUnitIso` is the action of `c` on the
unitor `𝟙 ⊙ₗ m ≅ m`. -/
@[simp]
theorem μₗUnitIso_actionRightModuleFunctor_hom (m : M) (c : C) :
    (μₗUnitIso (actionRightModuleFunctor R C m).toFunctor c).hom = c ⊴ₗ (λₗ m).hom :=
  μₗUnitIso_actionRight_hom m c

namespace ModuleFunctor

variable (M) in
/-- Module functors out of the regular module category are determined by their value at the unit:
`m` corresponds to `c ↦ c ⊙ₗ m`, and a module functor `F` to `F 𝟙`. -/
-- Exposed: the types of its value lemmas mention the values of both functors.
@[expose] def unitValueEquivalence : M ≌ ModuleFunctor R C C M where
  functor :=
    { obj m := actionRightModuleFunctor R C m
      map f := ⟨(curriedAction C M).flip.map f, isLeftLinear_curriedAction_flip_map R C f⟩
      map_id m := hom_ext ((curriedAction C M).flip.map_id m)
      map_comp f g := hom_ext ((curriedAction C M).flip.map_comp f g) }
  inverse := forget ⋙ (evaluation C M).obj (𝟙_ C)
  unitIso := NatIso.ofComponents (fun m ↦ (λₗ m).symm)
    fun f ↦ (actionUnitIso_inv_naturality f).symm
  counitIso := NatIso.ofComponents
    (fun F ↦ isoMk (F := actionRightModuleFunctor R C (F.toFunctor.obj (𝟙_ C)))
      (μₗUnitNatIso F.toFunctor) (isLeftLinear_μₗUnitNatIso_hom F.toFunctor))
    fun τ ↦ hom_ext (μₗUnitNatIso_hom_naturality τ.val)
  functor_unitIso_comp m := by
    ext c
    have h : (μₗUnitNatIso (actionRightModuleFunctor R C m).toFunctor).hom.app c =
        c ⊴ₗ (λₗ m).hom := by
      rw [μₗUnitNatIso_hom_app, μₗUnitIso_actionRightModuleFunctor_hom]
    -- The component at `c` of the composite is, by definition, the composite of the components.
    change c ⊴ₗ (λₗ m).inv ≫
      (μₗUnitNatIso (actionRightModuleFunctor R C m).toFunctor).hom.app c = 𝟙 (c ⊙ₗ m)
    rw [h]
    exact actionHomRight_inv_hom c (λₗ m)

/-- The equivalence sends `m` to the module functor `c ↦ c ⊙ₗ m`. -/
@[simp]
theorem unitValueEquivalence_functor_obj (m : M) :
    (unitValueEquivalence R C M).functor.obj m = actionRightModuleFunctor R C m := (rfl)

/-- The equivalence sends `f` to the natural transformation `c ⊴ₗ f`. -/
@[simp]
theorem unitValueEquivalence_functor_map_val {m m' : M} (f : m ⟶ m') :
    ((unitValueEquivalence R C M).functor.map f).val = (curriedAction C M).flip.map f := (rfl)

/-- The inverse sends a module functor `F` to `F 𝟙`. -/
@[simp]
theorem unitValueEquivalence_inverse_obj (F : ModuleFunctor R C C M) :
    (unitValueEquivalence R C M).inverse.obj F = F.toFunctor.obj (𝟙_ C) := (rfl)

/-- The inverse sends a morphism of module functors to its component at the unit. -/
@[simp]
theorem unitValueEquivalence_inverse_map {F G : ModuleFunctor R C C M} (τ : F ⟶ G) :
    (unitValueEquivalence R C M).inverse.map τ = τ.val.app (𝟙_ C) := (rfl)

/-- The unit of the equivalence is the inverse unitor of the action. -/
@[simp]
theorem unitValueEquivalence_unitIso_hom_app (m : M) :
    (unitValueEquivalence R C M).unitIso.hom.app m = (λₗ m).inv := (rfl)

/-- The inverse unit of the equivalence is the unitor of the action. -/
@[simp]
theorem unitValueEquivalence_unitIso_inv_app (m : M) :
    (unitValueEquivalence R C M).unitIso.inv.app m = (λₗ m).hom := (rfl)

/-- The counit of the equivalence is given by the lineators at the unit. -/
@[simp]
theorem unitValueEquivalence_counitIso_hom_app_val (F : ModuleFunctor R C C M) :
    ((unitValueEquivalence R C M).counitIso.hom.app F).val = (μₗUnitNatIso F.toFunctor).hom :=
  (rfl)

/-- The inverse counit of the equivalence is given by the inverse lineators at the unit. -/
@[simp]
theorem unitValueEquivalence_counitIso_inv_app_val (F : ModuleFunctor R C C M) :
    ((unitValueEquivalence R C M).counitIso.inv.app F).val = (μₗUnitNatIso F.toFunctor).inv :=
  (rfl)

end ModuleFunctor

end Module

/-! ### The regular module category -/

section Regular

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]

/-- In a preadditive monoidal category, the functor `c ↦ c ⊗ X` is additive, as the action of `C`
on the object `X` of its regular module category. -/
instance actionRight_self_additive [MonoidalPreadditive C] (X : C) :
    (actionRight C X).Additive :=
  inferInstanceAs (tensorRight X).Additive

/-- In a linear monoidal category, the functor `c ↦ c ⊗ X` is linear, as the action of `C` on the
object `X` of its regular module category. -/
instance actionRight_self_linear (R : Type*) [Semiring R] [Linear R C] [MonoidalPreadditive C]
    [MonoidalLinear R C] (X : C) : (actionRight C X).Linear R :=
  inferInstanceAs ((tensorRight X).Linear R)

end Regular

section RegularEquivalence

variable (R : Type*) [Semiring R] (C : Type*) [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear R C]
  [∀ X : C, (actionRight C X).Additive] [∀ X : C, (actionRight C X).Linear R]

namespace ModuleFunctor

/-- The identity module functor of the regular module category is `- ⊗ 𝟙`, by the right
unitor. -/
private def tensorUnitIso : 𝟙_ (ModuleFunctor R C C C) ≅ actionRightModuleFunctor R C (𝟙_ C) :=
  isoMk (rightUnitorNatIso C).symm ⟨fun c d ↦ by
    rw [tensorUnit_μₗ, actionRightModuleFunctor_μₗ]
    -- For the regular module category, `⊙ₗ` is `⊗` and `⊴ₗ` is `◁` by definition.
    change 𝟙 (c ⊗ d) ≫ (ρ_ (c ⊗ d)).inv = c ◁ (ρ_ d).inv ≫ (α_ c d (𝟙_ C)).inv
    simp⟩

private theorem tensorUnitIso_hom_val_app (Z : C) :
    (tensorUnitIso R C).hom.val.app Z = (ρ_ Z).inv := (rfl)

/-- The composite of `- ⊗ Y` and `- ⊗ X` is `- ⊗ (Y ⊗ X)`, by the associator. -/
private def tensorObjIso (X Y : C) :
    actionRightModuleFunctor R C X ⊗ actionRightModuleFunctor R C Y ≅
      actionRightModuleFunctor R C (Y ⊗ X) :=
  isoMk (NatIso.ofComponents (fun Z ↦ α_ Z Y X) fun f ↦ associator_naturality_left f Y X)
    ⟨fun c d ↦ by
      rw [tensorObj_μₗ, actionRightModuleFunctor_μₗ, actionRightModuleFunctor_μₗ,
        actionRightModuleFunctor_μₗ]
      -- For the regular module category, `⊙ₗ` is `⊗` and `- ⊙ₗ X` maps `f` to `f ▷ X` by
      -- definition.
      change ((α_ c (d ⊗ Y) X).inv ≫ (α_ c d Y).inv ▷ X) ≫ (α_ (c ⊗ d) Y X).hom =
        c ◁ (α_ d Y X).hom ≫ (α_ c d (Y ⊗ X)).inv
      monoidal⟩

private theorem tensorObjIso_hom_val_app (X Y Z : C) :
    (tensorObjIso R C X Y).hom.val.app Z = (α_ Z Y X).hom := (rfl)

/-- The dual category of the regular module category is `C` with the reversed tensor product:
`X` corresponds to the module endofunctor `- ⊗ X`, and a module endofunctor `F` to `F 𝟙`. The
functor and the inverse are monoidal. -/
-- Exposed: the types of its value lemmas mention the values of both functors.
@[expose] def regularEquivalence : Cᴹᵒᵖ ≌ ModuleFunctor R C C C where
  functor := unmopFunctor C ⋙ (unitValueEquivalence R C C).functor
  inverse := (unitValueEquivalence R C C).inverse ⋙ mopFunctor C
  unitIso := NatIso.ofComponents (fun X ↦ (λ_ X.unmop).symm.mop)
    fun f ↦ Quiver.Hom.unmop_inj (leftUnitor_inv_naturality f.unmop)
  counitIso := (unitValueEquivalence R C C).counitIso
  functor_unitIso_comp X := (unitValueEquivalence R C C).functor_unitIso_comp X.unmop

/-- The equivalence sends `X` to the module endofunctor `- ⊗ X`. -/
@[simp]
theorem regularEquivalence_functor_obj (X : Cᴹᵒᵖ) :
    (regularEquivalence R C).functor.obj X = actionRightModuleFunctor R C X.unmop := (rfl)

/-- The equivalence sends `f` to the natural transformation `- ◁ f`. -/
@[simp]
theorem regularEquivalence_functor_map_val_app {X Y : Cᴹᵒᵖ} (f : X ⟶ Y) (Z : C) :
    ((regularEquivalence R C).functor.map f).val.app Z = Z ◁ f.unmop := (rfl)

/-- The inverse sends a module endofunctor `F` to `F 𝟙`. -/
@[simp]
theorem regularEquivalence_inverse_obj (F : ModuleFunctor R C C C) :
    (regularEquivalence R C).inverse.obj F = mop (F.toFunctor.obj (𝟙_ C)) := (rfl)

/-- The inverse sends a morphism of module endofunctors to its component at the unit. -/
@[simp]
theorem regularEquivalence_inverse_map {F G : ModuleFunctor R C C C} (τ : F ⟶ G) :
    (regularEquivalence R C).inverse.map τ = (τ.val.app (𝟙_ C)).mop := (rfl)

/-- The unit of the equivalence is the inverse left unitor. -/
@[simp]
theorem regularEquivalence_unitIso_hom_app_unmop (X : Cᴹᵒᵖ) :
    ((regularEquivalence R C).unitIso.hom.app X).unmop = (λ_ X.unmop).inv := (rfl)

/-- The inverse unit of the equivalence is the left unitor. -/
@[simp]
theorem regularEquivalence_unitIso_inv_app_unmop (X : Cᴹᵒᵖ) :
    ((regularEquivalence R C).unitIso.inv.app X).unmop = (λ_ X.unmop).hom := (rfl)

/-- The counit of the equivalence is the isomorphism `Z ⊗ F 𝟙 ≅ F Z` given by the lineators. -/
@[simp]
theorem regularEquivalence_counitIso_hom_app_val_app (F : ModuleFunctor R C C C) (Z : C) :
    ((regularEquivalence R C).counitIso.hom.app F).val.app Z =
      (μₗUnitIso F.toFunctor Z).hom :=
  μₗUnitNatIso_hom_app F.toFunctor Z

/-- The inverse counit of the equivalence is the isomorphism `F Z ≅ Z ⊗ F 𝟙`. -/
@[simp]
theorem regularEquivalence_counitIso_inv_app_val_app (F : ModuleFunctor R C C C) (Z : C) :
    ((regularEquivalence R C).counitIso.inv.app F).val.app Z =
      (μₗUnitIso F.toFunctor Z).inv :=
  μₗUnitNatIso_inv_app F.toFunctor Z

/-- The unit and the tensorator of `X ↦ - ⊗ X` are the right unitor and the associator. -/
private def regularEquivalenceCoreMonoidal :
    (regularEquivalence R C).functor.CoreMonoidal where
  εIso := tensorUnitIso R C
  μIso X Y := tensorObjIso R C X.unmop Y.unmop
  -- In each field, the component lemmas first reduce the goal to the components at one object.
  -- `change` then only replaces the values of the functors `- ⊗ X` by tensor products.
  μIso_hom_natural_left f X := by
    ext Z
    simp only [comp_val, NatTrans.comp_app, whiskerRight_val, Functor.whiskerLeft_app,
      tensorObjIso_hom_val_app, regularEquivalence_functor_map_val_app]
    change (Z ⊗ X.unmop) ◁ f.unmop ≫ (α_ Z X.unmop _).hom =
      (α_ Z X.unmop _).hom ≫ Z ◁ X.unmop ◁ f.unmop
    exact associator_naturality_right Z X.unmop f.unmop
  μIso_hom_natural_right X f := by
    ext Z
    simp only [comp_val, NatTrans.comp_app, whiskerLeft_val, Functor.whiskerRight_app,
      tensorObjIso_hom_val_app, regularEquivalence_functor_map_val_app]
    change (Z ◁ f.unmop) ▷ X.unmop ≫ (α_ Z _ X.unmop).hom =
      (α_ Z _ X.unmop).hom ≫ Z ◁ f.unmop ▷ X.unmop
    exact associator_naturality_middle Z f.unmop X.unmop
  associativity X Y Z := by
    ext W
    simp only [comp_val, NatTrans.comp_app, whiskerRight_val, whiskerLeft_val,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, associator_hom_val,
      Functor.associator_inv_app, tensorObjIso_hom_val_app,
      regularEquivalence_functor_map_val_app]
    change (α_ (W ⊗ Z.unmop) Y.unmop X.unmop).hom ≫ (α_ W Z.unmop (Y.unmop ⊗ X.unmop)).hom ≫
        W ◁ (α_ Z.unmop Y.unmop X.unmop).inv =
      𝟙 _ ≫ (α_ W Z.unmop Y.unmop).hom ▷ X.unmop ≫ (α_ W (Z.unmop ⊗ Y.unmop) X.unmop).hom
    monoidal
  left_unitality X := by
    ext W
    simp only [comp_val, NatTrans.comp_app, whiskerRight_val, Functor.whiskerLeft_app,
      leftUnitor_hom_val, Functor.rightUnitor_hom_app, tensorObjIso_hom_val_app,
      tensorUnitIso_hom_val_app, regularEquivalence_functor_map_val_app]
    change 𝟙 (W ⊗ X.unmop) = (ρ_ (W ⊗ X.unmop)).inv ≫ (α_ W X.unmop (𝟙_ C)).hom ≫
      W ◁ (ρ_ X.unmop).hom
    monoidal
  right_unitality X := by
    ext W
    simp only [comp_val, NatTrans.comp_app, whiskerLeft_val, Functor.whiskerRight_app,
      rightUnitor_hom_val, Functor.leftUnitor_hom_app, tensorObjIso_hom_val_app,
      tensorUnitIso_hom_val_app, regularEquivalence_functor_map_val_app]
    change 𝟙 (W ⊗ X.unmop) = (ρ_ W).inv ▷ X.unmop ≫ (α_ W (𝟙_ C) X.unmop).hom ≫
      W ◁ (λ_ X.unmop).hom
    monoidal

/-- The functor `X ↦ - ⊗ X` is monoidal, with the associator as tensorator. -/
-- Its body is hidden: `regularEquivalenceCoreMonoidal` is private.
-- The lemmas below give the values.
@[no_expose] instance : (regularEquivalence R C).functor.Monoidal :=
  (regularEquivalenceCoreMonoidal R C).toMonoidal

/-- The functor `F ↦ F 𝟙` is monoidal, as the inverse of a monoidal equivalence. -/
instance : (regularEquivalence R C).inverse.Monoidal :=
  (regularEquivalence R C).inverseMonoidal

/-- The equivalence between `C` with the reversed tensor product and the module endofunctors of the
regular module category is monoidal. -/
instance : (regularEquivalence R C).IsMonoidal :=
  inferInstanceAs (letI := (regularEquivalence R C).inverseMonoidal
    (regularEquivalence R C).IsMonoidal)

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The unit of `X ↦ - ⊗ X` is the inverse right unitor. -/
@[simp]
theorem regularEquivalence_functor_ε_val_app (Z : C) :
    (ε (regularEquivalence R C).functor).val.app Z = (ρ_ Z).inv := by
  rfl

/-- The inverse unit of `X ↦ - ⊗ X` is the right unitor. -/
@[simp]
theorem regularEquivalence_functor_η_val_app (Z : C) :
    (η (regularEquivalence R C).functor).val.app Z = (ρ_ Z).hom := by
  rfl

/-- The tensorator of `X ↦ - ⊗ X` is the associator. -/
@[simp]
theorem regularEquivalence_functor_μ_val_app (X Y : Cᴹᵒᵖ) (Z : C) :
    (μ (regularEquivalence R C).functor X Y).val.app Z = (α_ Z Y.unmop X.unmop).hom := by
  rfl

/-- The inverse tensorator of `X ↦ - ⊗ X` is the inverse associator. -/
@[simp]
theorem regularEquivalence_functor_δ_val_app (X Y : Cᴹᵒᵖ) (Z : C) :
    (δ (regularEquivalence R C).functor X Y).val.app Z = (α_ Z Y.unmop X.unmop).inv := by
  rfl

/-- The unit of `F ↦ F 𝟙` is the identity of `𝟙`. -/
@[simp]
theorem regularEquivalence_inverse_ε_unmop :
    (ε (regularEquivalence R C).inverse).unmop = 𝟙 (𝟙_ C) := by
  have h := congrArg (fun τ ↦ τ.val.app (𝟙_ C))
    (regularEquivalence R C).functor_map_ε_inverse_comp_counitIso_hom_app
  simp only [comp_val, NatTrans.comp_app, regularEquivalence_functor_map_val_app,
    regularEquivalence_counitIso_hom_app_val_app, μₗUnitIso_unit_hom,
    regularEquivalence_functor_η_val_app] at h
  -- The value of the tensor unit, the identity functor, at `𝟙_ C` is `𝟙_ C` by definition.
  have h' : 𝟙_ C ◁ (ε (regularEquivalence R C).inverse).unmop ≫ (λ_ (𝟙_ C)).hom =
      (ρ_ (𝟙_ C)).hom := h
  have key (t : 𝟙_ C ⟶ 𝟙_ C) (ht : 𝟙_ C ◁ t ≫ (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom) :
      t = 𝟙 _ := by
    rw [leftUnitor_naturality, ← unitors_equal] at ht
    exact (cancel_epi (λ_ (𝟙_ C)).hom).1 (ht.trans (Category.comp_id _).symm)
  exact key _ h'

/-- The inverse unit of `F ↦ F 𝟙` is the identity of `𝟙`. -/
@[simp]
theorem regularEquivalence_inverse_η_unmop :
    (η (regularEquivalence R C).inverse).unmop = 𝟙 (𝟙_ C) := by
  have h := congrArg Quiver.Hom.unmop (Functor.Monoidal.ε_η (regularEquivalence R C).inverse)
  rw [unmop_comp, regularEquivalence_inverse_ε_unmop] at h
  -- The unit object of `Cᴹᵒᵖ` is `mop (𝟙_ C)` by definition.
  have h' : 𝟙 (𝟙_ C) ≫ (η (regularEquivalence R C).inverse).unmop = 𝟙 (𝟙_ C) := h
  exact (Category.id_comp _).symm.trans h'

/-- The tensorator of `F ↦ F 𝟙` is the isomorphism `G 𝟙 ⊗ F 𝟙 ≅ F (G 𝟙)` given by the lineator
of `F` at the unit. -/
@[simp]
theorem regularEquivalence_inverse_μ_unmop (F G : ModuleFunctor R C C C) :
    (μ (regularEquivalence R C).inverse F G).unmop =
      (μₗUnitIso F.toFunctor (G.toFunctor.obj (𝟙_ C))).hom := by
  have h := congrArg (fun τ ↦ τ.val.app (𝟙_ C))
    ((regularEquivalence R C).functor_map_μ_inverse_comp_counitIso_hom_app_tensor F G)
  simp only [comp_val, NatTrans.comp_app, regularEquivalence_functor_map_val_app,
    regularEquivalence_counitIso_hom_app_val_app, μₗUnitIso_unit_hom, tensorHom_val,
    NatTrans.hcomp_app, regularEquivalence_functor_δ_val_app] at h
  -- The values of `F ⊗ G = G ⋙ F` and of the inverse functor are those below by definition.
  have h' : 𝟙_ C ◁ (μ (regularEquivalence R C).inverse F G).unmop ≫
        (λ_ (F.toFunctor.obj (G.toFunctor.obj (𝟙_ C)))).hom =
      (α_ (𝟙_ C) (G.toFunctor.obj (𝟙_ C)) (F.toFunctor.obj (𝟙_ C))).inv ≫
        (μₗUnitIso F.toFunctor (𝟙_ C ⊗ G.toFunctor.obj (𝟙_ C))).hom ≫
          F.toFunctor.map (λ_ (G.toFunctor.obj (𝟙_ C))).hom := h
  have key (Y : C) (t : Y ⊗ F.toFunctor.obj (𝟙_ C) ⟶ F.toFunctor.obj Y)
      (ht : 𝟙_ C ◁ t ≫ (λ_ (F.toFunctor.obj Y)).hom =
        (α_ (𝟙_ C) Y (F.toFunctor.obj (𝟙_ C))).inv ≫
          (μₗUnitIso F.toFunctor (𝟙_ C ⊗ Y)).hom ≫ F.toFunctor.map (λ_ Y).hom) :
      t = (μₗUnitIso F.toFunctor Y).hom := by
    have hn : (λ_ Y).hom ▷ F.toFunctor.obj (𝟙_ C) ≫ (μₗUnitIso F.toFunctor Y).hom =
        (μₗUnitIso F.toFunctor (𝟙_ C ⊗ Y)).hom ≫ F.toFunctor.map (λ_ Y).hom :=
      μₗUnitIso_hom_naturality F.toFunctor (λ_ Y).hom
    rw [leftUnitor_naturality, ← hn, ← leftUnitor_tensor_hom_assoc] at ht
    exact (cancel_epi (λ_ (Y ⊗ F.toFunctor.obj (𝟙_ C))).hom).1 ht
  exact key _ _ h'

/-- The inverse tensorator of `F ↦ F 𝟙` is the isomorphism `F (G 𝟙) ≅ G 𝟙 ⊗ F 𝟙` given by the
lineator of `F` at the unit. -/
@[simp]
theorem regularEquivalence_inverse_δ_unmop (F G : ModuleFunctor R C C C) :
    (δ (regularEquivalence R C).inverse F G).unmop =
      (μₗUnitIso F.toFunctor (G.toFunctor.obj (𝟙_ C))).inv := by
  have h := congrArg Quiver.Hom.unmop (Functor.Monoidal.μ_δ (regularEquivalence R C).inverse F G)
  rw [unmop_comp, regularEquivalence_inverse_μ_unmop] at h
  exact (Iso.hom_comp_eq_id _).1 h

end ModuleFunctor

end RegularEquivalence

end TauCeti
