/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.Center.Action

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

variable (M) in
/-- The action functor is left-linear for the half-braiding supplied by the reverse braiding. -/
@[instance_reducible] noncomputable def actionLeftLeftLinear (X : B) :
    (actionLeft M X).LeftLinear B :=
  letI := reverseBraiding B
  HalfBraiding.actionLeftLeftLinear M (Center.ofBraidedObj X).2

/-- The lax lineator moves the acting object past `X` with the braiding. -/
@[simp] theorem actionLeftLeftLinear_μₗ (X c : B) (m : M) :
    letI := actionLeftLeftLinear M X
    Functor.LaxLeftLinear.μₗ (actionLeft M X) c m =
      (αₗ c X m).inv ≫ (β_ c X).hom ⊵ₗ m ≫ (αₗ X c m).hom :=
  letI := reverseBraiding B
  HalfBraiding.actionLeftLeftLinear_μₗ (Center.ofBraidedObj X).2 c m

/-- The oplax lineator moves the acting object back with the inverse braiding. -/
@[simp] theorem actionLeftLeftLinear_δₗ (X c : B) (m : M) :
    letI := actionLeftLeftLinear M X
    Functor.OplaxLeftLinear.δₗ (actionLeft M X) c m =
      (αₗ X c m).inv ≫ (β_ c X).inv ⊵ₗ m ≫ (αₗ c X m).hom :=
  letI := reverseBraiding B
  HalfBraiding.actionLeftLeftLinear_δₗ (Center.ofBraidedObj X).2 c m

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
@[expose] noncomputable def actionLeftModuleFunctor (X : B) : ModuleFunctor R B M M :=
  letI := reverseBraiding B
  Center.actionModuleFunctor R M (Center.ofBraidedObj X)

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

/-- The centre action restricted along the braided lift is negative alpha-induction. -/
@[expose] noncomputable def alphaInductionMinus : B ⥤ ModuleFunctor R B M M :=
  Center.ofBraided B ⋙ Center.actionFunctor R B M

noncomputable instance instMonoidalAlphaInductionMinus : (alphaInductionMinus R B M).Monoidal :=
  inferInstanceAs ((Center.ofBraided B ⋙ Center.actionFunctor R B M).Monoidal)

/-- The alpha-induction functor `α⁺ : B ⥤ Fun_B(M, M)` of a braided monoidal category `B` acting
on `M`: it sends `X` to the action functor `X ⊙ₗ -`, made a module functor by moving the acting
object past `X` with the braiding. -/
@[expose] noncomputable def alphaInductionPlus : B ⥤ ModuleFunctor R B M M :=
  letI := reverseBraiding B
  Center.ofBraided B ⋙ Center.actionFunctor R B M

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

noncomputable instance instMonoidalAlphaInductionPlus : (alphaInductionPlus R B M).Monoidal :=
  letI := reverseBraiding B
  instMonoidalAlphaInductionMinus R B M

variable {B M}

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The unit of alpha-induction is the inverse action unitor. -/
@[simp] theorem alphaInductionPlus_ε_val_app (m : M) :
    (ε (alphaInductionPlus R B M)).val.app m = (λₗ m).inv := by
  let _ := reverseBraiding B
  change (ε (Center.ofBraided B ⋙ Center.actionFunctor R B M)).val.app m = _
  rw [Functor.LaxMonoidal.comp_ε, ModuleFunctor.comp_val,
    Center.actionFunctor_map_val, Center.ofBraided_ε_f]
  -- Congruence uses default transparency for the centre-action object wrappers.
  exact (congrArg (fun f => ((ε (Center.actionFunctor R B M)).val ≫ f).app m)
    ((curriedAction B M).map_id (𝟙_ B))).trans
      ((Category.comp_id _).trans (Center.actionFunctor_ε_val_app R m))

/-- The tensorator of alpha-induction is the inverse action associator. -/
@[simp] theorem alphaInductionPlus_μ_val_app (X Y : B) (m : M) :
    (μ (alphaInductionPlus R B M) X Y).val.app m = (αₗ X Y m).inv := by
  let _ := reverseBraiding B
  change (μ (Center.ofBraided B ⋙ Center.actionFunctor R B M) X Y).val.app m = _
  rw [Functor.LaxMonoidal.comp_μ, ModuleFunctor.comp_val,
    Center.actionFunctor_map_val, Center.ofBraided_μ_f]
  -- Congruence uses default transparency for the centre-action object wrappers.
  exact (congrArg (fun f =>
    ((μ (Center.actionFunctor R B M)
      (Center.ofBraidedObj X) (Center.ofBraidedObj Y)).val ≫ f).app m)
    ((curriedAction B M).map_id (X ⊗ Y))).trans
      ((Category.comp_id _).trans
        (Center.actionFunctor_μ_val_app R (Center.ofBraidedObj X) (Center.ofBraidedObj Y) m))

/-- The inverse unit of alpha-induction is the action unitor. -/
@[simp] theorem alphaInductionPlus_η_val_app (m : M) :
    (η (alphaInductionPlus R B M)).val.app m = (λₗ m).hom := by
  let _ := reverseBraiding B
  change (η (Center.ofBraided B ⋙ Center.actionFunctor R B M)).val.app m = _
  rw [Functor.OplaxMonoidal.comp_η, ModuleFunctor.comp_val,
    Center.actionFunctor_map_val, Center.ofBraided_η_f]
  -- Congruence uses default transparency for the centre-action object wrappers.
  exact (congrArg (fun f => (f ≫ (η (Center.actionFunctor R B M)).val).app m)
    ((curriedAction B M).map_id (𝟙_ B))).trans
      ((Category.id_comp _).trans (Center.actionFunctor_η_val_app R m))

/-- The inverse tensorator of alpha-induction is the action associator. -/
@[simp] theorem alphaInductionPlus_δ_val_app (X Y : B) (m : M) :
    (δ (alphaInductionPlus R B M) X Y).val.app m = (αₗ X Y m).hom := by
  let _ := reverseBraiding B
  change (δ (Center.ofBraided B ⋙ Center.actionFunctor R B M) X Y).val.app m = _
  rw [Functor.OplaxMonoidal.comp_δ, ModuleFunctor.comp_val,
    Center.actionFunctor_map_val, Center.ofBraided_δ_f]
  -- Congruence uses default transparency for the centre-action object wrappers.
  exact (congrArg (fun f =>
    (f ≫ (δ (Center.actionFunctor R B M)
      (Center.ofBraidedObj X) (Center.ofBraidedObj Y)).val).app m)
    ((curriedAction B M).map_id (X ⊗ Y))).trans
      ((Category.id_comp _).trans
        (Center.actionFunctor_δ_val_app R (Center.ofBraidedObj X) (Center.ofBraidedObj Y) m))

section Minus

variable (B M)

/-- The negative alpha-induction functor is the alpha-induction functor for the reverse
braiding of `B`. -/
theorem alphaInductionMinus_def :
    alphaInductionMinus R B M = letI := reverseBraiding B; alphaInductionPlus R B M := (rfl)

variable {B M}

/-- The underlying functor of `α⁻ X` is the action functor of `X`. -/
@[simp] theorem alphaInductionMinus_obj_toFunctor (X : B) :
    ((alphaInductionMinus R B M).obj X).toFunctor = actionLeft M X := (rfl)

/-- The lax lineator of `α⁻ X` moves the acting object `c` past `X` with `(β_ X c)⁻¹`. -/
@[simp] theorem alphaInductionMinus_obj_μₗ (X c : B) (m : M) :
    Functor.LaxLeftLinear.μₗ ((alphaInductionMinus R B M).obj X).toFunctor c m =
      (αₗ c X m).inv ≫ (β_ X c).inv ⊵ₗ m ≫ (αₗ X c m).hom :=
  Center.actionModuleFunctor_μₗ R (Center.ofBraidedObj X) c m

/-- The oplax lineator of `α⁻ X` moves the acting object `c` back past `X` with `β_ X c`. -/
@[simp] theorem alphaInductionMinus_obj_δₗ (X c : B) (m : M) :
    Functor.OplaxLeftLinear.δₗ ((alphaInductionMinus R B M).obj X).toFunctor c m =
      (αₗ X c m).inv ≫ (β_ X c).hom ⊵ₗ m ≫ (αₗ c X m).hom :=
  Center.actionModuleFunctor_δₗ R (Center.ofBraidedObj X) c m

/-- The negative alpha-induction functor sends a morphism `f` to the natural transformation
`f ⊵ₗ -`. -/
@[simp] theorem alphaInductionMinus_map_val {X Y : B} (f : X ⟶ Y) :
    ((alphaInductionMinus R B M).map f).val = (curriedAction B M).map f := (rfl)

/-- The unit of the negative alpha-induction functor is the inverse action unitor. -/
@[simp] theorem alphaInductionMinus_ε_val_app (m : M) :
    (ε (alphaInductionMinus R B M)).val.app m = (λₗ m).inv := by
  change (ε (Center.ofBraided B ⋙ Center.actionFunctor R B M)).val.app m = _
  rw [Functor.LaxMonoidal.comp_ε, ModuleFunctor.comp_val,
    Center.actionFunctor_map_val, Center.ofBraided_ε_f]
  -- Congruence uses default transparency for the centre-action object wrappers.
  exact (congrArg (fun f => ((ε (Center.actionFunctor R B M)).val ≫ f).app m)
    ((curriedAction B M).map_id (𝟙_ B))).trans
      ((Category.comp_id _).trans (Center.actionFunctor_ε_val_app R m))

/-- The tensorator of the negative alpha-induction functor is the inverse action associator. -/
@[simp] theorem alphaInductionMinus_μ_val_app (X Y : B) (m : M) :
    (μ (alphaInductionMinus R B M) X Y).val.app m = (αₗ X Y m).inv := by
  change (μ (Center.ofBraided B ⋙ Center.actionFunctor R B M) X Y).val.app m = _
  rw [Functor.LaxMonoidal.comp_μ, ModuleFunctor.comp_val,
    Center.actionFunctor_map_val, Center.ofBraided_μ_f]
  -- Congruence uses default transparency for the centre-action object wrappers.
  exact (congrArg (fun f =>
    ((μ (Center.actionFunctor R B M)
      (Center.ofBraidedObj X) (Center.ofBraidedObj Y)).val ≫ f).app m)
    ((curriedAction B M).map_id (X ⊗ Y))).trans
      ((Category.comp_id _).trans
        (Center.actionFunctor_μ_val_app R (Center.ofBraidedObj X) (Center.ofBraidedObj Y) m))

/-- The inverse unit of the negative alpha-induction functor is the action unitor. -/
@[simp] theorem alphaInductionMinus_η_val_app (m : M) :
    (η (alphaInductionMinus R B M)).val.app m = (λₗ m).hom := by
  change (η (Center.ofBraided B ⋙ Center.actionFunctor R B M)).val.app m = _
  rw [Functor.OplaxMonoidal.comp_η, ModuleFunctor.comp_val,
    Center.actionFunctor_map_val, Center.ofBraided_η_f]
  -- Congruence uses default transparency for the centre-action object wrappers.
  exact (congrArg (fun f => (f ≫ (η (Center.actionFunctor R B M)).val).app m)
    ((curriedAction B M).map_id (𝟙_ B))).trans
      ((Category.id_comp _).trans (Center.actionFunctor_η_val_app R m))

/-- The inverse tensorator of the negative alpha-induction functor is the action associator. -/
@[simp] theorem alphaInductionMinus_δ_val_app (X Y : B) (m : M) :
    (δ (alphaInductionMinus R B M) X Y).val.app m = (αₗ X Y m).hom := by
  change (δ (Center.ofBraided B ⋙ Center.actionFunctor R B M) X Y).val.app m = _
  rw [Functor.OplaxMonoidal.comp_δ, ModuleFunctor.comp_val,
    Center.actionFunctor_map_val, Center.ofBraided_δ_f]
  -- Congruence uses default transparency for the centre-action object wrappers.
  exact (congrArg (fun f =>
    (f ≫ (δ (Center.actionFunctor R B M)
      (Center.ofBraidedObj X) (Center.ofBraidedObj Y)).val).app m)
    ((curriedAction B M).map_id (X ⊗ Y))).trans
      ((Category.id_comp _).trans
        (Center.actionFunctor_δ_val_app R (Center.ofBraidedObj X) (Center.ofBraidedObj Y) m))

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
