/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor
public import TauCeti.CategoryTheory.Monoidal.Mod.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Bimod.Enrichment
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor

/-!
# Scalar-linear relative tensor functors

For two independent internal monoids `A` and `B`, relative tensoring with an `A`-`B`-bimodule
is additive and scalar-linear on right `A`-module morphisms. The functor from bimodules to
ordinary functors between right-module categories is likewise additive and scalar-linear.
These structures follow from the existing quotient projection formulas, by cancellation of
the quotient epimorphism and additivity or scalar-linearity of tensoring.

`Bimod.rightModTensorModule` retains the existing relative tensor functor and its module
lineators as a scalar-linear module functor. `Bimod.rightModTensorModuleFunctor` sends bimodule
morphisms to the existing equivariant natural transformations; forgetting it recovers
`Bimod.rightModTensorFunctor`, on objects and on map components.

This supplies the scalar-linear realization of the mixed-bimodule functor in EGNO,
Proposition 7.11.1. It does not claim the full right-exact Eilenberg–Watts equivalence or
finite tensor-category hypotheses.

Author: jcguu95@gmail.com; aided by Muse Spark and Codex.
-/

public section
noncomputable section

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open scoped MonoidalLeftAction

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [Preadditive C] [MonoidalPreadditive C] {A B : Mon C}

/-- Relative tensoring with a fixed bimodule preserves sums of right-module morphisms. -/
instance rightModTensor_additive (V : Bimod A B) : (rightModTensor V).Additive where
  map_add := fun {_ _} f g ↦ by
    apply Mod.hom_ext _ _
    apply Quiver.Hom.unmop_inj
    apply rightModTensor_hom_ext V
    rw [rightModTensorπ_map_hom, Mod.add_hom, unmop_add, Mod.add_hom, unmop_add,
      Preadditive.comp_add, rightModTensorπ_map_hom, rightModTensorπ_map_hom,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]

private theorem rightModTensorMap_add_app {V W : Bimod A B} (f g : V ⟶ W)
    (M : Mod Cᴹᵒᵖ (mop A.X)) :
    (rightModTensorMap (f + g)).app M =
      (rightModTensorMap f).app M + (rightModTensorMap g).app M := by
  apply Mod.hom_ext _ _
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_hom_ext V
  rw [rightModTensorπ_rightModTensorMap_app_hom, Mod.add_hom, unmop_add,
    Preadditive.comp_add, rightModTensorπ_rightModTensorMap_app_hom,
    rightModTensorπ_rightModTensorMap_app_hom, add_hom,
    MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]

/-- Relative tensoring is additive in bimodule morphisms in the ordinary functor category. -/
instance rightModTensorFunctor_additive : (rightModTensorFunctor A B).Additive where
  map_add := fun {_ _} f g ↦ NatTrans.ext (funext (rightModTensorMap_add_app f g))

variable (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C]

/-- Relative tensoring with a fixed bimodule preserves scalar multiples of module morphisms. -/
instance rightModTensor_linear (V : Bimod A B) : (rightModTensor V).Linear R where
  map_smul := fun {_ _} f r ↦ by
    apply Mod.hom_ext _ _
    apply Quiver.Hom.unmop_inj
    apply rightModTensor_hom_ext V
    rw [rightModTensorπ_map_hom, Mod.smul_hom R, unmop_smul, Mod.smul_hom R, unmop_smul,
      Linear.comp_smul, rightModTensorπ_map_hom, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp]

private theorem rightModTensorMap_smul_app {V W : Bimod A B} (r : R) (f : V ⟶ W)
    (M : Mod Cᴹᵒᵖ (mop A.X)) :
    (rightModTensorMap (r • f)).app M = r • (rightModTensorMap f).app M := by
  apply Mod.hom_ext _ _
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_hom_ext V
  rw [rightModTensorπ_rightModTensorMap_app_hom, Mod.smul_hom R, unmop_smul,
    Linear.comp_smul, rightModTensorπ_rightModTensorMap_app_hom, smul_hom,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]

/-- Relative tensoring is scalar-linear in bimodule morphisms in the ordinary functor category. -/
instance rightModTensorFunctor_linear : (rightModTensorFunctor A B).Linear R where
  map_smul := fun {_ _} f r ↦ NatTrans.ext (funext (rightModTensorMap_smul_app R r f))

attribute [local instance] Mod.rightModLeftAction

/-- Relative tensoring with an `A`-`B`-bimodule, with its existing coherent module lineators. -/
@[expose] def rightModTensorModule (V : Bimod A B) :
    TauCeti.ModuleFunctor R C (Mod Cᴹᵒᵖ (mop A.X)) (Mod Cᴹᵒᵖ (mop B.X)) where
  toFunctor := rightModTensor V
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear := rightModTensorLeftLinear V

/-- The underlying scalar-linear module functor is the existing relative tensor functor. -/
@[simp] theorem rightModTensorModule_toFunctor (V : Bimod A B) :
    (rightModTensorModule R V).toFunctor = rightModTensor V := rfl

/-- Mixed bimodules act as scalar-linear module functors between the two right-module categories. -/
@[expose] def rightModTensorModuleFunctor (A B : Mon C) :
    Bimod A B ⥤ TauCeti.ModuleFunctor R C (Mod Cᴹᵒᵖ (mop A.X)) (Mod Cᴹᵒᵖ (mop B.X)) where
  obj := rightModTensorModule R
  map {V W} f := ⟨rightModTensorMap f, by
    let _ := rightModTensorLeftLinear V
    let _ := rightModTensorLeftLinear W
    change NatTrans.IsLeftLinear (rightModTensorMap f) C
    refine ⟨fun X M ↦ ?_⟩
    rw [rightModTensorLeftLinear_μₗ, rightModTensorLeftLinear_μₗ]
    simpa only [rightModTensorLaxLeftLinear_μₗ] using
      (let _ := rightModTensorLaxLeftLinear V
       let _ := rightModTensorLaxLeftLinear W
       let _ := isLeftLinear_rightModTensorMap f
       NatTrans.IsLeftLinear.μₗ_comp_app (rightModTensorMap f) X M)⟩
  map_id V := TauCeti.ModuleFunctor.hom_ext ((rightModTensorFunctor A B).map_id V)
  map_comp f g := TauCeti.ModuleFunctor.hom_ext ((rightModTensorFunctor A B).map_comp f g)

/-- The mixed-bimodule functor retains the actual scalar-linear relative tensor object. -/
@[simp] theorem rightModTensorModuleFunctor_obj (V : Bimod A B) :
    (rightModTensorModuleFunctor R A B).obj V = rightModTensorModule R V := rfl

/-- A bimodule morphism has the existing relative-tensor natural transformation as its map. -/
@[simp] theorem rightModTensorModuleFunctor_map_val {V W : Bimod A B} (f : V ⟶ W) :
    ((rightModTensorModuleFunctor R A B).map f).val = rightModTensorMap f := rfl

/-- Forgetting scalar-linear module functors recovers the ordinary mixed-bimodule functor. -/
@[simp] theorem rightModTensorModuleFunctor_comp_forget :
    rightModTensorModuleFunctor R A B ⋙ TauCeti.ModuleFunctor.forget =
      rightModTensorFunctor A B := rfl

end Bimod
