/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.TwoSided.LinearTensor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Basic

/-!
# Tensor comparison for arbitrary Deligne-product objects

Extend the two-sided tensor comparison to finite matrix families. The full
monoidal action additionally requires naturality and coherence of these comparisons.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Limits

namespace TauCeti.DeligneProduct

universe u

variable (k : Type u) [CommSemiring k] (C : Type u) [Category.{u} C]
  [Preadditive C] [CategoryTheory.Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]

local instance : HasFiniteBiproducts (C ⥤ C) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- Evaluation of the Deligne extension is the biproduct of its pure summands. -/
noncomputable def twoSidedTensorPointwiseIso (M : DeligneProduct k C Cᴹᵒᵖ) (Z : C) :
    ((twoSidedTensorFunctor k C).obj M).obj Z ≅
      ⨁ fun i ↦ ((twoSidedLinearTensorFunctor k C).obj (M.X i)).obj Z := by
  dsimp only [twoSidedTensorFunctor]
  rw [lift_obj]
  exact ((evaluation C C).obj Z).mapBiproduct _

/-- Every finite-family two-sided endofunctor is additive in the acted-on object. -/
instance (M : DeligneProduct k C Cᴹᵒᵖ) :
    ((twoSidedTensorFunctor k C).obj M).Additive := by
  dsimp only [twoSidedTensorFunctor]
  rw [lift_obj]
  change (⨁ fun i ↦ tensorRight (unmop (M.X i).snd) ⋙ tensorLeft (M.X i).fst).Additive
  infer_instance

/-- The Deligne extension is the biproduct of its linear tensor summand functors. -/
noncomputable def twoSidedTensorSummandsIso (M : DeligneProduct k C Cᴹᵒᵖ) :
    (twoSidedTensorFunctor k C).obj M ≅
      ⨁ fun i ↦ (twoSidedLinearTensorFunctor k C).obj (M.X i) := by
  dsimp only [twoSidedTensorFunctor]
  rw [lift_obj]
  exact Iso.refl _

/-- Every finite-family two-sided endofunctor is scalar-linear in the acted-on object. -/
instance (M : DeligneProduct k C Cᴹᵒᵖ) :
    ((twoSidedTensorFunctor k C).obj M).Linear k := by
  have : (⨁ fun i ↦ (twoSidedLinearTensorFunctor k C).obj (M.X i)).Linear k :=
    { map_smul := by
        intro Z Z' f a
        simp only [biproduct_functor_map_eq_sum, Functor.map_smul, Linear.comp_smul,
          Linear.smul_comp, Finset.smul_sum] }
  exact Functor.linear_of_iso k (twoSidedTensorSummandsIso k C M).symm

/-- Tensor comparison for arbitrary Deligne objects, natural in the acted-on object. -/
noncomputable def twoSidedTensorAssocNatIso (M N : DeligneProduct k C Cᴹᵒᵖ) :
    (twoSidedTensorFunctor k C).obj (M ⊗ N) ≅
      (twoSidedTensorFunctor k C).obj N ⋙ (twoSidedTensorFunctor k C).obj M :=
  twoSidedTensorSummandsIso k C (M ⊗ N) ≪≫
    biproduct.mapIso (fun p : M.ι × N.ι ↦
      twoSidedTensorPairAssocIso C (M.X p.1).fst (N.X p.2).fst
        (unmop (M.X p.1).snd) (unmop (N.X p.2).snd)) ≪≫
    (biproduct.whiskerEquiv (Equiv.sigmaEquivProd M.ι N.ι)
      (fun _ ↦ Iso.refl _)).symm ≪≫
    (biproductBiproductIso (fun _ : M.ι ↦ N.ι)
      (fun i j ↦ (twoSidedLinearTensorFunctor k C).obj (N.X j) ⋙
        (twoSidedLinearTensorFunctor k C).obj (M.X i))).symm ≪≫
    biproduct.mapIso (fun i ↦
      (((Functor.whiskeringRight C C C).obj
        ((twoSidedLinearTensorFunctor k C).obj (M.X i))).mapBiproduct
        (fun j ↦ (twoSidedLinearTensorFunctor k C).obj (N.X j))).symm ≪≫
      Functor.isoWhiskerRight (twoSidedTensorSummandsIso k C N).symm
        ((twoSidedLinearTensorFunctor k C).obj (M.X i))) ≪≫
    (((Functor.whiskeringLeft C C C).obj ((twoSidedTensorFunctor k C).obj N)).mapBiproduct
      (fun i ↦ (twoSidedLinearTensorFunctor k C).obj (M.X i))).symm ≪≫
    Functor.isoWhiskerLeft ((twoSidedTensorFunctor k C).obj N)
      (twoSidedTensorSummandsIso k C M).symm

end TauCeti.DeligneProduct
