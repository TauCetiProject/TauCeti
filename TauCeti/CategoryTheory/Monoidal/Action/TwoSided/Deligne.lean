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

Extend the two-sided tensor comparison to finite matrix families, naturally in
both matrix families and the acted-on object. The complete monoidal action
additionally requires the pentagon and unit identities.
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

/-- Source bifunctor of the Deligne tensor comparison. -/
private noncomputable def tensorComparisonSource :
    DeligneProduct k C Cᴹᵒᵖ ⥤ DeligneProduct k C Cᴹᵒᵖ ⥤ C ⥤ C :=
  curriedTensor (DeligneProduct k C Cᴹᵒᵖ) ⋙
    (Functor.whiskeringRight _ _ _).obj (twoSidedTensorFunctor k C)
/-- Composition bifunctor in the left-action order. -/
private noncomputable def tensorComparisonTarget :
    DeligneProduct k C Cᴹᵒᵖ ⥤ DeligneProduct k C Cᴹᵒᵖ ⥤ C ⥤ C :=
  twoSidedTensorFunctor k C ⋙ Functor.whiskeringRight C C C ⋙
    (Functor.whiskeringLeft _ _ _).obj (twoSidedTensorFunctor k C)
private instance : (tensorComparisonSource k C).Additive := by
  dsimp only [tensorComparisonSource]
  infer_instance
private instance (M : DeligneProduct k C Cᴹᵒᵖ) :
    ((tensorComparisonSource k C).obj M).Additive := by
  change (tensorLeft M ⋙ twoSidedTensorFunctor k C).Additive
  infer_instance
private instance : (tensorComparisonTarget k C).Additive := by
  dsimp only [tensorComparisonTarget]
  infer_instance
private instance (M : DeligneProduct k C Cᴹᵒᵖ) :
    ((tensorComparisonTarget k C).obj M).Additive := by
  change (twoSidedTensorFunctor k C ⋙
    (Functor.whiskeringRight C C C).obj ((twoSidedTensorFunctor k C).obj M)).Additive
  infer_instance
/-- Restrict the Deligne extension to one-term linear tensor families. -/
private noncomputable def tensorEmbeddingIso :
    Mat_.embedding (LinearTensor k C Cᴹᵒᵖ) ⋙ twoSidedTensorFunctor k C ≅
      twoSidedLinearTensorFunctor k C := by
  change Mat_.embedding _ ⋙ Mat_.lift (LinearTensor.lift k (twoSidedTensorBifunctor C)) ≅ _
  refine Mat_.embeddingLiftIso _ ≪≫ NatIso.ofComponents (fun P ↦ ?_) ?_
  · exact Iso.refl _
  · intro P Q f
    change (LinearTensor.lift k (twoSidedTensorBifunctor C)).map f ≫ 𝟙 _ =
      𝟙 _ ≫ (LinearTensor.lift k (twoSidedTensorBifunctor C)).map f
    simp only [Category.comp_id, Category.id_comp]

open scoped MonoidalLeftAction
/-- Use the complete pure action while transporting its associativity comparison. -/
noncomputable local instance : MonoidalLeftAction (LinearTensor k C Cᴹᵒᵖ) C :=
  twoSidedLinearTensorAction k C


/-- Curried tensorator of the strong monoidal matrix embedding. -/
private noncomputable def embeddingTensorNatIso :
    Mat_.embedding (LinearTensor k C Cᴹᵒᵖ) ⋙ curriedTensor (DeligneProduct k C Cᴹᵒᵖ) ⋙
      (Functor.whiskeringLeft _ _ _).obj (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)) ≅
        curriedTensor (LinearTensor k C Cᴹᵒᵖ) ⋙
          (Functor.whiskeringRight _ _ _).obj (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)) :=
  NatIso.ofComponents
    (fun P ↦ Functor.Monoidal.commTensorLeft (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)) P)
    (fun f ↦ by
    apply NatTrans.ext
    funext Q
    change (Mat_.embedding _).map f ▷ (Mat_.embedding _).obj Q ≫
      Functor.LaxMonoidal.μ (Mat_.embedding _) _ Q =
        Functor.LaxMonoidal.μ (Mat_.embedding _) _ Q ≫ (Mat_.embedding _).map (f ▷ Q)
    simpa only [Functor.Monoidal.μIso_hom] using
      Functor.LaxMonoidal.μ_natural_left (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)) f Q)


/-- Transport the pure comparison along the monoidal embedding and its restriction. -/
private noncomputable def tensorComparisonPureNatIso :
    (Mat_.embedding _ ⋙ curriedTensor (DeligneProduct k C Cᴹᵒᵖ) ⋙
      (Functor.whiskeringLeft _ _ _).obj (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ))) ⋙
        (Functor.whiskeringRight _ _ _).obj (twoSidedTensorFunctor k C) ≅
      (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ) ⋙ twoSidedTensorFunctor k C) ⋙
        Functor.whiskeringRight C C C ⋙
          (Functor.whiskeringLeft _ _ _).obj
            (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ) ⋙ twoSidedTensorFunctor k C) :=
  Functor.isoWhiskerRight (embeddingTensorNatIso k C)
    ((Functor.whiskeringRight _ _ _).obj (twoSidedTensorFunctor k C)) ≪≫
    Functor.associator (curriedTensor (LinearTensor k C Cᴹᵒᵖ))
      ((Functor.whiskeringRight _ _ _).obj (Mat_.embedding _))
      ((Functor.whiskeringRight _ _ _).obj (twoSidedTensorFunctor k C)) ≪≫
    Functor.isoWhiskerLeft (curriedTensor (LinearTensor k C Cᴹᵒᵖ))
      (Functor.whiskeringRightObjCompIso (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ))
        (twoSidedTensorFunctor k C)) ≪≫
    Functor.isoWhiskerLeft (curriedTensor (LinearTensor k C Cᴹᵒᵖ))
      ((Functor.whiskeringRight _ _ _).mapIso (tensorEmbeddingIso k C)) ≪≫
    MonoidalLeftAction.actionAssocNatIso (LinearTensor k C Cᴹᵒᵖ) C ≪≫
    ((bifunctorComp₂₃Functor.mapIso (tensorEmbeddingIso k C).symm).app
      (twoSidedLinearTensorFunctor k C)) ≪≫
    ((bifunctorComp₂₃Functor.obj (Mat_.embedding _ ⋙ twoSidedTensorFunctor k C)).mapIso
      (tensorEmbeddingIso k C).symm)


/-- The Deligne two-sided tensor comparison, natural in both matrix families and the
acted-on object. The pentagon and unit identities require further coherence proofs. -/
noncomputable def twoSidedTensorAssocNatIso :
    curriedTensor (DeligneProduct k C Cᴹᵒᵖ) ⋙
      (Functor.whiskeringRight _ _ _).obj (twoSidedTensorFunctor k C) ≅
        twoSidedTensorFunctor k C ⋙ Functor.whiskeringRight C C C ⋙
          (Functor.whiskeringLeft _ _ _).obj (twoSidedTensorFunctor k C) := by
  change tensorComparisonSource k C ≅ tensorComparisonTarget k C
  apply Mat_.natIsoOfEmbeddingBifunctor
  exact tensorComparisonPureNatIso k C

end TauCeti.DeligneProduct
