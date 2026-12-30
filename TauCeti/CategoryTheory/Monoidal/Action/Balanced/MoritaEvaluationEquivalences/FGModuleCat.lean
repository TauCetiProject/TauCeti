/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark and Codex; Claude also assisted. -/

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import TauCeti.CategoryTheory.Monoidal.Action.Balanced.MoritaEvaluationEquivalences.Basic

/-!
# The regular finite-module consumer of Morita evaluation cancellation

The regular relative product is represented by the module category itself.  In the bicategory
of categories this is the identity 1-cell.  This file applies both Morita evaluation constructions
to finite-dimensional modules and checks their components on ranks two and three.  The same
nonidentity diagonal `k ⟶ k²` is used in both naturality directions.

Author: jcguu95@gmail.com; aided by Muse Spark and Codex; Claude also assisted.
-/

public section

noncomputable section

namespace TauCeti.MoritaEvaluationFGModuleCat

open CategoryTheory CategoryTheory.Bicategory

universe u

variable (k : Type u) [CommRing k]

/-- The finite-dimensional regular module category as an object of the bicategory `Cat`. -/
abbrev regularObject : Cat.{u, u + 1} := Cat.of (FGModuleCat.{u} k)

/-- Both functor duals of the regular module are represented by the identity functor.  Its two
units are the actual identity-adjunction units. -/
noncomputable def regularData :
    Bicategory.Adjunction.MoritaEvaluationData
      (𝟙 (regularObject k)) (𝟙 (regularObject k)) (𝟙 (regularObject k)) where
  leftAdjunction := Bicategory.Adjunction.id (regularObject k)
  rightAdjunction := Bicategory.Adjunction.id (regularObject k)
  leftUnit := asIso (Bicategory.Adjunction.id (regularObject k)).unit
  rightUnit := asIso (Bicategory.Adjunction.id (regularObject k)).unit
  leftUnit_hom := rfl
  rightUnit_hom := rfl

/-- The rank-two test object. -/
abbrev rankTwo : FGModuleCat.{u} k := FGModuleCat.of k (Fin 2 → k)

/-- The rank-three test object. -/
abbrev rankThree : FGModuleCat.{u} k := FGModuleCat.of k (Fin 3 → k)

/-- A concrete nonidentity map from the tensor unit to the rank-two test object. -/
def scalarDiagonal : FGModuleCat.of k k ⟶ rankTwo k :=
  FGModuleCat.ofHom
    { toFun := fun x _ ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The first returned evaluation has the prescribed original counit on the rank-two input. -/
theorem leftEvaluation_rankTwo :
    ((regularData k).leftEvaluation.hom.toNatTrans.app (rankTwo k)) =
      (Bicategory.Adjunction.id (regularObject k)).counit.toNatTrans.app (rankTwo k) := by
  rw [Bicategory.Adjunction.MoritaEvaluationData.leftEvaluation_hom]
  rfl

/-- The second returned evaluation has the prescribed original counit on the rank-three input. -/
theorem rightEvaluation_rankThree :
    ((regularData k).rightEvaluation.hom.toNatTrans.app (rankThree k)) =
      (Bicategory.Adjunction.id (regularObject k)).counit.toNatTrans.app (rankThree k) := by
  rw [Bicategory.Adjunction.MoritaEvaluationData.rightEvaluation_hom]
  rfl

/-- The unit-based dual comparison computes to the identity on the rank-two elementary input. -/
theorem dualComparison_rankTwo :
    (regularData k).dualComparison.hom.toNatTrans.app (rankTwo k) = 𝟙 (rankTwo k) := by
  have hinv : (asIso (Bicategory.rightUnitor (𝟙 (regularObject k))).inv).inv =
      (Bicategory.rightUnitor (𝟙 (regularObject k))).hom := by
    rw [← cancel_mono (Bicategory.rightUnitor (𝟙 (regularObject k))).inv]
    simp
  have h : (regularData k).dualComparison.hom = 𝟙 (𝟙 (regularObject k)) := by
    rw [Bicategory.Adjunction.MoritaEvaluationData.dualComparison_hom]
    dsimp [regularData, Bicategory.Adjunction.id]
    simp only [whiskerLeft_rightUnitor_inv, whiskerRight_id, unitors_equal, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
    rw [hinv]
    bicategory
  simpa using congr($(h).toNatTrans.app (rankTwo k))

/-- The route through the returned evaluations gives the same comparison on the distinct
rank-three elementary input. -/
theorem dualComparisonViaEvaluations_rankThree :
    (regularData k).dualComparisonViaEvaluations.hom.toNatTrans.app (rankThree k) =
      𝟙 (rankThree k) := by
  rw [← Bicategory.Adjunction.MoritaEvaluationData.dualComparison_eq_viaEvaluations]
  have hinv : (asIso (Bicategory.rightUnitor (𝟙 (regularObject k))).inv).inv =
      (Bicategory.rightUnitor (𝟙 (regularObject k))).hom := by
    rw [← cancel_mono (Bicategory.rightUnitor (𝟙 (regularObject k))).inv]
    simp
  have h : (regularData k).dualComparison.hom = 𝟙 (𝟙 (regularObject k)) := by
    rw [Bicategory.Adjunction.MoritaEvaluationData.dualComparison_hom]
    dsimp [regularData, Bicategory.Adjunction.id]
    simp only [whiskerLeft_rightUnitor_inv, whiskerRight_id, unitors_equal, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
    rw [hinv]
    bicategory
  simpa using congr($(h).toNatTrans.app (rankThree k))

/-- Naturality of the first returned evaluation on the nonidentity diagonal. -/
theorem leftEvaluation_scalarDiagonal :
    ((regularData k).leftEvaluation.hom.toNatTrans.app (FGModuleCat.of k k)) ≫
        scalarDiagonal k =
      ((𝟙 (regularObject k) ≫ 𝟙 (regularObject k)).toFunctor.map (scalarDiagonal k)) ≫
        (regularData k).leftEvaluation.hom.toNatTrans.app (rankTwo k) := by
  exact ((regularData k).leftEvaluation.hom.toNatTrans.naturality (scalarDiagonal k)).symm

/-- Naturality of the second returned evaluation on the same nonidentity diagonal. -/
theorem rightEvaluation_scalarDiagonal :
    ((regularData k).rightEvaluation.hom.toNatTrans.app (FGModuleCat.of k k)) ≫
        scalarDiagonal k =
      ((𝟙 (regularObject k) ≫ 𝟙 (regularObject k)).toFunctor.map (scalarDiagonal k)) ≫
        (regularData k).rightEvaluation.hom.toNatTrans.app (rankTwo k) := by
  exact ((regularData k).rightEvaluation.hom.toNatTrans.naturality (scalarDiagonal k)).symm

/-! ## The actual tensor model as a single-object bicategory -/

/-- The unique object in the bicategory whose 1-cell composition is the actual tensor product of
finite-dimensional modules. -/
abbrev tensorStar : MonoidalSingleObj (FGModuleCat.{u} k) :=
  MonoidalSingleObj.star (FGModuleCat.{u} k)

/-- The tensor unit as a 1-cell in the single-object bicategory. -/
abbrev rankOneCell : tensorStar k ⟶ tensorStar k := FGModuleCat.of k k

/-- The rank-two module as a 1-cell. -/
abbrev rankTwoCell : tensorStar k ⟶ tensorStar k := rankTwo k

/-- The rank-three module as a 1-cell. -/
abbrev rankThreeCell : tensorStar k ⟶ tensorStar k := rankThree k

/-- The scalar diagonal as a 2-cell in the tensor bicategory. -/
def scalarDiagonalCell : rankOneCell k ⟶ rankTwoCell k := scalarDiagonal k

/-- The regular Morita data in the actual tensor bicategory.  Thus each composite occurring in
the evaluation proof is definitionally a tensor product, not functor composition in `Cat`. -/
noncomputable def tensorData :
    Bicategory.Adjunction.MoritaEvaluationData
      (𝟙 (tensorStar k)) (𝟙 (tensorStar k)) (𝟙 (tensorStar k)) where
  leftAdjunction := Bicategory.Adjunction.id (tensorStar k)
  rightAdjunction := Bicategory.Adjunction.id (tensorStar k)
  leftUnit := asIso (Bicategory.Adjunction.id (tensorStar k)).unit
  rightUnit := asIso (Bicategory.Adjunction.id (tensorStar k)).unit
  leftUnit_hom := rfl
  rightUnit_hom := rfl

/-- Right-whiskering the first returned evaluation by the rank-two object is tensoring its actual
counit with that object. -/
theorem tensorLeftEvaluation_rankTwo :
    (tensorData k).leftEvaluation.hom ▷ rankTwoCell k =
      (Bicategory.Adjunction.id (tensorStar k)).counit ▷ rankTwoCell k := by
  rw [Bicategory.Adjunction.MoritaEvaluationData.leftEvaluation_hom]
  rfl

/-- Left-whiskering the second returned evaluation by the rank-three object is tensoring on the
other side, so both exterior directions are exercised on distinct inputs. -/
theorem tensorRightEvaluation_rankThree :
    rankThreeCell k ◁ (tensorData k).rightEvaluation.hom =
      rankThreeCell k ◁ (Bicategory.Adjunction.id (tensorStar k)).counit := by
  rw [Bicategory.Adjunction.MoritaEvaluationData.rightEvaluation_hom]
  rfl

/-- The nonidentity diagonal commutes with the first actual evaluation under the two tensor
whiskerings. -/
theorem tensorLeftEvaluation_scalarDiagonal :
    ((𝟙 (tensorStar k) ≫ 𝟙 (tensorStar k)) ◁ scalarDiagonalCell k) ≫
        ((tensorData k).leftEvaluation.hom ▷ rankTwoCell k) =
      ((tensorData k).leftEvaluation.hom ▷ rankOneCell k) ≫
        (𝟙 (tensorStar k) ◁ scalarDiagonalCell k) := by
  exact Bicategory.whisker_exchange (tensorData k).leftEvaluation.hom (scalarDiagonalCell k)

/-- The same diagonal, now tensored on the left, commutes with the second actual evaluation
left-whiskered by the rank-one and rank-two objects: the mirrored tensor action. -/
theorem tensorRightEvaluation_scalarDiagonal :
    (rankOneCell k ◁ (tensorData k).rightEvaluation.hom) ≫
        (scalarDiagonalCell k ▷ 𝟙 (tensorStar k)) =
      (scalarDiagonalCell k ▷ (𝟙 (tensorStar k) ≫ 𝟙 (tensorStar k))) ≫
        (rankTwoCell k ◁ (tensorData k).rightEvaluation.hom) := by
  exact Bicategory.whisker_exchange (scalarDiagonalCell k) (tensorData k).rightEvaluation.hom

/-- In the actual tensor bicategory, the dual comparison commutes with the second evaluation
and the inverse first unit. -/
theorem tensorDualComparison_rightEvaluation :
    (tensorData k).dualComparison.hom ▷ 𝟙 (tensorStar k) ≫
        (tensorData k).rightAdjunction.counit =
      𝟙 (tensorStar k) ◁ (𝟙 (𝟙 (tensorStar k))) ≫
        (tensorData k).leftUnit.inv := by
  exact Bicategory.Adjunction.MoritaEvaluationData.dualComparison_rightEvaluation
    (tensorData k)

end TauCeti.MoritaEvaluationFGModuleCat
