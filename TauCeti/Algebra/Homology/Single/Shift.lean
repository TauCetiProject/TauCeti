/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Map
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence
public import TauCeti.Algebra.Homology.Single.Homology

/-!
# Cohomology of mapped cochain cocycles

For preadditive categories with zero objects and homology in the target, an additive functor
sends a cocycle in a complex indexed by `ℕ` to a cocycle. The map on
cohomology obtained by first extending the complex to `ℤ` and interpreting the cocycle as a
shifted morphism agrees with the map defined by the image cocycle.
-/

public section

open CategoryTheory Category Limits CochainComplex.HomComplex

namespace HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [CategoryWithHomology D]
  (F : C ⥤ D) [F.Additive] {P : C} (K : CochainComplex C ℕ)

/-- For an additive functor between preadditive categories with zero objects and with
homology in the target, the shifted map from a single complex attached to a cocycle in a
nonnegative cochain complex induces the homology class of the image cocycle. -/
@[reassoc]
lemma _root_.CategoryTheory.Functor.shiftMap_map_fromSingleMk {n : ℕ} (x : P ⟶ K.X n)
    (hx : x ≫ K.d n (n + 1) = 0) :
    let f := Cocycle.equivHomShift.symm
      (Cocycle.fromSingleMk
        (x ≫ (K.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv)
        (zero_add (n : ℤ))
        ((n + 1 : ℕ) : ℤ) (by lia)
        (by
          rw [extend_d_eq K ComplexShape.embeddingUpNat
            (i := n) (j := n + 1) (i' := (n : ℤ)) (j' := ((n + 1 : ℕ) : ℤ)) rfl rfl]
          simp [reassoc_of% hx]))
    (singleObjHomologySelfIso (.up ℤ) 0 (F.obj P)).inv ≫
      homologyMap ((singleMapHomologicalComplex F (.up ℤ) 0).inv.app P) 0 ≫
      (homologyFunctor D (.up ℤ) 0).shiftMap
        (ShiftedHom.map f (F.mapHomologicalComplex _)) 0 (n : ℤ) (add_zero _) ≫
      (mapExtendHomologyIso F K
        ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom =
      ((F.mapHomologicalComplex _).obj K).liftCycles (F.map x) (n + 1)
        (by simp) (F.map_comp_mapHomologicalComplex_d hx) ≫
      ((F.mapHomologicalComplex _).obj K).homologyπ n := by
  intro f
  rw [mapExtendHomologyIso_hom]
  rw [CochainComplex.homologyFunctor_shiftMap_eq, ← singleObjCyclesSelfIso_inv_homologyπ]
  simp only [Category.assoc, homologyπ_naturality_assoc,
    CochainComplex.homologyπ_homologyFunctor_shiftIso_hom_app_assoc]
  rw [homologyπ_extendHomologyIso_hom]
  rw [← cyclesMap_comp_assoc, singleObjCyclesSelfIso_inv_comp_cyclesMap_assoc _ 1 (by simp)]
  simp only [← Category.assoc]
  apply congrArg (· ≫ ((F.mapHomologicalComplex _).obj K).homologyπ n)
  rw [← cancel_mono (((F.mapHomologicalComplex _).obj K).iCycles n)]
  simp only [Category.assoc, extendCyclesIso_hom_iCycles, cyclesMap_i_assoc,
    CochainComplex.shiftCyclesIso_hom_iCycles_assoc, liftCycles_i,
    liftCycles_i_assoc]
  simp only [singleMapHomologicalComplex_inv_app_self, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, ShiftedHom.map, comp_f, Functor.mapHomologicalComplex_map_f,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
    comp_id, CochainComplex.shiftFunctorObjXIso, mapExtendIso_hom_f F K ComplexShape.embeddingUpNat
      (j := n) (j' := (n : ℤ)) rfl]
  simp only [f, Cocycle.equivHomShift_symm_apply, Cocycle.homOf_f, Cocycle.rightShift_coe,
    Cochain.rightShift_v _ _ _ (zero_add (n : ℤ)) 0 0 (zero_add (0 : ℤ)) (n : ℤ) (zero_add _),
    Cocycle.fromSingleMk_coe, Cochain.fromSingleMk_v, CochainComplex.shiftFunctorObjXIso]
  simp only [Functor.comp_obj, Functor.mapHomologicalComplex_obj_X, Category.id_comp,
    XIsoOfEq]
  rw [← eqToIso_map F (congrArg (K.extend ComplexShape.embeddingUpNat).X (zero_add (n : ℤ))),
    Functor.mapIso_hom]
  simp only [← F.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

end HomologicalComplex
