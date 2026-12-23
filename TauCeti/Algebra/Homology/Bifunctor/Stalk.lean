/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import TauCeti.Algebra.Homology.Bifunctor.TwoTermSupport

/-!
# Bifunctor totalization of two stalks

For a bifunctor preserving zero morphisms separately, the totalization of two
stalks in degrees `i` and `j` is the stalk of the bifunctor value in degree `i + j`,
naturally in both objects. The component formulas identify the forward and inverse
maps on the unique supported summand using `HomologicalComplex.singleObjXSelf`.
The single-row construction in `TauCeti.Algebra.Homology.Bifunctor.Single`
supplies the totalization without assuming finite coproducts.
-/

public section

noncomputable section

open CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Functor

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
  [HasZeroObject C₁] [HasZeroObject C₂] [HasZeroObject D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ M, (F.obj M).PreservesZeroMorphisms]
  (M : C₁) (N : C₂) (i j : ℤ)

/-- Totalizing stalks in degrees `i` and `j` gives the stalk in degree `i + j`. -/
def mapBifunctorSingleIso :
    mapBifunctor ((single _ (.up ℤ) i).obj M) ((single _ (.up ℤ) j).obj N) F (.up ℤ) ≅
      (single _ (.up ℤ) (i + j)).obj ((F.obj M).obj N) :=
  (F.mapBifunctorSingleRowNatIso M i).app ((single _ (.up ℤ) j).obj N) ≪≫
    (shiftFunctor _ (-i)).mapIso ((singleMapHomologicalComplex (F.obj M) (.up ℤ) j).app N) ≪≫
    ((CochainComplex.singleFunctors D).shiftIso (-i) (i + j) j (neg_add_cancel_left i j)).app _

/-- The forward map first identifies the supported row, then shifts the right stalk. -/
lemma mapBifunctorSingleIso_hom :
    (F.mapBifunctorSingleIso M N i j).hom =
      (F.mapBifunctorSingleRowNatIso M i).hom.app ((single _ (.up ℤ) j).obj N) ≫
      ((singleMapHomologicalComplex (F.obj M) (.up ℤ) j).hom.app N)⟦-i⟧' ≫
      ((CochainComplex.singleFunctors D).shiftIso (-i) (i + j) j
        (neg_add_cancel_left i j)).hom.app ((F.obj M).obj N) := by
  simp [mapBifunctorSingleIso]

/-- The inverse shifts back and inserts the supported row. -/
lemma mapBifunctorSingleIso_inv :
    (F.mapBifunctorSingleIso M N i j).inv =
      ((CochainComplex.singleFunctors D).shiftIso (-i) (i + j) j
        (neg_add_cancel_left i j)).inv.app ((F.obj M).obj N) ≫
      ((singleMapHomologicalComplex (F.obj M) (.up ℤ) j).inv.app N)⟦-i⟧' ≫
      (F.mapBifunctorSingleRowNatIso M i).inv.app ((single _ (.up ℤ) j).obj N) := by
  simp [mapBifunctorSingleIso]

/-- In degree `i + j` the inverse inserts the unique supported summand. -/
@[reassoc, simp]
lemma mapBifunctorSingleIso_inv_f :
    (F.mapBifunctorSingleIso M N i j).inv.f (i + j) =
      (singleObjXSelf (.up ℤ) (i + j) ((F.obj M).obj N)).hom ≫
      (F.obj M).map (singleObjXSelf (.up ℤ) j N).inv ≫
      (F.map (singleObjXSelf (.up ℤ) i M).inv).app (((single _ (.up ℤ) j).obj N).X j) ≫
      ιMapBifunctor ((single _ (.up ℤ) i).obj M) ((single _ (.up ℤ) j).obj N)
        F (.up ℤ) i j (i + j) rfl := by
  rw [mapBifunctorSingleIso_inv, comp_f, comp_f, CochainComplex.shiftFunctor_map_f',
    mapBifunctorSingleRowNatIso_inv_app_f]
  simp only [CochainComplex.singleFunctors, NatIso.ofComponents_inv_app,
    Hom.isoOfComponents_inv_f, eqToIso.inv, Functor.comp_obj, CochainComplex.shiftFunctor_obj_X']
  -- The shift transport and the inclusion both depend on the rewritten degree.
  generalize_proofs
  generalize hk : i + j + -i = k at *
  obtain rfl : k = j := by omega
  simp [singleObjXSelf, singleObjXIsoOfEq]

/-- On the supported summand the forward comparison applies the two stalk identifications. -/
@[reassoc (attr := simp)]
lemma ι_mapBifunctorSingleIso_hom_f :
    ιMapBifunctor ((single _ (.up ℤ) i).obj M) ((single _ (.up ℤ) j).obj N)
        F (.up ℤ) i j (i + j) rfl ≫ (F.mapBifunctorSingleIso M N i j).hom.f (i + j) =
      (F.map (singleObjXSelf (.up ℤ) i M).hom).app (((single _ (.up ℤ) j).obj N).X j) ≫
      (F.obj M).map (singleObjXSelf (.up ℤ) j N).hom ≫
      (singleObjXSelf (.up ℤ) (i + j) ((F.obj M).obj N)).inv := by
  rw [← cancel_mono ((F.mapBifunctorSingleIso M N i j).inv.f (i + j)), Category.assoc,
    ← comp_f, Iso.hom_inv_id, id_f, Category.comp_id, mapBifunctorSingleIso_inv_f]
  simp

variable {M N} in
/-- The stalk comparison on complexes is natural in both arguments. -/
@[reassoc]
lemma mapBifunctorSingleIso_naturality {M' : C₁} {N' : C₂} (f : M ⟶ M') (g : N ⟶ N') :
    mapBifunctorMap ((single _ (.up ℤ) i).map f) ((single _ (.up ℤ) j).map g) F (.up ℤ) ≫
      (F.mapBifunctorSingleIso M' N' i j).hom =
    (F.mapBifunctorSingleIso M N i j).hom ≫
      (single _ (.up ℤ) (i + j)).map ((F.map f).app N ≫ (F.obj M').map g) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  apply from_single_hom_ext
  simp [single_map_f_self, ← NatTrans.naturality_assoc]

end CategoryTheory.Functor
