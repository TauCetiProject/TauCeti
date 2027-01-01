/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.Algebra.Homology.Monoidal.KFlat.TorAmplitude
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.Algebra.Homology.ModuleCat.KFlat.Resolution
import TauCeti.Algebra.Homology.Monoidal.Tensor.ProjectionFormula

/-!
# Tor amplitude under derived extension of scalars

For a ring map `f : R →+* S`, testing the amplitude of the derived base change of `K` on
an `S`-module amounts to testing `K` on its restriction to `R`. In particular any Tor interval
survives arbitrary base change. The comparison uses the projection formula for complexes
and the fact that termwise extension preserves K-flatness, even for nonflat ring maps.
-/

public section

open CategoryTheory Limits DerivedCategory TauCeti

universe u w w'

namespace RingHom

variable {R S : Type u} [CommRing R] [CommRing S]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]
  (f : R →+* S) {K : DerivedCategory (ModuleCat.{u} R)}

/-- The derived projection formula for a ring map. Restricting the tensor product of
the base change of `K` with `L` gives the tensor product of `K` with the restriction of `L`. -/
theorem nonempty_derivedProjectionFormulaIso
    (K : DerivedCategory (ModuleCat.{u} R)) (L : DerivedCategory (ModuleCat.{u} S)) :
    Nonempty ((ModuleCat.restrictScalars f).mapDerivedCategory.obj
      (((derivedTensor _).obj ((derivedExtendScalars f).obj K)).obj L) ≅
      ((derivedTensor _).obj K).obj ((ModuleCat.restrictScalars f).mapDerivedCategory.obj L)) := by
  obtain ⟨P, π, _, _, _⟩ := CochainComplex.exists_quasiIso_isKFlat_moduleCat (Q.objPreimage K)
  let e : Q.obj P ≅ K := asIso (Q.map π) ≪≫ Q.objObjPreimageIso K
  let E := Q.objPreimage L
  let d : Q.obj E ≅ L := Q.objObjPreimageIso L
  let F := ModuleCat.restrictScalars.{u} f
  let P' := (complexBaseChange f).obj P
  let e' : (derivedExtendScalars f).obj K ≅ Q.obj P' :=
    (derivedExtendScalars f).mapIso e.symm ≪≫ derivedExtendScalarsKFlatIso f P
  exact ⟨F.mapDerivedCategory.mapIso
      (((derivedTensor _).mapIso e').app L ≪≫
        ((derivedTensor _).obj (Q.obj P')).mapIso d.symm ≪≫ P'.derivedTensorKFlatLeftIso E) ≪≫
    F.mapDerivedCategoryFactors.app _ ≪≫
    Q.mapIso (F.projectionFormulaHomologicalComplexIso (ModuleCat.extendScalars f)
      (ModuleCat.extendScalarsTensorIso f) P E) ≪≫
    (P.derivedTensorKFlatLeftIso _).symm ≪≫
    ((derivedTensor _).mapIso e).app _ ≪≫
    ((derivedTensor _).obj K).mapIso
      ((F.mapDerivedCategoryFactors.app E).symm ≪≫ F.mapDerivedCategory.mapIso d)⟩

/-- The projection formula for vanishing in a given degree, with arbitrary complexes
as coefficients on the target. -/
theorem isZero_homology_derivedTensor_derivedExtendScalars_iff
    (K : DerivedCategory (ModuleCat.{u} R)) (L : DerivedCategory (ModuleCat.{u} S)) (i : ℤ) :
    IsZero ((homologyFunctor _ i).obj
      (((derivedTensor _).obj ((derivedExtendScalars f).obj K)).obj L)) ↔
    IsZero ((homologyFunctor _ i).obj (((derivedTensor _).obj K).obj
      ((ModuleCat.restrictScalars f).mapDerivedCategory.obj L))) := by
  rw [← (ModuleCat.restrictScalars f).isZero_homologyFunctor_obj_mapDerivedCategory_obj_iff]
  obtain ⟨e⟩ := f.nonempty_derivedProjectionFormulaIso K L
  exact Iso.isZero_iff ((homologyFunctor _ i).mapIso e)

/-- Tor amplitude after base change is detected by the underlying modules of all
target modules. -/
theorem torAmplitude_derivedExtendScalars_iff {a b : ℤ} :
    torAmplitude (ModuleCat.{u} S) a b ((derivedExtendScalars f).obj K) ↔
      ∀ (N : ModuleCat.{u} S) (i : ℤ), i < a ∨ b < i →
        IsZero ((homologyFunctor _ i).obj (((derivedTensor _).obj K).obj
          ((singleFunctor _ 0).obj ((ModuleCat.restrictScalars f).obj N)))) := by
  rw [torAmplitude_iff]
  refine forall_congr' fun N ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  rw [f.isZero_homology_derivedTensor_derivedExtendScalars_iff]
  exact Iso.isZero_iff ((homologyFunctor _ i).mapIso (((derivedTensor _).obj K).mapIso
    (((ModuleCat.restrictScalars f).mapDerivedCategorySingleFunctor 0).app N)))

/-- Derived scalar extension preserves every Tor interval. -/
theorem torAmplitude_derivedExtendScalars {a b : ℤ} (h : torAmplitude _ a b K) :
    torAmplitude (ModuleCat.{u} S) a b ((derivedExtendScalars f).obj K) :=
  f.torAmplitude_derivedExtendScalars_iff.2 fun _ ↦ torAmplitude_iff.1 h _

end RingHom
