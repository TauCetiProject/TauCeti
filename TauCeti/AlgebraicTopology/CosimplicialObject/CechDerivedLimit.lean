/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CosimplicialObject.CechLiftedResolution
public import TauCeti.CategoryTheory.Linear.DerivedModuleLimit
import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex

/-!
# Computing higher limits by weakly initial Čech diagrams

For modules large enough for the indexing category, the higher limits computed by
injective resolutions agree with the cohomology of the Čech complex. For a diagram
of small modules this identifies the higher limits after universe lift with the
cohomology of the original small complex.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology HomologicalComplex

universe u v

namespace AlgebraicTopology

/-- Alternating coface complexes commute with additive functors. -/
@[expose, simps!]
def alternatingCofaceMapComplexCompMapHomologicalComplexIso
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] :
    alternatingCofaceMapComplex C ⋙ F.mapHomologicalComplex _ ≅
      (CosimplicialObject.whiskering C D).obj F ⋙ alternatingCofaceMapComplex D :=
  NatIso.ofComponents (fun X ↦
    HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      erw [Category.id_comp, Category.comp_id, Functor.mapHomologicalComplex_obj_d,
        AlternatingCofaceMapComplex.obj_d_eq X,
        AlternatingCofaceMapComplex.obj_d_eq (X ⋙ F), F.map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ F.map_zsmul.symm)) (fun f ↦ by
    ext n
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.comp_id, Category.id_comp]
    rfl)

end AlgebraicTopology

namespace CategoryTheory.CechCoproduct

variable {C : Type u} [Category.{v} C] {U : C} (X : CechCoproduct U)
  {R : Type v} [CommRing R] (h : ∀ T : C, Nonempty (U ⟶ T))

/-- Higher limits agree with Čech cohomology as functors on coefficient systems. -/
def rightDerivedLimNatIsoCech (R : Type v) [CommRing R] (n : ℕ) :
    ModuleDiagram.higherLimit C R n ≅
      X.complex ⋙ homologyFunctor (ModuleCat.{max u v} R) _ n :=
  letI := ModuleDiagram.hasExt C R
  ModuleDiagram.higherLimitIsoExt C R n ≪≫ (X.largeExtNatIso h n).symm

/-- A weakly initial object with finite nonempty copowers computes higher limits. -/
def rightDerivedLimIsoCech (F : C ⥤ ModuleCat.{max u v} R) (n : ℕ) :
    (ModuleDiagram.higherLimit C R n).obj F ≅ (X.complex.obj F).homology n :=
  (X.rightDerivedLimNatIsoCech h R n).app F

/-- For small coefficients we can compute in the original small Čech complex. -/
def rightDerivedLimIsoCechULift (F : C ⥤ ModuleCat.{v} R) (n : ℕ) :
    (ModuleDiagram.higherLimit C R n).obj (F ⋙ ModuleCat.uliftFunctor.{u} R) ≅
      (ModuleCat.uliftFunctor.{u} R).obj ((X.complex.obj F).homology n) :=
  X.rightDerivedLimIsoCech h _ n ≪≫
    homologyMapIso ((alternatingCofaceMapComplexCompMapHomologicalComplexIso
      (ModuleCat.uliftFunctor.{u} R)).app (X.cosimplicial ⋙ F)).symm n ≪≫
    ((X.complex.obj F).sc n).mapHomologyIso (ModuleCat.uliftFunctor.{u} R)

/-- The corresponding linear equivalence with small Čech cohomology. -/
def rightDerivedLimEquivCech (F : C ⥤ ModuleCat.{v} R) (n : ℕ) :
    (ModuleDiagram.higherLimit C R n).obj (F ⋙ ModuleCat.uliftFunctor.{u} R) ≃ₗ[R]
      (X.complex.obj F).homology n :=
  (X.rightDerivedLimIsoCechULift h F n).toLinearEquiv.trans ULift.moduleEquiv

end CategoryTheory.CechCoproduct
