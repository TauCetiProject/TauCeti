/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.SmoothCocycle

/-!
# Coefficients in the actual Čech–singular comparison

Coefficient maps are transported through both augmentations of the same projective total
Čech–singular complex, using the native linear structure of singular cochains.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.TopCat

variable {X : _root_.TopCat.{0}} {ι : Type} (U : ι → Opens X)
  (hX : ⋃ i, (U i : Set X) = Set.univ)
  (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
    ContractibleSpace (openCoverTupleIntersection U a))
  {A B : ModuleCat.{0} ℤ}

-- Normalize the native singular-chain and total-complex aliases in the two augmentations.
/-- Actual coefficient maps commute with the nerve comparison through both augmentations. -/
theorem singularValueMap_comp_nerveComparison_default (f : A ⟶ B) (n : ℕ) :
    X.singularCohomologyValueMap (R := ModuleCat.of ℤ ℤ) ℤ f n ≫
        (singularCohomologyIsoOpenCoverNerveCohomology U (ModuleCat.of ℤ ℤ) ℤ B hX hU n).hom =
      (singularCohomologyIsoOpenCoverNerveCohomology U (ModuleCat.of ℤ ℤ) ℤ A hX hU n).hom ≫
        HomologicalComplex.homologyMap
          (((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ f) n := by
  let R := ModuleCat.of ℤ ℤ
  have : Projective R := ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
  have := quasiIso_openCoverNerveTotalAugmentation U R hU
  have := _root_.ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective
    (openCoverNerveTotalAugmentation U R) ℤ B
  let a := HomologicalComplex.homologyMap
    ((ChainComplex.linearYonedaFunctor ℤ B).map (openCoverNerveTotalAugmentation U R).op) n
  apply (cancel_mono a).1
  have hb := singularCohomologyIsoOpenCoverNerveCohomology_hom_comp_homologyMap
    U R ℤ B hX hU n
  have hs :=
    _root_.ChainComplex.homologyMap_linearYonedaObjMap_comp_homologyMap_linearYonedaFunctor_map
      ℤ (openCoverSingularTotalAugmentation U R) f n
  have hn :=
    _root_.ChainComplex.homologyMap_linearYonedaObjMap_comp_homologyMap_linearYonedaFunctor_map
      ℤ (openCoverNerveTotalAugmentation U R) f n
  have ha := singularCohomologyIsoOpenCoverNerveCohomology_hom_comp_homologyMap
    U R ℤ A hX hU n
  exact (Category.assoc _ _ _).trans <|
    (congrArg (X.singularCohomologyValueMap (R := R) ℤ f n ≫ ·) hb).trans <|
    hs.trans ((ha.symm =≫ _).trans ((Category.assoc _ _ _).trans
      ((_ ≫= hn.symm).trans (Category.assoc _ _ _).symm)))

section GoodCoverCoefficientNaturality

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] (C : SmoothGoodCover IM (M := M))
  {R S : Type} [Ring R] [Ring S]

-- The comparison normalizes all three actual factors and their native homology carriers.
/-- The full actual Čech–singular comparison commutes with a coefficient homomorphism. -/
theorem cechSingularComparison_coefficient_naturality (f : R →+ S) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((cechComplexFunctor C.openSet).map
          (locallyConstantCoefficientSheafMap (_root_.TopCat.of M) f).hom) n ≫
        (C.cechHomologyLocallyConstantIsoSingularCohomology S n).hom =
      (C.cechHomologyLocallyConstantIsoSingularCohomology R n).hom ≫
        (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
          ((_root_.TopCat.of M).singularCohomologyValueMap (R := ModuleCat.of ℤ ℤ) ℤ
            (ModuleCat.ofHom f.toIntLinearMap) n) := by
  let hU := fun (p : ℕ) (a : Fin (p + 1) → C.Index) ↦
    C.contractibleSpace_openCoverTupleIntersection a
  let g := ((openCoverNerve (X := _root_.TopCat.of M) C.openSet).chainComplex
    (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ (ModuleCat.ofHom f.toIntLinearMap)
  have hN := (CommSq.mk (singularValueMap_comp_nerveComparison_default
    (X := _root_.TopCat.of M) C.openSet C.iUnion_openSet hU
      (ModuleCat.ofHom f.toIntLinearMap) n)).vert_inv.w
  have hF := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map g)
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0})
  have hc := congrArg (HomologicalComplex.homologyMap · n)
    (cechComplexLocallyConstantIsoNerveCochains_coefficient_naturality
      (_root_.TopCat.of M) C.openSet f (fun _ a ↦ C.isPreconnected_pi_openSet a))
  simp only [HomologicalComplex.homologyMap_comp] at hc
  rw [C.cechHomologyLocallyConstantIsoSingularCohomology_def,
    C.cechHomologyLocallyConstantIsoSingularCohomology_def,
    cechHomologyLocallyConstantIsoSingularCohomology_def,
    cechHomologyLocallyConstantIsoSingularCohomology_def]
  dsimp only [Iso.trans_hom, HomologicalComplex.homologyMapIso_hom, Functor.mapIso_hom,
    Iso.symm_hom]
  simp only [HomologicalComplex.homologyMapIso_hom, Category.assoc]
  erw [reassoc_of% hc, reassoc_of% hF, ← Functor.map_comp, hN, Functor.map_comp]

end GoodCoverCoefficientNaturality

end TauCeti.TopCat
