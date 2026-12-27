/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.Trivial
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

/-!
# Kronecker pairing through the actual Čech–singular augmentations

The native nerve comparisons in homology and cohomology preserve the Kronecker pairing,
using the same two augmentations of the projective total Čech–singular complex.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.TopCat

variable {X : _root_.TopCat.{0}} {ι : Type} (U : ι → Opens X)
  (hX : ⋃ i, (U i : Set X) = Set.univ)
  (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
    ContractibleSpace (openCoverTupleIntersection U a))
  {A : ModuleCat.{0} ℤ}

-- Normalize the native chain-complex aliases, retaining their actual augmentations.
/-- The actual nerve comparisons preserve the singular Kronecker pairing. -/
theorem singularKronecker_eq_nerveComparison (n : ℕ)
    (a : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ A n) :
    X.singularKronecker ℤ n a =
      (singularHomologyIsoOpenCoverNerveHomology U (ModuleCat.of ℤ ℤ) hX hU n).hom ≫
        ChainComplex.kronecker ℤ ((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)) A n
          ((singularCohomologyIsoOpenCoverNerveCohomology U
            (ModuleCat.of ℤ ℤ) ℤ A hX hU n).hom a) := by
  let R := ModuleCat.of ℤ ℤ
  have : Projective R := ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
  have := quasiIso_openCoverSingularTotalAugmentation U R hX
  let f := HomologicalComplex.homologyMap (openCoverSingularTotalAugmentation U R) n
  apply (cancel_epi f).1
  dsimp only [f, R]
  erw [← Category.assoc,
    homologyMap_comp_singularHomologyIsoOpenCoverNerveHomology_hom]
  have hs := ChainComplex.kronecker_naturality (k := ℤ)
    (openCoverSingularTotalAugmentation U R) n a
  have hn := ChainComplex.kronecker_naturality (k := ℤ)
    (openCoverNerveTotalAugmentation U R) n
    ((singularCohomologyIsoOpenCoverNerveCohomology U R ℤ A hX hU n).hom a)
  have hc := ConcreteCategory.congr_hom
    (singularCohomologyIsoOpenCoverNerveCohomology_hom_comp_homologyMap
      U R ℤ A hX hU n) a
  rw [_root_.TopCat.singularKronecker_def]
  exact hs.symm.trans ((congrArg
    (ChainComplex.kronecker ℤ (openCoverSingularTotal U R) A n) hc.symm).trans hn)

section CechPairing

variable (R : Type) [Ring R]

/-- Read a locally constant Čech class as a nerve cohomology class through the actual
Čech–nerve complex isomorphism and the forgetful homology comparison. -/
@[expose] def cechNerveCohomologyClass (n : ℕ)
    (c : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).homology n) :
    (((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
      (ModuleCat.of ℤ R)).homology n :=
  let K := ((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
    (ModuleCat.of ℤ R)
  ((K.sc n).mapHomologyIso (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0})).hom
    ((HomologicalComplex.homologyMapIso (cechComplexLocallyConstantIsoNerveCochains R
      (isPreconnected_piObj_of_contractibleSpace hU)) n).hom c)

-- Normalize the three native factors of the full Čech–singular comparison.
/-- The full Čech–singular comparison is sent back to the same actual nerve class. -/
theorem nerveComparison_cechSingularComparison (n : ℕ)
    (c : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).homology n) :
    (singularCohomologyIsoOpenCoverNerveCohomology U (ModuleCat.of ℤ ℤ) ℤ
        (ModuleCat.of ℤ R) hX hU n).hom
      ((cechHomologyLocallyConstantIsoSingularCohomology R hX hU n).hom c) =
        cechNerveCohomologyClass U hU R n c := by
  rw [cechHomologyLocallyConstantIsoSingularCohomology_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    ConcreteCategory.comp_apply, cechNerveCohomologyClass]
  exact ConcreteCategory.congr_hom
    (singularCohomologyIsoOpenCoverNerveCohomology U (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ R) hX hU n).inv_hom_id _

/-- Pairing a class from the full Čech–singular comparison is pairing its actual nerve
cochain class with the image of singular homology under the native homology comparison. -/
theorem singularKronecker_cechSingularComparison (n : ℕ)
    (c : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).homology n) :
    X.singularKronecker ℤ n
        ((cechHomologyLocallyConstantIsoSingularCohomology R hX hU n).hom c) =
      (singularHomologyIsoOpenCoverNerveHomology U (ModuleCat.of ℤ ℤ) hX hU n).hom ≫
        ChainComplex.kronecker ℤ ((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ))
          (ModuleCat.of ℤ R) n (cechNerveCohomologyClass U hU R n c) := by
  rw [singularKronecker_eq_nerveComparison U hX hU,
    nerveComparison_cechSingularComparison U hX hU R]

end CechPairing

end TauCeti.TopCat


namespace TauCeti.SignLine

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {E : Type} [TopologicalSpace E] [MulAction ℤˣ E] {q : E → M}
  (hq : IsQuotientCoveringMap q ℤˣ) (C : SmoothGoodCover IM (M := M))
  (e : C.Index → E)
  (he : ∀ i, (C.openSet i : Set M) ⊆ (hq.isLocalHomeomorph.localInverseAt (e i)).source)

-- Identify the original marked class with all three factors of the native comparison.
/-- The Kronecker pairing of the existing cover-independent marked class is the pairing
of its actual Čech–nerve cochain class through the native homology comparison. -/
theorem goodCoverDeckClass_kronecker :
    (_root_.TopCat.of M).singularKronecker ℤ 1 (goodCoverDeckClass IM hq C e he) =
      (TopCat.singularHomologyIsoOpenCoverNerveHomology (X := _root_.TopCat.of M)
        C.openSet (ModuleCat.of ℤ ℤ) C.iUnion_openSet
        (fun _ a ↦ C.contractibleSpace_openCoverTupleIntersection a) 1).hom ≫
        ChainComplex.kronecker ℤ
          ((TopCat.openCoverNerve (X := _root_.TopCat.of M) C.openSet).chainComplex
            (ModuleCat.of ℤ ℤ)) (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) 1
          (TopCat.cechNerveCohomologyClass (X := _root_.TopCat.of M) C.openSet
            (fun _ a ↦ C.contractibleSpace_openCoverTupleIntersection a)
            (ULift.{0} (ZMod 2)) 1 (deckCechClass hq C.openSet e he)) := by
  rw [goodCoverDeckClass_eq_comparison IM hq C e he,
    C.cechHomologyLocallyConstantIsoSingularCohomology_def]
  exact TopCat.singularKronecker_cechSingularComparison (X := _root_.TopCat.of M)
    C.openSet C.iUnion_openSet (fun _ a ↦ C.contractibleSpace_openCoverTupleIntersection a)
    (ULift.{0} (ZMod 2)) 1 (deckCechClass hq C.openSet e he)

end TauCeti.SignLine
