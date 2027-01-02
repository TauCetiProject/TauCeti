/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.Nerve.Values

/-!
# Reading the actual marked nerve class

The forgetful homology isomorphism reads the same actual cycle in the native module
cochain complex, rather than only identifying its carrier group abstractly.
-/

public noncomputable section

open CategoryTheory TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.SignLine

/-- Forgetting the module structure and comparing homology preserves an actual cycle class. -/
theorem forgetful_homologyClass_cycle (K : CochainComplex (ModuleCat.{0} ℤ) ℕ)
    (z : K.X 1) (hz : K.d 1 2 z = 0) :
    ((K.sc 1).mapHomologyIso (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0})).hom
        ((((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapHomologicalComplex _).obj K).homologyπ 1
          (cycle _ z (by exact hz))) =
      K.homologyπ 1 (K.moduleCatCyclesMk z 2 ((ComplexShape.up ℕ).next_eq' rfl) hz) := by
  let F := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
  let L := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  let c := cycle L z (by exact hz)
  let c' := K.moduleCatCyclesMk z 2 ((ComplexShape.up ℕ).next_eq' rfl) hz
  have hc : ((K.sc 1).mapCyclesIso F).hom c = c' := by
    apply K.moduleCat_iCycles_injective 1
    have hi := ConcreteCategory.congr_hom ((K.sc 1).mapCyclesIso_hom_iCycles F) c
    simp only [ConcreteCategory.comp_apply] at hi
    change K.iCycles 1 (((K.sc 1).mapCyclesIso F).hom c) = L.iCycles 1 c at hi
    dsimp only [c] at hi
    erw [i_cycle] at hi
    exact hi.trans (K.iCycles_moduleCatCyclesMk 1 z 2
      ((ComplexShape.up ℕ).next_eq' rfl) hz).symm
  have h := ConcreteCategory.congr_hom ((K.sc 1).homologyπ_comp_mapHomologyIso_hom F) c
  simp only [ConcreteCategory.comp_apply] at h
  change ((K.sc 1).mapHomologyIso F).hom (L.homologyπ 1 c) =
    K.homologyπ 1 (((K.sc 1).mapCyclesIso F).hom c) at h
  rw [hc] at h
  exact h

variable {M E : Type} [TopologicalSpace M] [TopologicalSpace E]
  [MulAction ℤˣ E] {q : E → M} (hq : IsQuotientCoveringMap q ℤˣ)
  {ι : Type} (U : ι → Opens (_root_.TopCat.of M)) (e : ι → E)
  (he : ∀ i, (U i : Set M) ⊆ (hq.isLocalHomeomorph.localInverseAt (e i)).source)
  (hcontract : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
    (TopCat.openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (TopCat.openCoverTupleIntersection U a))

-- Identify the actual cycle through both the Čech–nerve and forgetful homology isomorphisms.
/-- The nerve class used in the original marked singular comparison is the class of the
actual marked nerve cocycle, with no change of its representative. -/
theorem cechNerveCohomologyClass_deckCechClass :
    TopCat.cechNerveCohomologyClass U hcontract (ULift.{0} (ZMod 2)) 1
        (deckCechClass hq U e he) =
      (((TopCat.openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
        (ModuleCat.of ℤ (ULift.{0} (ZMod 2)))).homologyπ 1
        (deckNerveCycle hq U e he
          (TopCat.isPreconnected_piObj_of_contractibleSpace hcontract)) := by
  let hU := TopCat.isPreconnected_piObj_of_contractibleSpace hcontract
  let K := ((TopCat.openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
    (ModuleCat.of ℤ (ULift.{0} (ZMod 2)))
  let F := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
  let L := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  let A := (cechComplexFunctor U).obj
    ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj
  let φ : A ⟶ L :=
    (TopCat.cechComplexLocallyConstantIsoNerveCochains (ULift.{0} (ZMod 2)) hU).hom
  have hz : L.d 1 2 (deckNerveOne hq U e he hU) = 0 :=
    deckNerveOne_d hq U e he hU
  have hm := homologyMap_cycle_eq A L φ (deckCechOne hq U e he)
    (deckNerveOne hq U e he hU) (deckCechOne_d hq U e he) hz rfl
  change ((K.sc 1).mapHomologyIso F).hom
      (HomologicalComplex.homologyMap φ 1
        (A.homologyπ 1 (cycle A (deckCechOne hq U e he) (deckCechOne_d hq U e he)))) = _
  rw [hm]
  exact forgetful_homologyClass_cycle K (deckNerveOne hq U e he hU)
    (deckNerveOne_d hq U e he hU)

section GoodCoverCyclePairing

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [ChartedSpace HM M]
  (C : SmoothGoodCover IM (M := M)) (f : C.Index → E)
  (hf : ∀ i, (C.openSet i : Set M) ⊆ (hq.isLocalHomeomorph.localInverseAt (f i)).source)

-- Match the actual class and cycle through the native homology comparison and its inverse.
/-- The original marked singular class evaluates on the singular image of a nerve cycle
as its actual marked cochain evaluates on that cycle. -/
theorem goodCoverDeckClass_kronecker_nerve_cycle
    (z : ((TopCat.openCoverNerve (X := _root_.TopCat.of M) C.openSet).chainComplex
      (ModuleCat.of ℤ ℤ)).cycles 1) :
    (_root_.TopCat.of M).singularKronecker ℤ 1 (goodCoverDeckClass IM hq C f hf)
        ((TopCat.singularHomologyIsoOpenCoverNerveHomology (X := _root_.TopCat.of M)
          C.openSet (ModuleCat.of ℤ ℤ) C.iUnion_openSet
          (fun _ a ↦ C.contractibleSpace_openCoverTupleIntersection a) 1).inv
          (((TopCat.openCoverNerve (X := _root_.TopCat.of M) C.openSet).chainComplex
            (ModuleCat.of ℤ ℤ)).homologyπ 1 z)) =
      deckNerveOne hq C.openSet f hf (fun _ a ↦ C.isPreconnected_pi_openSet a)
        (((TopCat.openCoverNerve (X := _root_.TopCat.of M) C.openSet).chainComplex
          (ModuleCat.of ℤ ℤ)).iCycles 1 z) := by
  let N := (TopCat.openCoverNerve (X := _root_.TopCat.of M) C.openSet).chainComplex
    (ModuleCat.of ℤ ℤ)
  let H := TopCat.singularHomologyIsoOpenCoverNerveHomology (X := _root_.TopCat.of M)
    C.openSet (ModuleCat.of ℤ ℤ) C.iUnion_openSet
    (fun _ a ↦ C.contractibleSpace_openCoverTupleIntersection a) 1
  have hp := ConcreteCategory.congr_hom (goodCoverDeckClass_kronecker IM hq C f hf)
    (H.inv (N.homologyπ 1 z))
  dsimp only [H, N] at hp
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at hp
  rw [cechNerveCohomologyClass_deckCechClass] at hp
  have hn := ConcreteCategory.congr_hom
    (ChainComplex.kronecker_homologyπ (k := ℤ) (X := N)
      (Y := ModuleCat.of ℤ (ULift.{0} (ZMod 2))) 1
      (deckNerveCycle hq C.openSet f hf
        (fun _ a ↦ C.isPreconnected_pi_openSet a))) z
  dsimp only [N] at hn
  simp only [ConcreteCategory.comp_apply] at hn
  erw [iCycles_deckNerveCycle] at hn
  exact hp.trans hn

end GoodCoverCyclePairing

end TauCeti.SignLine
