/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.PathLift

/-!
# Values of the actual marked nerve cochain

The actual Čech–nerve cochain is evaluated on the unit chain of an ordered nerve edge.
Its value is the same marked deck bit at any point of the corresponding overlap.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Simplicial

namespace TauCeti.SignLine

variable {M E : Type} [TopologicalSpace M] [TopologicalSpace E]
  [MulAction ℤˣ E] {q : E → M} (hq : IsQuotientCoveringMap q ℤˣ)
  {ι : Type} (U : ι → Opens (_root_.TopCat.of M)) (e : ι → E)
  (he : ∀ i, (U i : Set M) ⊆ (hq.isLocalHomeomorph.localInverseAt (e i)).source)
  (hU : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
    IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens (_root_.TopCat.of M)) : Set M))

/-- The actual nerve cochain of the marked class has the original deck-bit values. -/
theorem cochainValues_deckCechOne (σ : (TopCat.openCoverNerve U) _⦋1⦌)
    (x : ↥(∏ᶜ fun j ↦ U (σ.val j) : Opens (_root_.TopCat.of M))) :
    cochainValuesEquiv ℤ (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) (TopCat.openCoverNerve U) 1
        ((TopCat.cechComplexLocallyConstantIsoNerveCochains (ULift.{0} (ZMod 2)) hU).hom.f 1
          (deckCechOne hq U e he)) σ =
      ULift.up (deckBit hq (e (σ.val 0)) (e (σ.val 1)) x) := by
  have h := congrFun
    (TopCat.cochainValuesEquiv_cechComplexLocallyConstantIsoNerveCochains_hom_f
      (ULift.{0} (ZMod 2)) hU 1 (deckCechOne hq U e he)) σ
  exact h.trans ((TopCat.cechLocallyConstantComponent_apply_eq_cechLocallyConstantValues
    (ULift.{0} (ZMod 2)) (hU 1) (deckCechOne hq U e he) σ x).symm.trans
      (congrArg (fun f ↦ f x) (deckCechOne_component hq U e he σ.val)))

/-- The actual degree-one nerve cochain obtained from the original marked Čech cochain. -/
@[expose] def deckNerveOne :
    ((TopCat.openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).X 1 ⟶
      ModuleCat.of ℤ (ULift.{0} (ZMod 2)) :=
  (TopCat.cechComplexLocallyConstantIsoNerveCochains (ULift.{0} (ZMod 2)) hU).hom.f 1
    (deckCechOne hq U e he)

/-- The actual nerve cochain evaluates a unit edge chain to the original marked deck bit. -/
theorem deckNerveOne_unit_edge (σ : (TopCat.openCoverNerve U) _⦋1⦌)
    (x : ↥(∏ᶜ fun j ↦ U (σ.val j) : Opens (_root_.TopCat.of M))) :
    deckNerveOne hq U e he hU
        ((TopCat.openCoverNerve U).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ 1) =
      ULift.up (deckBit hq (e (σ.val 0)) (e (σ.val 1)) x) := by
  rw [← cochainValuesEquiv_apply ℤ (ModuleCat.of ℤ (ULift.{0} (ZMod 2)))
    (TopCat.openCoverNerve U) 1]
  exact cochainValues_deckCechOne hq U e he hU σ x

/-- Evaluating the actual marked cochain on a finite indexed edge chain sums its
original local deck bits at the specified overlap points. -/
theorem deckNerveOne_sum_edges (n : ℕ) (σ : ℕ → (TopCat.openCoverNerve U) _⦋1⦌)
    (x : ∀ i, ↥(∏ᶜ fun j ↦ U ((σ i).val j) : Opens (_root_.TopCat.of M))) :
    deckNerveOne hq U e he hU
        (∑ i ∈ Finset.range n,
          (TopCat.openCoverNerve U).ιChainComplex (R := ModuleCat.of ℤ ℤ) (σ i) 1) =
      ∑ i ∈ Finset.range n,
        ULift.up (deckBit hq (e ((σ i).val 0)) (e ((σ i).val 1)) (x i)) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ deckNerveOne_unit_edge hq U e he hU (σ i) (x i)

/-- The actual nerve image of the marked Čech cochain is a cocycle. -/
theorem deckNerveOne_d :
    (((TopCat.openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
      (ModuleCat.of ℤ (ULift.{0} (ZMod 2)))).d 1 2 (deckNerveOne hq U e he hU) = 0 := by
  have h := ConcreteCategory.congr_hom
    ((TopCat.cechComplexLocallyConstantIsoNerveCochains (ULift.{0} (ZMod 2)) hU).hom.comm
      1 2) (deckCechOne hq U e he)
  simp only [ConcreteCategory.comp_apply] at h
  erw [deckCechOne_d, map_zero] at h
  exact h

/-- The actual marked nerve cocycle in the native cycle object. -/
@[expose] def deckNerveCycle :
    (((TopCat.openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
      (ModuleCat.of ℤ (ULift.{0} (ZMod 2)))).cycles 1 :=
  HomologicalComplex.moduleCatCyclesMk _ (deckNerveOne hq U e he hU) 2
    ((ComplexShape.up ℕ).next_eq' rfl)
    (deckNerveOne_d hq U e he hU)

/-- Inclusion of the native cycle object reads the original actual nerve cochain. -/
theorem iCycles_deckNerveCycle :
    (((TopCat.openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
      (ModuleCat.of ℤ (ULift.{0} (ZMod 2)))).iCycles 1 (deckNerveCycle hq U e he hU) =
        deckNerveOne hq U e he hU := by
  rw [deckNerveCycle, HomologicalComplex.iCycles_moduleCatCyclesMk]

end TauCeti.SignLine
