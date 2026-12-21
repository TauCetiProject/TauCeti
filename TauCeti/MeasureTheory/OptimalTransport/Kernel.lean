/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Kernel.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.MeasurableSpace.Uniformization
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.StandardBorel

/-!
# Selecting and extending conditional couplings

For two Markov kernels with standard Borel targets, a measurable constraint on couplings that
is feasible almost everywhere can be met almost everywhere by a Markov kernel. This permits
selection under a cost bound without assuming that optimal couplings exist. We use the
Jankov–von Neumann theorem via `MeasurableSet.exists_measurable_ae_uniformization`.
`TauCeti.IsCoupling.compProd` extends a base coupling by such conditional couplings.
-/

public section

open MeasureTheory TauCeti

namespace ProbabilityTheory.Kernel

/-- If almost every base point admits a coupling of the two kernel laws satisfying the
measurable constraint `R`, there is a Markov kernel whose laws are such couplings almost
everywhere for the given s-finite base measure. -/
theorem exists_ae_isCoupling_and {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Y] [StandardBorelSpace Z]
    (κ : Kernel X Y) (η : Kernel X Z) [IsMarkovKernel κ] [IsMarkovKernel η]
    {μ : Measure X} [SFinite μ] {R : X → Measure (Y × Z) → Prop}
    (hR : MeasurableSet {p : X × ProbabilityMeasure (Y × Z) | R p.1 p.2.toMeasure})
    (h : ∀ᵐ x ∂μ, ∃ π, IsCoupling π (κ x) (η x) ∧ R x π) :
    ∃ ξ : Kernel X (Y × Z), IsMarkovKernel ξ ∧
      ∀ᵐ x ∂μ, IsCoupling (ξ x) (κ x) (η x) ∧ R x (ξ x) := by
  cases isEmpty_or_nonempty X with
  | inl hX => exact ⟨κ ×ₖ η, inferInstance, .of_forall fun x ↦ isEmptyElim x⟩
  | inr hX =>
    let x := hX.some
    have : Nonempty (ProbabilityMeasure (Y × Z)) := ⟨(κ ×ₖ η).probabilityMeasure x⟩
    let S := {p : X × ProbabilityMeasure (Y × Z) |
      IsCoupling p.2.toMeasure (κ p.1) (η p.1) ∧ R p.1 p.2.toMeasure}
    have hS : MeasurableSet S := by
      have heq (p : X × ProbabilityMeasure (Y × Z)) :
          IsCoupling p.2.toMeasure (κ p.1) (η p.1) ↔
            p.2.map Prod.fst = κ.probabilityMeasure p.1 ∧
            p.2.map Prod.snd = η.probabilityMeasure p.1 := by
        rw [← isCoupling_toMeasure_iff, probabilityMeasure_toMeasure, probabilityMeasure_toMeasure]
      simp only [S, heq, Set.ofPred_and]
      apply MeasurableSet.inter _ hR
      exact (measurableSet_eq_fun
        ((MeasureTheory.measurable_probabilityMeasure_map measurable_fst).comp measurable_snd)
        (κ.measurable_probabilityMeasure.comp measurable_fst)).inter (measurableSet_eq_fun
          ((MeasureTheory.measurable_probabilityMeasure_map measurable_snd).comp measurable_snd)
          (η.measurable_probabilityMeasure.comp measurable_fst))
    obtain ⟨f, hf, hs⟩ := hS.exists_measurable_ae_uniformization μ
    refine ⟨(Probability.samplingKernel _).comap f hf, inferInstance, ?_⟩
    filter_upwards [h, hs] with a ⟨π, hπ, hRπ⟩ ha
    simp only [comap_apply, Probability.samplingKernel_apply]
    exact ha ⟨(a, ⟨π, hπ.isProbabilityMeasure⟩), ⟨hπ, hRπ⟩, rfl⟩

end ProbabilityTheory.Kernel

open ProbabilityTheory

/-- Extend an s-finite coupling by a Markov kernel coupling the fibre laws almost everywhere.
Pairing each base coordinate with its fibre gives a coupling of the composition-products;
projecting back to the base coordinates recovers the original joint law. -/
theorem TauCeti.IsCoupling.compProd {X Y S T : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace S] [MeasurableSpace T] {μ : Measure X} {ν : Measure Y}
    {π : Measure (X × Y)} [SFinite π] {κ : Kernel X S} {η : Kernel Y T}
    [IsSFiniteKernel κ] [IsSFiniteKernel η] {ξ : Kernel (X × Y) (S × T)} [IsMarkovKernel ξ]
    (hπ : IsCoupling π μ ν) (hξ : ∀ᵐ z ∂π, IsCoupling (ξ z) (κ z.1) (η z.2)) :
    let γ := (π ⊗ₘ ξ).map fun z ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))
    IsCoupling γ (μ ⊗ₘ κ) (ν ⊗ₘ η) ∧ γ.map (Prod.map Prod.fst Prod.fst) = π := by
  have h₁ : MeasurePreserving (Prod.map Prod.fst Prod.fst) (π ⊗ₘ ξ) (μ ⊗ₘ κ) :=
    hπ.measurePreserving_fst.compProd measurable_fst (hξ.mono fun _ hz ↦ hz.measurePreserving_fst)
  have h₂ : MeasurePreserving (Prod.map Prod.snd Prod.snd) (π ⊗ₘ ξ) (ν ⊗ₘ η) :=
    hπ.measurePreserving_snd.compProd measurable_snd (hξ.mono fun _ hz ↦ hz.measurePreserving_snd)
  refine ⟨isCoupling_map_prodMk_of_measurePreserving h₁ h₂, ?_⟩
  rw [Measure.map_map (measurable_fst.prodMap measurable_fst) (by fun_prop)]
  have hproj : Prod.map Prod.fst Prod.fst ∘
      (fun z : (X × Y) × S × T ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))) = Prod.fst := rfl
  rw [hproj, ← Measure.fst, Measure.fst_compProd]
