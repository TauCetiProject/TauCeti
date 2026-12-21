/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Kernel.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.MeasurableSpace.Uniformization
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.StandardBorel

/-!
# Selecting conditional couplings

For two Markov kernels on standard Borel spaces, a measurable constraint on couplings that
is feasible almost everywhere can be met almost everywhere by a Markov kernel. This permits
selection under a cost bound without assuming that optimal couplings exist. We use the
Jankov–von Neumann theorem `MeasureTheory.AnalyticSet.exists_measurable_ae_uniformization`.
-/

public section

open MeasureTheory TauCeti

namespace ProbabilityTheory.Kernel

/-- Select couplings of two kernels subject to a measurable constraint `R`. The constraint
and the marginal conditions are imposed almost everywhere for the given base measure. -/
theorem exists_isCoupling_ae {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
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
    let := upgradeStandardBorel X
    let := upgradeStandardBorel (ProbabilityMeasure (Y × Z))
    obtain ⟨f, hf, hs⟩ := hS.analyticSet.exists_measurable_ae_uniformization μ
    refine ⟨(Probability.samplingKernel _).comap f hf, inferInstance, ?_⟩
    filter_upwards [h, hs] with a ⟨π, hπ, hRπ⟩ ha
    simp only [comap_apply, Probability.samplingKernel_apply]
    exact ha ⟨(a, ⟨π, hπ.isProbabilityMeasure⟩), ⟨hπ, hRπ⟩, rfl⟩

end ProbabilityTheory.Kernel
