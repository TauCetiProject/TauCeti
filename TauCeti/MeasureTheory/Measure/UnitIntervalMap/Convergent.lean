/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi
-/
module

public import TauCeti.MeasureTheory.Measure.UnitIntervalMap

/-!
# Transporting a convergent joint law to the unit interval

An almost-everywhere convergent sequence of random elements can be realized on the unit interval
together with its limit. The construction preserves the entire joint law and every marginal.
The transported sequence converges almost everywhere.

The proof applies the standard-Borel realization theorem once to the joint law on
`S × (ℕ → S)`. It adapts Igor Kortchemski's theorem
`BGW.Probability.exists_tendsto_ae_unitInterval_of_commonSpace` from
`BGW/Probability/SkorokhodRepresentationTransport.lean` in random-trees-lean v1.0.1. This version
also exposes the joint-law equality and allows almost-everywhere measurable input coordinates.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace MeasureTheory.Measure

/-- Realize the joint law of an almost-everywhere convergent sequence and its limit on the unit
interval. The coordinate maps are measurable, their joint law is preserved, and the transported
sequence converges almost everywhere. -/
theorem exists_unitInterval_realization_of_tendsto_ae
    {S Ω : Type*} [TopologicalSpace S] [SecondCountableTopology S]
    [TopologicalSpace.PseudoMetrizableSpace S] [MeasurableSpace S] [BorelSpace S]
    [StandardBorelSpace S] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → S} {Y : Ω → S} (hX : ∀ n, AEMeasurable (X n) μ)
    (hconv : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) :
    ∃ (X' : ℕ → unitInterval → S) (Y' : unitInterval → S),
      (∀ n, Measurable (X' n)) ∧ Measurable Y' ∧
      Measure.map (fun u ↦ (Y' u, fun n ↦ X' n u)) (volume : Measure unitInterval) =
        Measure.map (fun ω ↦ (Y ω, fun n ↦ X n ω)) μ ∧
      (∀ n, Measure.map (X' n) volume = Measure.map (X n) μ) ∧
      Measure.map Y' volume = Measure.map Y μ ∧
      ∀ᵐ u ∂(volume : Measure unitInterval), Tendsto (fun n ↦ X' n u) atTop (𝓝 (Y' u)) := by
  have hY : AEMeasurable Y μ := aemeasurable_of_tendsto_metrizable_ae' hX hconv
  have hF : AEMeasurable (fun ω ↦ (Y ω, fun n ↦ X n ω)) μ :=
    hY.prodMk (AEMeasurable.of_eval hX)
  obtain ⟨f, hf, hfmap⟩ := exists_measurePreserving_from_unitInterval
    (Measure.map (fun ω ↦ (Y ω, fun n ↦ X n ω)) μ)
  let Y' : unitInterval → S := fun u ↦ (f u).1
  let X' : ℕ → unitInterval → S := fun n u ↦ (f u).2 n
  have hY' : Measurable Y' := measurable_fst.comp hf
  have hX' (n : ℕ) : Measurable (X' n) :=
    (measurable_pi_apply n).comp (measurable_snd.comp hf)
  refine ⟨X', Y', hX', hY', ?_, ?_, ?_, ?_⟩
  · simpa only [X', Y'] using hfmap
  · intro n
    have heval : Measurable (fun z : S × (ℕ → S) ↦ z.2 n) :=
      (measurable_pi_apply n).comp measurable_snd
    rw [show X' n = (fun z : S × (ℕ → S) ↦ z.2 n) ∘ f from rfl,
      ← Measure.map_map heval hf, hfmap,
      AEMeasurable.map_map_of_aemeasurable heval.aemeasurable hF]
    rfl
  · rw [show Y' = Prod.fst ∘ f from rfl, ← Measure.map_map measurable_fst hf, hfmap,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hF]
    rfl
  · apply ae_of_ae_map (μ := volume) (f := f)
      (p := fun z : S × (ℕ → S) ↦ Tendsto z.2 atTop (𝓝 z.1)) hf.aemeasurable
    rw [hfmap]
    apply (ae_map_iff hF ?_).2 hconv
    exact measurableSet_tendsto_fun
      (fun n ↦ (measurable_pi_apply n).comp measurable_snd) measurable_fst

end MeasureTheory.Measure
