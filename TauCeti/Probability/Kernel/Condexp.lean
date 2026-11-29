/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Conditional event probabilities and kernel composition

A kernel that gives the conditional probability of an event also gives the mass of that
event in the pushforward of the sample measure restricted to a conditioning event.
-/

public section

open ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- If `κ (X ω)` gives the conditional probability that `Y ω` lies in `B` given `m`, then
on each `m`-measurable event `A`, the law of `Y` under `μ.restrict A` agrees on `B` with
the composition of `κ` and the law of `X` under the same restriction. -/
theorem map_restrict_apply_eq_comp_of_condExp_indicator
    {Ω α β : Type*} {m mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure Ω) [IsFiniteMeasure μ] {κ : Kernel α β} [IsFiniteKernel κ]
    {X : Ω → α} {Y : Ω → β} (hm : m ≤ mΩ) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {A : Set Ω} (hA : MeasurableSet[m] A) {B : Set β} (hB : MeasurableSet B)
    (h : μ[(Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) | m] =ᵐ[μ] fun ω => (κ (X ω)).real B) :
    (μ.restrict A).map Y B = (κ ∘ₘ (μ.restrict A).map X) B := by
  have hYB : Integrable ((Y ⁻¹' B).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator₀ (hY.nullMeasurableSet_preimage hB)
  have hκB := (κ.measurable_coe hB).comp_aemeasurable hX
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  calc
    _ = ∫ ω in A, (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
      rw [map_apply_of_aemeasurable hY.restrict hB,
        integral_indicator₀ (hY.restrict.nullMeasurableSet_preimage hB),
        setIntegral_one_eq_measureReal, measureReal_def]
    _ = ∫ ω in A, μ[(Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) | m] ω ∂μ :=
      (setIntegral_condExp (μ := μ) hm hYB hA).symm
    _ = ∫ ω in A, (κ (X ω)).real B ∂μ :=
      integral_congr_ae (ae_restrict_of_ae h)
    _ = _ := by
      rw [bind_apply hB κ.aemeasurable,
        lintegral_map' (κ.measurable_coe hB).aemeasurable hX.restrict]
      exact integral_toReal hκB.restrict (.of_forall fun _ => measure_lt_top _ _)

end MeasureTheory.Measure
