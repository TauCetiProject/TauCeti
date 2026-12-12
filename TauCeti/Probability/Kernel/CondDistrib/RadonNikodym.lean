/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Conditional probabilities as Radon–Nikodym derivatives

The law of the observations together with an event is dominated by the observation law.
Its derivative identifies the conditional probability of the event on general observation spaces.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace ProbabilityTheory

/-- A conditional probability given an observation is the Radon–Nikodym derivative of the
observation law restricted at the source to the event of interest. -/
theorem condDistrib_apply_ae_eq_rnDeriv {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → X} {g : Ω → Y} (hf : Measurable f) (hg : AEMeasurable g μ)
    {A : Set Y} (hA : MeasurableSet A) :
    (fun x ↦ condDistrib g f μ x A) =ᵐ[μ.map f] 
      ((μ.restrict (g ⁻¹' A)).map f).rnDeriv (μ.map f) := by
  have hac : (μ.restrict (g ⁻¹' A)).map f ≪ μ.map f :=
    (Measure.map_mono Measure.restrict_le_self hf).absolutelyContinuous
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Kernel.measurable_coe _ hA)
    (Measure.measurable_rnDeriv _ _) fun B hB _ ↦ ?_
  rw [setLIntegral_map hB (Kernel.measurable_coe _ hA) hf,
    setLIntegral_preimage_condDistrib hf hg hA hB, Measure.setLIntegral_rnDeriv hac,
    Measure.map_apply hf hB, Measure.restrict_apply (hf hB)]

end ProbabilityTheory
