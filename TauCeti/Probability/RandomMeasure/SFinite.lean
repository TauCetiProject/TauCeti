/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMeasure.Intensity

import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.Probability.ConditionalProbability

/-!
# S-finiteness of the intensity of a random measure

The intensity measure `B ↦ 𝔼 N(B)` of a random measure `N` can be infinite on every set of positive
mass, even when `N` is almost surely finite on each member of a countable cover of the space. It is
nevertheless s-finite in that case, so that Tonelli's theorem applies to it.

## Main results

* `AEMeasurable.sFinite_intensity`: the intensity of a random measure on an s-finite
  space is s-finite when the random measure is almost surely finite on each set of some countable
  measurable cover.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N : Ω → Measure X}

/-- The restriction of the intensity of a random measure to a set `D` on which the random measure
is almost surely finite is s-finite. -/
private theorem sFinite_restrict_intensity [SFinite P] (hN : Measurable N) {D : Set X}
    (hD : MeasurableSet D) (hfin : ∀ᵐ ω ∂P, N ω D ≠ ∞) : SFinite ((intensity P N).restrict D) := by
  -- Normalize `N ω` on `D` and move its mass there into a density of `P`.
  have hm : Measurable fun ω ↦ N ω D := (measurable_coe hD).comp hN
  let η : Kernel Ω X :=
    { toFun := fun ω ↦ ProbabilityTheory.cond (N ω) D
      measurable' := hN.cond_const hD }
  have : IsFiniteKernel η := ⟨1, ENNReal.one_lt_top, fun ω ↦ by
    change ProbabilityTheory.cond (N ω) D univ ≤ 1
    exact prob_le_one⟩
  suffices h : (intensity P N).restrict D = (P.withDensity fun ω ↦ N ω D).bind η by
    rw [h]
    infer_instance
  ext B hB
  rw [restrict_apply hB, intensity_apply hN.aemeasurable (hB.inter hD),
    bind_apply hB η.measurable.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hm (η.measurable_coe hB)]
  refine lintegral_congr_ae (hfin.mono fun ω hω ↦ ?_)
  change N ω (B ∩ D) = N ω D * ProbabilityTheory.cond (N ω) D B
  simpa only [smul_apply, smul_eq_mul, restrict_apply hB] using
    congrArg (fun ν : Measure X ↦ ν B) (measure_smul_cond hω).symm

/-- **S-finiteness of the intensity.** If countably many measurable sets, on each of which a random
measure `N` on an s-finite space `(Ω, P)` is almost surely finite, cover `X`, then the intensity
measure of `N` is s-finite. The mean masses of these sets may be infinite. -/
theorem _root_.AEMeasurable.sFinite_intensity [SFinite P] (hN : AEMeasurable N P)
    (h : IsCountablySpanning {D | MeasurableSet D ∧ ∀ᵐ ω ∂P, N ω D ≠ ∞}) :
    SFinite (intensity P N) := by
  obtain ⟨A, hA, hAu⟩ := h
  rw [intensity_congr hN.ae_eq_mk]
  have h (n : ℕ) := sFinite_restrict_intensity hN.measurable_mk (hA n).1 <| by
    filter_upwards [(hA n).2, hN.ae_eq_mk] with ω h h'
    rwa [← h']
  rw [← restrict_univ (μ := intensity P (hN.mk N)), ← hAu]
  exact sfinite_of_absolutelyContinuous restrict_iUnion_le.absolutelyContinuous

end MeasureTheory.Measure
