/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Group.Convolution

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Group.Convolution.Translation
import TauCeti.Probability.MarkovChain.RandomWalk

/-!
# Relative entropy of a convolution

The convolution `μ ∗ ν` is the mixture of the translates `ν.map (x + ·)` over `x ∼ μ`, that is,
the composition of `μ` with the kernel `MeasureTheory.Measure.additiveWalk ν`. Convexity of
relative entropy along a mixture (`MeasureTheory.Measure.klDiv_comp_le_lintegral`) therefore bounds
the relative entropy of `μ ∗ ν` against a fixed finite measure by the average of the relative
entropies of the translates.

## Main statements

* `TauCeti.klDiv_conv_le_lintegral`: `klDiv (μ ∗ ν) ρ ≤ ∫⁻ x, klDiv (ν.map (x + ·)) ρ ∂μ`.
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory

namespace TauCeti

/-- **Convexity of relative entropy along translates.** The convolution `μ ∗ ν` is the mixture of
the translates `ν.map (x + ·)` over `x ∼ μ`, so its relative entropy against a fixed finite
measure `ρ` is at most the average of the relative entropies of those translates. -/
theorem klDiv_conv_le_lintegral {M : Type*} [MeasurableSpace M] [AddMonoid M] [MeasurableAdd₂ M]
    [MeasurableSpace.CountablyGenerated M] (μ ν ρ : Measure M) [IsProbabilityMeasure μ]
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    klDiv (μ ∗ ν) ρ ≤ ∫⁻ x, klDiv (ν.map (x + ·)) ρ ∂μ := by
  have hκμ : Measure.additiveWalk ν ∘ₘ μ = μ ∗ ν := by
    rw [funext (Measure.additiveWalk_apply ν)]
    simpa only [id_eq, Measure.map_id] using Measure.bind_map_add_eq_conv μ ν measurable_id
  simpa only [hκμ, Measure.additiveWalk_apply] using
    ρ.klDiv_comp_le_lintegral (κ := Measure.additiveWalk ν) (μ := μ)

end TauCeti
