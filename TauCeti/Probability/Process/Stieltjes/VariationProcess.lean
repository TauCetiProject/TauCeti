/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.FiniteVariation
public import TauCeti.Probability.Process.Stieltjes.Doleans
import TauCeti.MeasureTheory.Measure.Stieltjes.Variation

/-!
# The Doléans measure of the variation process

Let `X` be a process of finite variation (`TauCeti.HasFiniteVariation`) with strongly measurable
values in an extended pseudometric space, and let `V = TauCeti.variationProcess X a` be its
variation process from a time `a`. The paths of `V` are nondecreasing and right-continuous, so `V`
has a Doléans measure `P.doleansMeasureOfMono V`. This file shows that the Stieltjes measures of the
paths of `V` form a measurable family, which is the hypothesis of the formulas for the Doléans
measure such as `MeasureTheory.Measure.doleansMeasureOfMono_apply`, and computes the total mass of
the Doléans measure. The process `X` need not be adapted to a filtration.

The time index is a second-countable linear order with its order topology and compact closed
intervals. It may have gaps, as `ℕ` has.

## Main statements

* `TauCeti.HasFiniteVariation.measurable_stieltjesMeasureOfMono_variationProcess`: the Stieltjes
  measures of the paths of the variation process form a measurable family.
* `TauCeti.HasFiniteVariation.doleansMeasureOfMono_variationProcess_univ`: the total mass of the
  Doléans measure of the variation process is the expected total variation of `X`.
-/

public section

open MeasureTheory Set

namespace TauCeti.HasFiniteVariation

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι]
  [BorelSpace ι] [PseudoEMetricSpace E] {X : ι → Ω → E}

/-- The Stieltjes measures of the paths of the variation process, from any starting time, of a
process of finite variation with strongly measurable values form a measurable family. -/
theorem measurable_stieltjesMeasureOfMono_variationProcess (hX : HasFiniteVariation X)
    (hXm : ∀ t, StronglyMeasurable (X t)) (a : ι) :
    Measurable fun ω ↦ stieltjesMeasureOfMono (TauCeti.variationProcess X a · ω) :=
  measurable_stieltjesMeasureOfMono
    (fun _ ↦ measurable_variationProcess (fun s _ ↦ hXm s)
      fun ω ↦ (hX.isRightContinuous ω).isRightContinuousOn)
    (fun ω ↦ (hX.locallyBoundedVariationOn ω).monotone_variationProcess a)
    (hX.variationProcess a).isRightContinuous

/-- The total mass of the Doléans measure of the variation process, from any starting time, of a
process of finite variation with strongly measurable values is the expected total variation of the
process, which may be infinite. -/
theorem doleansMeasureOfMono_variationProcess_univ {P : Measure Ω} [SFinite P]
    (hX : HasFiniteVariation X) (hXm : ∀ t, StronglyMeasurable (X t)) (a : ι) :
    P.doleansMeasureOfMono (TauCeti.variationProcess X a) univ
      = ∫⁻ ω, eVariationOn (X · ω) univ ∂P := by
  rw [Measure.doleansMeasureOfMono_apply
    (hX.measurable_stieltjesMeasureOfMono_variationProcess hXm a) .univ]
  refine lintegral_congr fun ω ↦ ?_
  have hω := hX.locallyBoundedVariationOn ω
  rw [preimage_univ, (hω.monotone_variationProcess a).stieltjesMeasureOfMono_univ_eq_eVariationOn
    ((hX.variationProcess a).isRightContinuous ω), hω.eVariationOn_variationProcess a]

end TauCeti.HasFiniteVariation
