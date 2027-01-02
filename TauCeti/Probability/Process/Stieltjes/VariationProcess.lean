/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.IntegrableVariation
public import TauCeti.Probability.Process.Stieltjes.Doleans

/-!
# The Doléans measure of the variation process

Let `X` be a process of finite variation (`TauCeti.HasFiniteVariation`) with strongly measurable
values in an extended pseudometric space, and let `V = TauCeti.variationProcess X a` be its
variation process from a time `a`. The paths of `V` are nondecreasing and right-continuous, so `V`
has a Doléans measure `P.doleansMeasureOfMono V`. This file shows that the Stieltjes measures of the
paths of `V` form a measurable family, which is the hypothesis of the formulas for the Doléans
measure such as `MeasureTheory.Measure.doleansMeasureOfMono_apply`, and, for an s-finite `P`,
computes the total mass of the Doléans measure. In particular the Doléans measure of `V` is finite
if `X` has integrable variation (`TauCeti.HasIntegrableVariation`). The process `X` need not be
adapted to a filtration.

The time index is a second-countable linear order with its order topology and compact closed
intervals. It may have gaps, as `ℕ` has.

## Main statements

* `TauCeti.HasFiniteVariation.measurable_stieltjesMeasureOfMono_variationProcess`: the Stieltjes
  measures of the paths of the variation process form a measurable family.
* `TauCeti.HasFiniteVariation.doleansMeasureOfMono_variationProcess_univ`: the total mass of the
  Doléans measure of the variation process is the expected total variation of `X`, if `P` is
  s-finite.
* `TauCeti.HasIntegrableVariation.isFiniteMeasure_doleansMeasureOfMono_variationProcess`: the
  Doléans measure of the variation process of a process of integrable variation is finite.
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

/-- If `P` is s-finite, the total mass of the Doléans measure of the variation process, from any
starting time, of a process of finite variation with strongly measurable values is the expected
total variation of the process, which may be infinite. -/
theorem doleansMeasureOfMono_variationProcess_univ {P : Measure Ω} [SFinite P]
    (hX : HasFiniteVariation X) (hXm : ∀ t, StronglyMeasurable (X t)) (a : ι) :
    P.doleansMeasureOfMono (TauCeti.variationProcess X a) univ
      = ∫⁻ ω, eVariationOn (X · ω) univ ∂P := by
  rw [Measure.doleansMeasureOfMono_univ_eq_lintegral_eVariationOn
    (hX.measurable_stieltjesMeasureOfMono_variationProcess hXm a)
    (fun ω ↦ (hX.locallyBoundedVariationOn ω).monotone_variationProcess a)
    (hX.variationProcess a).isRightContinuous]
  exact lintegral_congr fun ω ↦
    (hX.locallyBoundedVariationOn ω).eVariationOn_variationProcess a

end TauCeti.HasFiniteVariation

namespace TauCeti.HasIntegrableVariation

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι]
  [BorelSpace ι] [PseudoEMetricSpace E] {X : ι → Ω → E}

/-- The Doléans measure of the variation process, from any starting time, of a process of integrable
variation is finite. Neither measurability of the process nor any assumption on `P` is needed, since
the Doléans measure is `0` if `P` is not s-finite or the Stieltjes measures of the paths of the
variation process do not form a measurable family. -/
theorem isFiniteMeasure_doleansMeasureOfMono_variationProcess {P : Measure Ω}
    (hX : HasIntegrableVariation X P) (a : ι) :
    IsFiniteMeasure (P.doleansMeasureOfMono (TauCeti.variationProcess X a)) := by
  have hX_fv := hX.hasFiniteVariation
  by_cases hP : SFinite P
  swap
  · rw [Measure.doleansMeasureOfMono_of_not_sfinite _ hP]
    infer_instance
  by_cases hm : Measurable fun ω ↦ stieltjesMeasureOfMono (TauCeti.variationProcess X a · ω)
  swap
  · rw [Measure.doleansMeasureOfMono_of_not_measurable P hm]
    infer_instance
  refine ⟨?_⟩
  rw [Measure.doleansMeasureOfMono_univ_eq_lintegral_eVariationOn hm
    (fun ω ↦ (hX_fv.locallyBoundedVariationOn ω).monotone_variationProcess a)
    (hX_fv.variationProcess a).isRightContinuous]
  exact (hX.variationProcess a).lintegral_eVariationOn_lt_top

end TauCeti.HasIntegrableVariation
