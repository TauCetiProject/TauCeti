/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Normed.Module.Seminorm.Synthesis
public import TauCeti.Probability.RandomSums.Norm
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm

/-!
# Moments of the synthesis seminorm

The synthesis seminorm `TauCeti.synthesisSeminorm 𝕜 x` of a finite tuple `x` of vectors is the
seminorm `z ↦ ‖∑ i, z i • x i‖` on the coefficient space `ι → 𝕜`. Its moments under the product of
copies of a coefficient law `ν` are the random norms `MeasureTheory.Measure.lawNorm ν p x`, for
every law. Results on the moments of a seminorm under a measure on a finite-dimensional space
therefore apply to random sums.

## Main results

* `MeasureTheory.Measure.eLpNorm_synthesisSeminorm`: its `Lᵖ` norm under the product law is the
  random norm of the tuple.
* `MeasureTheory.Measure.integral_synthesisSeminorm_sq`: its second moment as a real integral.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

open TauCeti

variable {𝕜 ι E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The `Lᵖ` norm of the synthesis seminorm of `x` under the product of copies of `ν` is the random
norm of `x`, for every law and every exponent. -/
@[simp]
theorem eLpNorm_synthesisSeminorm (ν : Measure 𝕜) (p : ℝ≥0∞) (x : ι → E) :
    eLpNorm (synthesisSeminorm 𝕜 x) p (Measure.pi fun _ ↦ ν) = ν.lawNorm p x := by
  have hc : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • x i := by fun_prop
  rw [funext (synthesisSeminorm_apply x), lawNorm_def]
  exact eLpNorm_norm_of_seminormedAddGroup _ hc.aestronglyMeasurable

/-- The second moment of the synthesis seminorm of `x` under the product of copies of `ν` is the
square of the random `L²` norm of `x`. Both sides are `0` when that norm is infinite. -/
theorem integral_synthesisSeminorm_sq (ν : Measure 𝕜) (x : ι → E) :
    ∫ z, synthesisSeminorm 𝕜 x z ^ 2 ∂Measure.pi (fun _ : ι ↦ ν) = (ν.lawNorm 2 x).toReal ^ 2 := by
  have hc : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • x i := by fun_prop
  simp only [synthesisSeminorm_apply, lawNorm_def]
  exact integral_norm_sq_eq_toReal_eLpNorm_sq hc.aestronglyMeasurable

end MeasureTheory.Measure
