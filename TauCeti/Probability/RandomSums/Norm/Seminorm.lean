/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Normed.Module.Seminorm.Synthesis
public import TauCeti.Probability.RandomSums.Norm
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm

/-!
# Moments of the synthesis seminorm

The synthesis seminorm `TauCeti.synthesisSeminorm 𝕜 x` of a finite tuple `x` of vectors is the
seminorm `z ↦ ‖∑ i, z i • x i‖` on the coefficient space `ι → 𝕜`. Its moments under the product of
copies of a coefficient law `ν` are the random norms `MeasureTheory.Measure.lawNorm ν p x`, for
every law. More generally, its moments under the joint law of any coefficient vector are those of
the random sum. Results on the moments of a seminorm under a measure on a finite-dimensional space
therefore apply to random sums.

## Main results

* `ProbabilityTheory.HasLaw.eLpNorm_sum_smul_eq_eLpNorm_synthesisSeminorm`: the `Lᵖ` norm of a
  random sum is that of the synthesis seminorm under the joint law of the coefficients, which may
  be dependent. `ProbabilityTheory.HasLaw.integral_synthesisSeminorm_sq` states the case `p = 2`
  with the second moment of the seminorm as a real integral.
* `MeasureTheory.Measure.eLpNorm_synthesisSeminorm`: its `Lᵖ` norm under the product law is the
  random norm of the tuple.
* `MeasureTheory.Measure.integral_synthesisSeminorm_sq`: its second moment as a real integral.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal

variable {𝕜 ι E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

section HasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ρ : Measure (ι → 𝕜)} {Z : Ω → ι → 𝕜}

/-- Let the coefficient vector `Z` have joint law `ρ`. The `Lᵖ` norm of the random sum
`∑ i, Z i • x i` is the `Lᵖ` norm of the synthesis seminorm of `x` under `ρ`, for every exponent.
The coefficients need not be independent. -/
theorem ProbabilityTheory.HasLaw.eLpNorm_sum_smul_eq_eLpNorm_synthesisSeminorm
    (hZ : HasLaw Z ρ P) (p : ℝ≥0∞) (x : ι → E) :
    eLpNorm (fun ω ↦ ∑ i, Z ω i • x i) p P = eLpNorm (synthesisSeminorm 𝕜 x) p ρ := by
  have hc : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • x i := by fun_prop
  rw [funext (synthesisSeminorm_apply x),
    eLpNorm_norm_of_seminormedAddGroup _ hc.aestronglyMeasurable, ← hZ.map_eq]
  exact (eLpNorm_map_measure hc.aestronglyMeasurable hZ.aemeasurable).symm

/-- Let the coefficient vector `Z` have joint law `ρ`. The second moment of the synthesis seminorm
of `x` under `ρ` is the square of the `L²` norm of the random sum `∑ i, Z i • x i`. Both sides are
`0` when that norm is infinite. -/
theorem ProbabilityTheory.HasLaw.integral_synthesisSeminorm_sq (hZ : HasLaw Z ρ P) (x : ι → E) :
    ∫ z, synthesisSeminorm 𝕜 x z ^ 2 ∂ρ =
      (eLpNorm (fun ω ↦ ∑ i, Z ω i • x i) 2 P).toReal ^ 2 := by
  rw [hZ.eLpNorm_sum_smul_eq_eLpNorm_synthesisSeminorm, ← integral_norm_sq_eq_toReal_eLpNorm_sq
    (continuous_synthesisSeminorm x).aestronglyMeasurable]
  simp only [Real.norm_eq_abs, sq_abs]

end HasLaw

namespace MeasureTheory.Measure

/-- The `Lᵖ` norm of the synthesis seminorm of `x` under the product of copies of `ν` is the random
norm of `x`, for every law and every exponent. -/
@[simp]
theorem eLpNorm_synthesisSeminorm (ν : Measure 𝕜) (p : ℝ≥0∞) (x : ι → E) :
    eLpNorm (synthesisSeminorm 𝕜 x) p (Measure.pi fun _ ↦ ν) = ν.lawNorm p x := by
  rw [lawNorm_def]
  exact (HasLaw.id.eLpNorm_sum_smul_eq_eLpNorm_synthesisSeminorm p x).symm

/-- The second moment of the synthesis seminorm of `x` under the product of copies of `ν` is the
square of the random `L²` norm of `x`. Both sides are `0` when that norm is infinite. -/
theorem integral_synthesisSeminorm_sq (ν : Measure 𝕜) (x : ι → E) :
    ∫ z, synthesisSeminorm 𝕜 x z ^ 2 ∂Measure.pi (fun _ : ι ↦ ν) = (ν.lawNorm 2 x).toReal ^ 2 := by
  rw [lawNorm_def]
  exact HasLaw.id.integral_synthesisSeminorm_sq x

end MeasureTheory.Measure
