/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Weighted integrals of conditional means

Integrating the mean of a conditional distribution against a function of the conditioning
variable gives the same result as integrating the original response against that function.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- The conditional mean of a real response can replace it in an integral weighted by a
function measurable almost everywhere under the covariate law, provided the weighted
response is integrable. -/
theorem integral_condDistrib_smul {Ω β E : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → β} {Y : Ω → ℝ} {h : β → E}
    (hX : Measurable X) (hY : Integrable Y μ) (hh : AEStronglyMeasurable h (μ.map X))
    (hYh : Integrable (fun ω ↦ Y ω • h (X ω)) μ) :
    ∫ ω, (∫ y, y ∂condDistrib Y X μ (X ω)) • h (X ω) ∂μ = ∫ ω, Y ω • h (X ω) ∂μ := by
  refine Eq.trans ?_ (TauCeti.MeasureTheory.integral_condExp_smul hX.comap_le hY
    (hh.comp_ae_measurable' hX.aemeasurable) hYh)
  exact integral_congr_ae ((condExp_ae_eq_integral_condDistrib' hX hY).symm.mono
    fun ω hω ↦ congrArg (· • h (X ω)) hω)

end ProbabilityTheory
