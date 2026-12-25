/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib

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
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → β} {Y : Ω → ℝ} {h : β → E}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (hh : AEStronglyMeasurable h (μ.map X))
    (hYh : Integrable (fun ω ↦ Y ω • h (X ω)) μ) :
    ∫ ω, (∫ y, y ∂condDistrib Y X μ (X ω)) • h (X ω) ∂μ = ∫ ω, Y ω • h (X ω) ∂μ := by
  by_cases hE : CompleteSpace E
  swap
  · -- Bochner integrals in an incomplete space are zero.
    simp only [integral_of_not_completeSpace hE]
  have hlaw := compProd_map_condDistrib hX hY
  have hf : AEStronglyMeasurable (fun p : β × ℝ ↦ p.2 • h p.1) (μ.map fun ω ↦ (X ω, Y ω)) :=
    measurable_snd.aestronglyMeasurable.smul
      (AEStronglyMeasurable.comp_measurable (by rwa [← Measure.fst, Measure.fst_map_prodMk₀ hX hY])
        measurable_fst)
  have hint := (integrable_map_measure hf (hX.prodMk hY)).2 hYh
  have hprod := integral_map (hX.prodMk hY) hf
  rw [← hlaw] at hint hprod
  rw [← hprod, Measure.integral_compProd hint]
  simp only [integral_smul_const]
  have hm : StronglyMeasurable fun x ↦ ∫ y, y ∂condDistrib Y X μ x :=
    stronglyMeasurable_id.integral_kernel
  exact (integral_map hX (hm.aestronglyMeasurable.smul hh)).symm

end ProbabilityTheory
