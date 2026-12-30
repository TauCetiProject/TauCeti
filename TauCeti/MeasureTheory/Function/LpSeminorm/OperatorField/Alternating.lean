/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Pulling alternating maps back along an operator field

An essentially bounded field of linear maps induces an essentially bounded field of operators
on alternating maps. For a field of derivatives this provides the pointwise operator in the
pullback of differential forms on Lᵖ spaces.
-/

public section

namespace MeasureTheory

/-- Simultaneous precomposition in all alternating slots preserves essential boundedness. -/
theorem MemLp.compContinuousLinearMapCLM {𝕜 X E F : Type*} [NontriviallyNormedField 𝕜]
    [MeasurableSpace X] {μ : Measure X} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {A : X → E →L[𝕜] F} (hA : MemLp A ⊤ μ)
    (ι G : Type*) [Fintype ι] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] :
    MemLp (fun x ↦ ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ι := ι) (F := G) (A x)) ⊤ μ := by
  have hm := hA.aestronglyMeasurable
  rw [memLp_exponent_top hm] at hA
  refine memLp_top_of_bound_eNorm (ε := (F [⋀^ι]→L[𝕜] G) →L[𝕜] (E [⋀^ι]→L[𝕜] G))
    ((ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM
      (ι := ι) (G := G)).comp_aestronglyMeasurable hm)
    ((eLpNormEssSup A μ).toNNReal ^ Fintype.card ι) ?_
  filter_upwards [eNorm_ae_le_eLpNormEssSup A μ] with x hx
  have hx' : ‖A x‖ ≤ (eLpNormEssSup A μ).toReal := by
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hA.ne hx
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), toReal_eNorm,
    ENNReal.coe_toReal, NNReal.coe_pow, ENNReal.coe_toNNReal_eq_toReal]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun α ↦ ?_
  rw [ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, mul_comm]
  exact (α.norm_compContinuousLinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' _)
      (norm_nonneg _))

end MeasureTheory
