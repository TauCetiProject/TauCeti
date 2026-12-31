/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.CovarianceBilin
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Mean and covariance of the image of a measure under a continuous linear map

Mathlib computes the mean and the covariance form of the image `μ.map L` of a measure under a
continuous linear map `L : E → F` for a second countable target `F`
(`ContinuousLinearMap.integral_id_map`, `ProbabilityTheory.covarianceBilin_map`). The formulas hold
for every target, because the integrability of the identity under `μ` includes its almost everywhere
strong measurability, which passes to the image. This applies for instance to the inclusion of a
separable subspace.

## Main results

* `TauCeti.integral_id_map_continuousLinearMap`: the mean of `μ.map L` is the image of that of `μ`.
* `TauCeti.covarianceBilin_map_continuousLinearMap`: the covariance form of `μ.map L` is that of `μ`
  composed with the adjoint of `L`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti

/-- The mean of the image of a measure under a continuous linear map `L` is the image under `L` of
the mean. The target need not be second countable. -/
theorem integral_id_map_continuousLinearMap {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure E} (h : Integrable id μ) (L : E →L[𝕜] F) :
    ∫ x, x ∂(μ.map L) = L (∫ x, x ∂μ) := by
  have hL : Integrable (fun x ↦ L x) μ := L.integrable_comp h
  exact (integral_map hL.aemeasurable hL.aestronglyMeasurable.aestronglyMeasurable_id_map).trans
    (L.integral_comp_comm h)

/-- The covariance form of the image of a measure with finite second moment under a continuous
linear map `L` is the covariance form of the measure, composed with the adjoint of `L`. The target
need not be second countable. -/
theorem covarianceBilin_map_continuousLinearMap {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [MeasurableSpace F]
    [BorelSpace F] {μ : Measure E} [IsFiniteMeasure μ] (h : MemLp id 2 μ) (L : E →L[ℝ] F)
    (u v : F) :
    covarianceBilin (μ.map L) u v = covarianceBilin μ (L.adjoint u) (L.adjoint v) := by
  have hL : MemLp (fun x ↦ L x) 2 μ := L.comp_memLp' h
  rw [covarianceBilin_apply hL.id_map, covarianceBilin_apply h]
  simp only [id, integral_id_map_continuousLinearMap (h.integrable one_le_two)]
  rw [integral_map hL.aemeasurable (by fun_prop)]
  simp [← map_sub, ← L.adjoint_inner_left]

end TauCeti
