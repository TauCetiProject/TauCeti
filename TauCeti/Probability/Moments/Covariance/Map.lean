/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.CovarianceBilin
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Covariance of the image of a measure under a continuous linear map

`MeasureTheory.MemLp.covarianceBilin_map` generalizes Mathlib's
`ProbabilityTheory.covarianceBilin_map` to targets without second countability. This applies
for instance to the inclusion of a separable subspace.
-/

public section

open MeasureTheory ProbabilityTheory

/-- The covariance form of the image of a measure with finite second moment under a continuous
linear map `L` is the covariance form of the measure, composed with the adjoint of `L`. The target
need not be second countable. -/
theorem MeasureTheory.MemLp.covarianceBilin_map {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [MeasurableSpace F]
    [BorelSpace F] {μ : Measure E} [IsFiniteMeasure μ] (h : MemLp id 2 μ) (L : E →L[ℝ] F)
    (u v : F) :
    covarianceBilin (μ.map L) u v = covarianceBilin μ (L.adjoint u) (L.adjoint v) := by
  have hL : MemLp (fun x ↦ L x) 2 μ := L.comp_memLp' h
  rw [covarianceBilin_apply hL.id_map, covarianceBilin_apply h]
  simp only [id, (h.integrable one_le_two).integral_id_map]
  rw [integral_map hL.aemeasurable (by fun_prop)]
  simp [← map_sub, ← L.adjoint_inner_left]
