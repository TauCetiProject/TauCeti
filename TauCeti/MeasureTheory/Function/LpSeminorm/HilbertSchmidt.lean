/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# The pointwise Hilbert–Schmidt norm of an `Lᵖ` operator field

On a finite-dimensional source the Hilbert–Schmidt norm is continuous for the operator norm and
bounded by a multiple of it. Hence the pointwise Hilbert–Schmidt norm of an operator field in
`Lᵖ` is in `Lᵖ`. For `p = 2`, `MeasureTheory.MemLp.integrable_sq` then gives the integrability of
`x ↦ ‖U x‖_HS²`.

## Main statements

* `MeasureTheory.MemLp.hilbertSchmidtNorm`: if `U ∈ Lᵖ`, then `x ↦ ‖U x‖_HS` is in `Lᵖ`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α 𝕜 V W : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  {p : ℝ≥0∞} {U : α → V →L[𝕜] W}

/-- If an operator field with finite-dimensional source is in `Lᵖ` for the operator norm, then its
pointwise Hilbert–Schmidt norm is in `Lᵖ`. -/
theorem MemLp.hilbertSchmidtNorm (hU : MemLp U p μ) :
    letI := FiniteDimensional.completeSpace 𝕜 V
    MemLp (fun x ↦ (U x).hilbertSchmidtNorm) p μ := by
  let := FiniteDimensional.completeSpace 𝕜 V
  refine hU.of_le_mul (c := (ContinuousLinearMap.id 𝕜 V).hilbertSchmidtNorm)
    (ContinuousLinearMap.continuous_hilbertSchmidtNorm.comp_aestronglyMeasurable
      hU.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (U x).hilbertSchmidtNorm_nonneg, mul_comm]
  simpa only [ContinuousLinearMap.comp_id] using
    (U x).hilbertSchmidtNorm_comp_le_left_of_finiteDimensional (ContinuousLinearMap.id 𝕜 V)

end MeasureTheory
