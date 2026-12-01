/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The pointwise adjoint of an `Lᵖ` operator field

Taking adjoints is an isometry for the operator norm. Hence the pointwise adjoint of an operator
field in `Lᵖ` is in `Lᵖ`. For the derivative of a vector field, this puts the symmetric and
antisymmetric parts of the derivative in the same `Lᵖ` space as the derivative.

## Main statements

* `MeasureTheory.MemLp.adjoint`: if `U ∈ Lᵖ`, then `x ↦ (U x)†` is in `Lᵖ`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α 𝕜 V W : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [CompleteSpace W] {p : ℝ≥0∞} {U : α → V →L[𝕜] W}

/-- If an operator field between Hilbert spaces is in `Lᵖ`, then its pointwise adjoint is in
`Lᵖ`. -/
theorem MemLp.adjoint (hU : MemLp U p μ) :
    MemLp (fun x ↦ ContinuousLinearMap.adjoint (U x)) p μ :=
  hU.of_le (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable
    hU.aestronglyMeasurable) (ae_of_all _ fun x ↦ (ContinuousLinearMap.adjoint.norm_map (U x)).le)

end MeasureTheory
