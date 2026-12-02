/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average

/-!
# Averages commute with continuous linear maps

For a continuous linear map `L` and an integrable function `φ`, `⨍ L ∘ φ = L (⨍ φ)`
(`ContinuousLinearMap.average_comp_comm`). Applied to `μ.restrict s` this is the statement for set
averages: the average over `s` of the columns, entries or contractions of a matrix-valued function
are the columns, entries or contractions of its average. It is the average counterpart of
`ContinuousLinearMap.integral_comp_comm`.
-/

public section

open MeasureTheory

/-- **A continuous linear map commutes with averages** of integrable functions:
`⨍ x, L (φ x) ∂μ = L (⨍ x, φ x ∂μ)`. -/
theorem ContinuousLinearMap.average_comp_comm {X E F 𝕜 : Type*} [MeasurableSpace X]
    {μ : Measure X} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[𝕜] F) {φ : X → E} (hφ : Integrable φ μ) :
    ⨍ x, L (φ x) ∂μ = L (⨍ x, φ x ∂μ) := by
  rw [average_eq, average_eq, L.integral_comp_comm hφ, ← map_smul_of_tower]
