/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average

/-!
# Basic properties of averages

By convention, the Bochner integral vanishes whenever the codomain is not complete
(`MeasureTheory.integral_of_not_completeSpace`) or the integrand is not integrable
(`MeasureTheory.integral_undef`). The same holds for the average `⨍ x, f x ∂μ` (and in particular
for the set average `⨍ x in s, f x ∂μ`, where `μ` is replaced by `μ.restrict s`).

## Main results

* `MeasureTheory.average_of_not_completeSpace`: `⨍ x, f x ∂μ = 0` when `¬CompleteSpace E`.
* `MeasureTheory.average_undef`: `⨍ x, f x ∂μ = 0` when `¬Integrable f μ`.
-/

public section

namespace MeasureTheory

/-- In an incomplete codomain every average is `0`, by convention
(`MeasureTheory.integral_of_not_completeSpace`). -/
theorem average_of_not_completeSpace {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} (hE : ¬CompleteSpace E) :
    ⨍ x, f x ∂μ = 0 := by
  rw [average, integral_of_not_completeSpace hE]

/-- The average of a function that is not integrable is `0`, by convention
(`MeasureTheory.integral_undef`). Since `IntegrableOn f s μ` is `Integrable f (μ.restrict s)`,
this applies to set averages `⨍ x in s, f x ∂μ` as well. -/
theorem average_undef {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} (h : ¬Integrable f μ) :
    ⨍ x, f x ∂μ = 0 := by
  rw [average_eq, integral_undef h, smul_zero]

end MeasureTheory
