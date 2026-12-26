/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Real-valued measures of boxes under finite product measures

The real-valued form of `MeasureTheory.Measure.pi_pi`: under a finite product of σ-finite
measures, the real measure of a box `Set.univ.pi s` is the product of the real measures of its
sides. This is the analogue for `MeasureTheory.Measure.pi` of Mathlib's
`MeasureTheory.measureReal_prod_prod`.

## Main statements

* `MeasureTheory.measureReal_pi_pi`: `(Measure.pi μ).real (Set.univ.pi s) = ∏ i, (μ i).real (s i)`.
-/

public section

namespace MeasureTheory

/-- Under a finite product of σ-finite measures, the real measure of a box is the product of the
real measures of its sides. -/
@[simp]
theorem measureReal_pi_pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (s : ∀ i, Set (α i)) :
    (Measure.pi μ).real (Set.univ.pi s) = ∏ i, (μ i).real (s i) := by
  simp only [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]

end MeasureTheory
