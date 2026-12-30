/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# The probability measure with given real point masses

A nonnegative real function `p` with sum `1` is the family of point masses of a probability
measure. This is the real-valued form of the passage from a `PMF` to a measure, for masses given by
an explicit real series.
-/

public section

namespace MeasureTheory

/-- A nonnegative function `p` with sum `1` is the family of real point masses of a probability
measure. -/
theorem exists_isProbabilityMeasure_measureReal_singleton_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (h : HasSum p 1) :
    ∃ μ : Measure α, IsProbabilityMeasure μ ∧ ∀ x, μ.real {x} = p x := by
  refine ⟨Measure.sum fun x ↦ ENNReal.ofReal (p x) • Measure.dirac x,
    HasSum.isProbabilityMeasure_sum_dirac (d := id) hp h, fun x ↦ ?_⟩
  rw [measureReal_def, Measure.sum_smul_dirac_singleton, ENNReal.toReal_ofReal (hp x)]

end MeasureTheory
