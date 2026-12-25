/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Almost every real number is irrational

The rational numbers are countable, so the set of irrational numbers has null complement for every
measure on `ℝ` whose singletons are null, such as Lebesgue measure
(`MeasureTheory.Measure.measure_compl_setOf_irrational`).
-/

public section

open MeasureTheory Set

namespace MeasureTheory.Measure

/-- Almost every real number is irrational, for any measure whose singletons are null. -/
theorem measure_compl_setOf_irrational (μ : Measure ℝ) [NullSingletonClass μ] :
    μ {x : ℝ | Irrational x}ᶜ = 0 := by
  rw [show {x : ℝ | Irrational x}ᶜ = range ((↑) : ℚ → ℝ) by ext x; simp [Irrational]]
  exact (countable_range _).measure_zero _

end MeasureTheory.Measure
