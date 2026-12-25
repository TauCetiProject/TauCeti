/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Almost every real number is irrational

The rational numbers are countable, so the set of irrational numbers has null complement for
Lebesgue measure (`TauCeti.volume_compl_setOf_irrational`).
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- Almost every real number is irrational. -/
theorem volume_compl_setOf_irrational : volume {x : ℝ | Irrational x}ᶜ = 0 := by
  rw [show {x : ℝ | Irrational x}ᶜ = range ((↑) : ℚ → ℝ) by ext x; simp [Irrational]]
  exact (countable_range _).measure_zero _

end TauCeti
