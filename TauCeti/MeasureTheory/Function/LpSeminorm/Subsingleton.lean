/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The `Lᵖ` seminorm with values in a subsingleton

A function with values in a type with at most one element is the zero function, so its `Lᵖ`
seminorm vanishes (`MeasureTheory.eLpNorm_of_subsingleton_codomain`). This is the codomain
counterpart of Mathlib's `MeasureTheory.eLpNorm_of_isEmpty`. It applies for instance to vector
fields on `EuclideanSpace ℝ ι` with `ι` empty, which makes estimates in dimension zero trivial.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α ε : Type*} {mα : MeasurableSpace α} {μ : Measure α} [TopologicalSpace ε]
  [ESeminormedAddMonoid ε] [Subsingleton ε]

/-- A function with values in a subsingleton has `Lᵖ` seminorm `0`. -/
@[simp]
theorem eLpNorm_of_subsingleton_codomain (f : α → ε) (p : ℝ≥0∞) : eLpNorm f p μ = 0 := by
  simp [Subsingleton.elim f 0]

end MeasureTheory
