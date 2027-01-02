/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Measurability of the inverse hyperbolic cosine

`Real.arcosh` is Borel measurable on the whole line, where it is defined by the formula
`arcosh x = log (x + √(x² - 1))`. Near `0` it agrees with `Real.log`, so it is discontinuous there.

## Main results

* `Real.measurable_arcosh`: `arcosh` is measurable.
* `Measurable.arcosh`: `arcosh ∘ f` is measurable if `f` is.
-/

public section

/-- The inverse hyperbolic cosine is Borel measurable. -/
theorem Real.measurable_arcosh : Measurable Real.arcosh := by
  unfold Real.arcosh
  fun_prop

/-- The inverse hyperbolic cosine of a measurable function is measurable. -/
@[fun_prop]
protected theorem Measurable.arcosh {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable fun x ↦ Real.arcosh (f x) :=
  Real.measurable_arcosh.comp hf
