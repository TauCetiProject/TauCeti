/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Measurability of the inverse hyperbolic cosine

`Real.measurable_arcosh` holds on the whole real line.
-/

public section

/-- The real inverse hyperbolic cosine is Borel measurable. -/
@[fun_prop]
theorem Real.measurable_arcosh : Measurable Real.arcosh := by
  unfold Real.arcosh
  fun_prop
