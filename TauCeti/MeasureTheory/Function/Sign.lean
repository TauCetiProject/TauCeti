/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Basic.Real.Sign

/-!
# Measurability and essential boundedness of the real sign function

The real sign function is measurable, so it can be composed with measurable real-valued
parameters even at their zeros. With complex values it is essentially bounded.
-/

public section

namespace TauCeti

/-- The real sign function is measurable. -/
@[fun_prop]
theorem measurable_real_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite (by measurability) measurable_const
    (Measurable.ite (by measurability) measurable_const measurable_const)

open Complex MeasureTheory
open scoped ENNReal

/-- The sign function, with complex values, is essentially bounded for every measure on `ℝ`. -/
theorem memLp_top_ofReal_sign (μ : Measure ℝ) :
    MemLp (fun x : ℝ ↦ (Real.sign x : ℂ)) ∞ μ :=
  memLp_top_of_bound (measurable_ofReal.comp measurable_real_sign).aestronglyMeasurable 1
    (.of_forall fun x ↦ by simpa using Real.abs_sign_le_one x)

end TauCeti
