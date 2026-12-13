/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Measurability of hyperplane reflections

Reflecting a measurable vector field across the hyperplane perpendicular to a measurable normal
field is measurable, including where the normal vanishes.
-/

public section

namespace Measurable

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Reflecting a measurable vector field across the hyperplane perpendicular to another
measurable field is measurable, including where the normal vanishes. -/
@[fun_prop]
theorem reflection_orthogonal_singleton_apply {c y : X → E}
    (hc : Measurable c) (hy : Measurable y) :
    Measurable (fun x ↦ (ℝ ∙ c x)ᗮ.reflection (y x)) := by
  simp only [TauCeti.reflection_orthogonal_singleton_apply_div_norm_sq]
  fun_prop

end Measurable
