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
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Basic.Real.Sign

/-!
# Measurability and essential boundedness of the real sign function

The real sign function is measurable, so it can be composed with measurable real-valued
parameters even at their zeros. With complex values it is essentially bounded, and for a measure
for which singletons are null the indicator functions of `[0, ∞)` and `(-∞, 0]` are almost
everywhere `(1 + sign x) / 2` and `(1 - sign x) / 2`.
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

/-- For a measure on `ℝ` for which singletons are null, the indicator function of `[0, ∞)` is
almost everywhere `(1 + sign x) / 2`; the two differ only at `0`. -/
theorem indicator_Ici_ae_eq_one_add_sign_div_two (μ : Measure ℝ) [NullSingletonClass μ] :
    (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℂ) =ᵐ[μ] fun x ↦ (1 + (Real.sign x : ℂ)) / 2 := by
  filter_upwards [μ.ae_ne 0] with x hx
  rcases hx.lt_or_gt with h | h
  · simp [h, Real.sign_of_neg h]
  · simp [h.le, Real.sign_of_pos h]

/-- For a measure on `ℝ` for which singletons are null, the indicator function of `(-∞, 0]` is
almost everywhere `(1 - sign x) / 2`; the two differ only at `0`. -/
theorem indicator_Iic_ae_eq_one_sub_sign_div_two (μ : Measure ℝ) [NullSingletonClass μ] :
    (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℂ) =ᵐ[μ] fun x ↦ (1 - (Real.sign x : ℂ)) / 2 := by
  filter_upwards [μ.ae_ne 0] with x hx
  rcases hx.lt_or_gt with h | h
  · simp [h.le, Real.sign_of_neg h, one_add_one_eq_two]
  · simp [h, Real.sign_of_pos h]

end TauCeti
