/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalAverage

/-! # The midpoint lower bound for the integral of a convex function -/

public section

open MeasureTheory Set intervalIntegral
open scoped Interval

/-- The integral of a continuous convex function is at least the interval length times its
value at the midpoint. -/
theorem ConvexOn.sub_mul_le_intervalIntegral_midpoint {f : ℝ → ℝ} {a b : ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (hc : ContinuousOn f (Icc a b)) (hab : a ≤ b) :
    (b - a) * f ((a + b) / 2) ≤ ∫ x in a..b, f x := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hmem : ∀ᵐ x ∂volume.restrict (Ioc a b), x ∈ Icc a b :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ Ioc_subset_Icc_self hx
  have hint : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h := hf.map_set_average_le (f := fun x : ℝ ↦ x) hc isClosed_Icc
    (by simp [hab.not_ge]) (by simp) hmem ((continuous_id.intervalIntegrable _ _).1) hint.1
  have havg : (⨍ x : ℝ in a..b, x) = (a + b) / 2 := by
    rw [interval_average_eq_div, integral_id]
    field_simp
    ring
  have h' : f (⨍ x : ℝ in a..b, x) ≤ ⨍ x in a..b, f x := by
    simpa only [uIoc_of_le hab.le, Function.comp_apply] using h
  rw [havg, interval_average_eq_div] at h'
  simpa only [mul_comm (b - a)] using (le_div_iff₀ (sub_pos.mpr hab)).mp h'
