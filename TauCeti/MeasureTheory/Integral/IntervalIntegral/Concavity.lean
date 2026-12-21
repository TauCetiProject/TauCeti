/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Slope
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Concavity of primitives of antitone functions

`Antitone.mul_sub_le_intervalIntegral_sub` gives a supporting line for the primitive at each
point, including jumps of the integrand. Comparing adjacent secant slopes with the slope of
this line gives `Antitone.concaveOn_primitive`.
-/

public section

open Set

/-- The primitive of a nonincreasing function `f` lies below the line of slope `f x`
through its value at `x`, for any base point `a`. -/
theorem Antitone.mul_sub_le_intervalIntegral_sub {f : ℝ → ℝ} (hf : Antitone f) (a x y : ℝ) :
    f x * (x - y) ≤ (∫ t in a..x, f t) - ∫ t in a..y, f t := by
  have h : (-f x) * (y - x) ≤ ∫ t in x..y, -f t :=
    (hf.neg.monotoneOn (uIcc x y)).mul_sub_le_intervalIntegral
  rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_symm] at h
  rw [intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable]
  linarith only [h]

/-- The primitive of a nonincreasing real function is concave, without any continuity
assumption on the integrand. -/
theorem Antitone.concaveOn_primitive {f : ℝ → ℝ} (hf : Antitone f) (a : ℝ) :
    ConcaveOn ℝ univ (fun x ↦ ∫ t in a..x, f t) := by
  refine concaveOn_of_slope_anti_adjacent convex_univ fun {x y z} _ _ hxy hyz ↦ ?_
  refine le_trans (b := f y) ((div_le_iff₀ (sub_pos.mpr hyz)).mpr ?_)
    ((le_div_iff₀ (sub_pos.mpr hxy)).mpr (hf.mul_sub_le_intervalIntegral_sub a y x))
  linarith only [hf.mul_sub_le_intervalIntegral_sub a y z]
