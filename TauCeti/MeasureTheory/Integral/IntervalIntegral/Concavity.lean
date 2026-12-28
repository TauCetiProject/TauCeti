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

`AntitoneOn.mul_sub_le_intervalIntegral_sub` gives a supporting line for the primitive at each
point of an interval, including jumps of the integrand. Comparing adjacent secant slopes with
the slope of this line gives `AntitoneOn.concaveOn_primitive`.
-/

public section

open Set

variable {D : Set ℝ} {f : ℝ → ℝ} {a x y : ℝ}

/-- If `f` is nonincreasing on an interval `D`, its primitive based at `a ∈ D` lies below
the line of slope `f x` through its value at `x ∈ D` throughout `D`. -/
theorem AntitoneOn.mul_sub_le_intervalIntegral_sub (hf : AntitoneOn f D) (hD : Convex ℝ D)
    (ha : a ∈ D) (hx : x ∈ D) (hy : y ∈ D) :
    f x * (x - y) ≤ (∫ t in a..x, f t) - ∫ t in a..y, f t := by
  have h : (-f x) * (y - x) ≤ ∫ t in x..y, -f t :=
    (hf.neg.mono (hD.ordConnected.uIcc_subset hx hy)).mul_sub_le_intervalIntegral
  rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_symm] at h
  rw [intervalIntegral.integral_interval_sub_left
    (hf.mono (hD.ordConnected.uIcc_subset ha hx)).intervalIntegrable
    (hf.mono (hD.ordConnected.uIcc_subset ha hy)).intervalIntegrable]
  linarith only [h]

/-- If `f` is nonincreasing on an interval `D`, its primitive based at `a ∈ D` is concave
on `D`, without any continuity assumption on the integrand. -/
theorem AntitoneOn.concaveOn_primitive (hf : AntitoneOn f D) (hD : Convex ℝ D) (ha : a ∈ D) :
    ConcaveOn ℝ D (fun x ↦ ∫ t in a..x, f t) := by
  refine concaveOn_of_slope_anti_adjacent hD fun {x y z} hx hz hxy hyz ↦ ?_
  have hy : y ∈ D := hD.ordConnected.out hx hz ⟨hxy.le, hyz.le⟩
  refine le_trans (b := f y) ((div_le_iff₀ (sub_pos.mpr hyz)).mpr ?_)
    ((le_div_iff₀ (sub_pos.mpr hxy)).mpr (hf.mul_sub_le_intervalIntegral_sub hD ha hy hx))
  linarith only [hf.mul_sub_le_intervalIntegral_sub hD ha hy hz]
