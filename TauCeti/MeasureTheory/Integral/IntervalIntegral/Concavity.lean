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
# Convexity and concavity of primitives of monotone functions

`AntitoneOn.mul_sub_le_intervalIntegral_sub` gives a supporting line for the primitive at each
point of an interval, including jumps of the integrand.

`MonotoneOn.convexOn_primitive` proves convexity by comparing adjacent secant slopes. It requires
monotonicity only in the interior, allowing integrable singularities at the endpoints.
`AntitoneOn.concaveOn_primitive` follows by negation.
-/

public section

open MeasureTheory Set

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

/-- If `f` is nondecreasing in the interior of an interval `D` and integrable between any two
points of `D`, its primitive based at any `a ∈ D` is convex on `D`. -/
theorem MonotoneOn.convexOn_primitive (hf : MonotoneOn f (interior D)) (hD : Convex ℝ D)
    (ha : a ∈ D) (hint : ∀ x ∈ D, ∀ y ∈ D, IntervalIntegrable f volume x y) :
    ConvexOn ℝ D (fun u ↦ ∫ t in a..u, f t) := by
  refine convexOn_of_slope_mono_adjacent hD fun {x y z} hx hz hxy hyz ↦ ?_
  have hsub : Ioo x z ⊆ interior D :=
    interior_maximal (Ioo_subset_Icc_self.trans (hD.ordConnected.out hx hz)) isOpen_Ioo
  have hy := hsub (show y ∈ Ioo x z from ⟨hxy, hyz⟩)
  have hy' := interior_subset hy
  rw [intervalIntegral.integral_interval_sub_left (hint a ha y hy') (hint a ha x hx),
    intervalIntegral.integral_interval_sub_left (hint a ha z hz) (hint a ha y hy')]
  -- The value `f y` separates the two slopes.
  calc (∫ t in x..y, f t) / (y - x) ≤ f y := by
        rw [div_le_iff₀ (sub_pos.2 hxy)]
        have h := intervalIntegral.integral_mono_on_of_le_Ioo hxy.le (hint x hx y hy')
          intervalIntegrable_const
          fun t ht ↦ hf (hsub ⟨ht.1, ht.2.trans hyz⟩) hy ht.2.le
        rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
    _ ≤ (∫ t in y..z, f t) / (z - y) := by
        rw [le_div_iff₀ (sub_pos.2 hyz)]
        have h := intervalIntegral.integral_mono_on_of_le_Ioo hyz.le intervalIntegrable_const
          (hint y hy' z hz) fun t ht ↦ hf hy (hsub ⟨hxy.trans ht.1, ht.2⟩) ht.1.le
        rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h

/-- If `f` is nonincreasing on an interval `D`, its primitive based at `a ∈ D` is concave
on `D`, without any continuity assumption on the integrand. -/
theorem AntitoneOn.concaveOn_primitive (hf : AntitoneOn f D) (hD : Convex ℝ D) (ha : a ∈ D) :
    ConcaveOn ℝ D (fun x ↦ ∫ t in a..x, f t) := by
  apply neg_convexOn_iff.mp
  simpa only [intervalIntegral.integral_neg, Pi.neg_def] using
    (hf.neg.mono interior_subset).convexOn_primitive hD ha fun x hx y hy ↦
      (hf.neg.mono (hD.ordConnected.uIcc_subset hx hy)).intervalIntegrable
