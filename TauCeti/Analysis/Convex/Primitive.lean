/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Slope

/-!
# Convexity of the primitive of a monotone function

The primitive `u ↦ ∫ x in a..u, f x` of a function `f` that is nondecreasing on `(a, b)` and
integrable on `[a, b]` is convex on `[a, b]`. No continuity of `f` is needed, and `f` may be
unbounded near the endpoints.

## Main results

* `MonotoneOn.convexOn_intervalIntegral`: the convexity of the primitive.
-/

public section

open MeasureTheory Set

/-- If `f` is nondecreasing on the open interval `(a, b)` and integrable on `[a, b]`, then its
primitive `u ↦ ∫ x in a..u, f x` is convex on `[a, b]`. The values of `f` at `a` and `b` do not
matter. -/
theorem MonotoneOn.convexOn_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hf : MonotoneOn f (Ioo a b))
    (hint : IntervalIntegrable f volume a b) :
    ConvexOn ℝ (Icc a b) (fun u ↦ ∫ x in a..u, f x) := by
  have hsub {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) : IntervalIntegrable f volume u v :=
    hint.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hu) (Icc_subset_uIcc hv))
  refine convexOn_of_slope_mono_adjacent (convex_Icc a b) fun {x y z} hx hz hxy hyz ↦ ?_
  have hy : y ∈ Ioo a b := ⟨hx.1.trans_lt hxy, hyz.trans_le hz.2⟩
  have hy' : y ∈ Icc a b := Ioo_subset_Icc_self hy
  have ha : a ∈ Icc a b := left_mem_Icc.2 (hy.1.trans hy.2).le
  rw [intervalIntegral.integral_interval_sub_left (hsub ha hy') (hsub ha hx),
    intervalIntegral.integral_interval_sub_left (hsub ha hz) (hsub ha hy')]
  -- The value `f y` separates the two slopes.
  calc (∫ t in x..y, f t) / (y - x) ≤ f y := by
        rw [div_le_iff₀ (sub_pos.2 hxy)]
        have h := intervalIntegral.integral_mono_on_of_le_Ioo hxy.le (hsub hx hy')
          intervalIntegrable_const
          fun t ht ↦ hf ⟨hx.1.trans_lt ht.1, ht.2.trans hy.2⟩ hy ht.2.le
        rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
    _ ≤ (∫ t in y..z, f t) / (z - y) := by
        rw [le_div_iff₀ (sub_pos.2 hyz)]
        have h := intervalIntegral.integral_mono_on_of_le_Ioo hyz.le intervalIntegrable_const
          (hsub hy' hz) fun t ht ↦ hf hy ⟨hy.1.trans ht.1, ht.2.trans_le hz.2⟩ ht.1.le
        rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
