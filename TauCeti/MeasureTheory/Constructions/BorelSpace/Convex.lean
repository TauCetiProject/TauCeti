/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.Analysis.Convex.ENNReal

/-!
# Measurability of convex functions on `[0, ∞]`

A function `f : ℝ≥0∞ → ℝ≥0∞` which is convex, with weights in `ℝ≥0`, is Borel measurable
(`ConvexOn.measurable_ennreal`). It need not be continuous: it can jump at `0`, at `∞`, and at the
endpoints of the interval of finite points where it is finite.
-/

public section

open Set
open scoped ENNReal NNReal

/-- A convex function on `[0, ∞]` is Borel measurable: its sublevel sets are intervals, up to the
point `∞`. -/
theorem ConvexOn.measurable_ennreal {f : ℝ≥0∞ → ℝ≥0∞} (hf : ConvexOn ℝ≥0 univ f) :
    Measurable f := by
  refine ENNReal.measurable_of_measurable_nnreal (measurable_of_Iic fun c ↦ ?_)
  refine OrdConnected.measurableSet ⟨fun y (hy : f y ≤ c) z (hz : f z ≤ c) x hx ↦ ?_⟩
  rcases (hx.1.trans hx.2).eq_or_lt with rfl | hyz
  · rwa [le_antisymm hx.2 hx.1]
  have hyz' : (z : ℝ≥0∞) - y ≠ 0 := (tsub_pos_of_lt (ENNReal.coe_lt_coe.2 hyz)).ne'
  have hyx : (y : ℝ≥0∞) ≤ x := mod_cast hx.1
  have hxz : (x : ℝ≥0∞) ≤ z := mod_cast hx.2
  refine (ENNReal.mul_le_mul_iff_right hyz' (by simp)).1 ?_
  calc ((z : ℝ≥0∞) - y) * f x ≤ (z - x) * f y + (x - y) * f z :=
        hf.sub_mul_apply_le hyx hxz ENNReal.coe_ne_top
    _ ≤ (z - x) * c + (x - y) * c := by gcongr
    _ = (z - y) * c := by rw [← add_mul, tsub_add_tsub_cancel hxz hyx]
