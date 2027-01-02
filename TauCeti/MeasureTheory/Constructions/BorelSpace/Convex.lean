/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.Analysis.Convex.Segment.ENNReal

/-!
# Measurability of convex functions on `[0, ∞]`

A function `f : ℝ≥0∞ → ℝ≥0∞` which is convex on `[0, ∞)`, with weights in `ℝ≥0`, is Borel measurable
(`ConvexOn.measurable_ennreal`), whatever its value at `∞`. It need not be continuous: it
can jump at `0`, at `∞`, and at the endpoints of the interval of finite points where it is finite.
-/

public section

open Set
open scoped ENNReal NNReal

/-- A function on `[0, ∞]` which is convex on `[0, ∞)` is Borel measurable: its sublevel sets are
intervals, up to the point `∞`. -/
theorem ConvexOn.measurable_ennreal {f : ℝ≥0∞ → ℝ≥0∞} (hf : ConvexOn ℝ≥0 (Iio ∞) f) :
    Measurable f := by
  refine ENNReal.measurable_of_measurable_nnreal (measurable_of_Iic fun c ↦ ?_)
  refine OrdConnected.measurableSet ⟨fun y hy z hz x hx ↦ ?_⟩
  exact (hf.le_on_segment ENNReal.coe_lt_top ENNReal.coe_lt_top (ENNReal.Icc_subset_segment
    ENNReal.coe_ne_top ⟨mod_cast hx.1, mod_cast hx.2⟩)).trans (max_le hy hz)
