/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.Convex.NNReal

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
  refine OrdConnected.measurableSet ⟨fun y hy z hz x hx ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := NNReal.Icc_subset_segment hx
  simpa [ENNReal.smul_def] using
    (hf.convex_le c ⟨mem_univ (y : ℝ≥0∞), hy⟩ ⟨mem_univ (z : ℝ≥0∞), hz⟩ ha hb hab).2
