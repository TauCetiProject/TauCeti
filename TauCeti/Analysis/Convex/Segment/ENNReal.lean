/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Action
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.NNReal

/-!
# Segments in `ℝ≥0∞`

For weights in `ℝ≥0`, the segment between two finite points of `ℝ≥0∞` is an interval. This is false
if the upper end is infinite: the segment from `0` to `∞` is `{0, ∞}`. So a function on `ℝ≥0∞` which
is convex over `ℝ≥0` satisfies the usual inequalities between finite points, and its behaviour at
`∞` has to be deduced from continuity.

## Main results

* `ENNReal.segment_eq_Icc`: `segment ℝ≥0 x y = Icc x y` for `x ≤ y` and `y ≠ ∞`.
-/

public section

open Set
open scoped ENNReal NNReal

namespace ENNReal

/-- In `ℝ≥0∞`, the segment between two finite points, for weights in `ℝ≥0`, is an interval. -/
theorem segment_eq_Icc {x y : ℝ≥0∞} (hxy : x ≤ y) (hy : y ≠ ∞) : segment ℝ≥0 x y = Icc x y := by
  lift y to ℝ≥0 using hy
  lift x to ℝ≥0 using ne_top_of_le_ne_top coe_ne_top hxy
  rw [← image_coe_Icc, ← NNReal.segment_eq_Icc (mod_cast hxy)]
  ext z
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, by simp [smul_def]⟩
  · rintro ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    exact ⟨a, b, ha, hb, hab, by simp [smul_def]⟩

end ENNReal
