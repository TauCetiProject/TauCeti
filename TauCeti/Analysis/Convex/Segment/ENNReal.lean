/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.ENNReal.Action

import Mathlib.Analysis.Convex.NNReal

/-!
# Segments in the extended nonnegative reals

Convexity over `ℝ≥0` in `ℝ≥0∞` is order convexity as long as the right end point is finite: every
point of `[x, y]` is then a convex combination of `x` and `y` (`ENNReal.Icc_subset_segment`). This
is the way to use a convex function on `ℝ≥0∞` on an order interval. The end point has to be finite,
since every convex combination of `x` and `∞` is `x` or `∞`.

## Provenance

`ENNReal.Icc_subset_segment` restates `ENNReal.exists_nnreal_smul_add_eq` of Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`, Apache
2.0, Copyright (c) 2025 Gaëtan Serré: file `Statlib/ForMathlib/ENNReal.lean` by Gaëtan Serré. The
proof is different.
-/

public section

open Set
open scoped ENNReal NNReal

namespace ENNReal

/-- An order interval of `ℝ≥0∞` with a finite right end point is contained in the segment between
its end points, for convex combinations with weights in `ℝ≥0`. -/
protected theorem Icc_subset_segment {x y : ℝ≥0∞} (hy : y ≠ ∞) : Icc x y ⊆ segment ℝ≥0 x y := by
  rintro z ⟨hxz, hzy⟩
  lift y to ℝ≥0 using hy
  lift z to ℝ≥0 using ne_top_of_le_ne_top coe_ne_top hzy
  lift x to ℝ≥0 using ne_top_of_le_ne_top coe_ne_top hxz
  obtain ⟨a, b, ha, hb, hab, rfl⟩ :=
    NNReal.Icc_subset_segment ⟨coe_le_coe.1 hxz, coe_le_coe.1 hzy⟩
  exact ⟨a, b, ha, hb, hab, by simp [ENNReal.smul_def]⟩

end ENNReal
