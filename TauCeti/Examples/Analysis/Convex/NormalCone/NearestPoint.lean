/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.NormalCone

/-!
# Checks: nearest points of an interval and its normal cones

For the interval `C = [0, 1]` in `ℝ`, the vector `3` is normal to `C` at `1`, and `1` is the
nearest point of `C` to `4 = 1 + 1 • 3`. At the interior point `1 / 2` it is not normal, since the
nearest point of `C` to `1 / 2 + 1 • 3` is not `1 / 2`.
-/

public section

open Set

namespace TauCeti.Examples.NormalConeNearestPoint

/-- `3` is normal to `[0, 1]` at `1`. -/
theorem innerSL_three_mem_normalCone : innerSL ℝ (3 : ℝ) ∈ normalCone (Icc (0 : ℝ) 1) 1 := by
  rw [mem_normalCone_iff]
  rintro v ⟨-, hv⟩
  simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
  linarith

/-- So `1` is the metric projection of `4` onto `[0, 1]`. -/
example : metricProj (Icc (0 : ℝ) 1) 4 = 1 := by
  have h := (isClosed_Icc.isComplete.innerSL_mem_normalCone_iff_metricProj_eq (convex_Icc 0 1)
    (by simp) one_pos).1 innerSL_three_mem_normalCone
  norm_num at h
  exact h

/-- `3` is not normal to `[0, 1]` at `1 / 2`, because `1` is nearer to `1 / 2 + 3`. -/
example : innerSL ℝ (3 : ℝ) ∉ normalCone (Icc (0 : ℝ) 1) (1 / 2) := by
  rw [(convex_Icc (0 : ℝ) 1).innerSL_mem_normalCone_iff_isMinOn (by norm_num) one_pos,
    isMinOn_iff]
  intro h
  have := h 1 (by simp)
  norm_num [Real.norm_eq_abs, abs_of_pos] at this

end TauCeti.Examples.NormalConeNearestPoint
