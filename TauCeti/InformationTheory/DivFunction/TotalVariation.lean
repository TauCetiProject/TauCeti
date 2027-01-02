/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DivFunction.OfReal
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The divergence function of total variation

The total variation distance of two finite measures is their `f`-divergence for the function
`x ↦ |1 - x|`. This file defines that divergence function, `TauCeti.tvDivFun`, and computes its
values, its real function and its right derivative. The right derivative jumps from `-1` to `1` at
the point `1`, which is the only zero of the function.

## Main definitions

* `TauCeti.tvDivFun`: the divergence function `x ↦ |1 - x|`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne:
file `Statlib/Divergence/TotalVariation.lean` by Rémy Degenne, declarations `tvDivFun`,
`tvDivFun_apply`, `tvDivFun_zero` and `tvDivFun_apply_top`.
That file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds).
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace TauCeti

/-- The divergence function of total variation, `x ↦ |1 - x|`, with the value `∞` at `∞`. -/
noncomputable def tvDivFun : DivFunction :=
  DivFunction.ofReal (fun x ↦ dist x 1) (convexOn_dist 1 (convex_Ioi 0)) (dist_self 1)

/-- `tvDivFun` is the divergence function of the distance to `1`. -/
theorem tvDivFun_def :
    tvDivFun =
      DivFunction.ofReal (fun x ↦ dist x 1) (convexOn_dist 1 (convex_Ioi 0)) (dist_self 1) :=
  (rfl)

/-- At a finite point, `tvDivFun x` is `|1 - x|`. -/
theorem tvDivFun_apply {x : ℝ≥0∞} (hx : x ≠ ∞) : tvDivFun x = ENNReal.ofReal |1 - x.toReal| := by
  have hc : ContinuousWithinAt (fun y : ℝ ↦ dist y 1) (Ioi 0) 0 := by fun_prop
  rw [tvDivFun_def, DivFunction.ofReal_apply_of_continuousWithinAt hc hx, Real.dist_eq,
    abs_sub_comm]

@[simp]
theorem tvDivFun_apply_zero : tvDivFun 0 = 1 := by simp [tvDivFun_apply]

@[simp]
theorem tvDivFun_apply_top : tvDivFun ∞ = ∞ := by
  refine DivFunction.ofReal_apply_top_of_tendsto_atTop ?_
  simpa only [Real.dist_eq, sub_eq_add_neg, Function.comp_def, id] using
    tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)

/-- The only zero of `tvDivFun` is `1`. -/
@[simp]
theorem tvDivFun_eq_zero_iff {x : ℝ≥0∞} : tvDivFun x = 0 ↔ x = 1 := by
  rcases eq_or_ne x ∞ with rfl | hx
  · simp
  rw [tvDivFun_apply hx, ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero, eq_comm,
    ENNReal.toReal_eq_one_iff]

/-- The real function of `tvDivFun` is `x ↦ |1 - x|` on `[0, ∞)`. -/
@[simp]
theorem realFun_tvDivFun {x : ℝ} (hx : 0 ≤ x) : tvDivFun.realFun x = |1 - x| := by
  have hc : ContinuousWithinAt (fun y : ℝ ↦ dist y 1) (Ioi 0) 0 := by fun_prop
  rw [tvDivFun_def, DivFunction.realFun_ofReal_of_continuousWithinAt hc hx dist_nonneg,
    Real.dist_eq, abs_sub_comm]

/-- The right derivative of `tvDivFun` is `-1` on `[0, 1)`. -/
@[simp]
theorem rightDeriv_tvDivFun_of_lt_one {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    tvDivFun.rightDeriv x = -1 := by
  have h : tvDivFun.realFun =ᶠ[𝓝[≥] x] fun y ↦ 1 - y := by
    filter_upwards [Ico_mem_nhdsGE hx1] with y hy
    rw [realFun_tvDivFun (hx.trans hy.1), abs_of_pos (sub_pos.2 hy.2)]
  rw [DivFunction.rightDeriv_def,
    (h.filter_mono (nhdsWithin_mono x Ioi_subset_Ici_self)).derivWithin_eq
      (h.self_of_nhdsWithin self_mem_Ici)]
  exact ((hasDerivAt_id' x).const_sub 1).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)

/-- The right derivative of `tvDivFun` is `1` on `[1, ∞)`. -/
@[simp]
theorem rightDeriv_tvDivFun_of_one_le {x : ℝ} (hx : 1 ≤ x) : tvDivFun.rightDeriv x = 1 := by
  have h : EqOn tvDivFun.realFun (fun y ↦ y - 1) (Ici x) := fun y hy ↦ by
    have hy1 : 1 ≤ y := hx.trans hy
    rw [realFun_tvDivFun (zero_le_one.trans hy1), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hy1)]
  rw [DivFunction.rightDeriv_def,
    derivWithin_congr (h.mono Ioi_subset_Ici_self) (h self_mem_Ici)]
  exact ((hasDerivAt_id' x).sub_const 1).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)

@[simp]
theorem xmin_tvDivFun : tvDivFun.xmin = 0 := by rw [tvDivFun_def, DivFunction.xmin_ofReal]

@[simp]
theorem xmax_tvDivFun : tvDivFun.xmax = ∞ := by rw [tvDivFun_def, DivFunction.xmax_ofReal]

end TauCeti
