/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UnitInterval

/-!
# The interval as a one-cell

`TauCeti.intervalCellMap` is the affine parametrization of the unit interval on the closed
real unit ball, extended by projection to the interval. Its partial equivalence identifies
the open ball with the open interval. The equations `TauCeti.intervalCellMap_source` and
`TauCeti.intervalCellMap_target` identify these sets, and `TauCeti.intervalCellMap_apply` and
`TauCeti.intervalCellMap_symm_apply` give the two coordinate formulas.
-/

public section

noncomputable section

open Metric Set unitInterval

namespace TauCeti

/-- The characteristic map of the open interval `(0, 1)` as a `1`-cell on `ℝ` is
`t ↦ projIcc 0 1 _ ((t + 1) / 2)`, which is `(t + 1) / 2` on `[-1, 1]`, carrying `[-1, 1]` onto
`I`, `(-1, 1)` onto `(0, 1)` and `{-1, 1}` onto `{0, 1}`. -/
def intervalCellMap : PartialEquiv ℝ I where
  toFun t := projIcc 0 1 zero_le_one ((t + 1) / 2)
  invFun s := 2 * s - 1
  source := ball 0 1
  target := Ioo 0 1
  map_source' t ht := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add, mem_Ioo] at ht
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩, mem_Ioo, ← coe_pos, ← coe_lt_one]
    constructor <;> dsimp only <;> linarith
  map_target' s hs := by
    rw [mem_Ioo, ← coe_pos, ← coe_lt_one] at hs
    rw [Real.ball_eq_Ioo, mem_Ioo]
    constructor <;> linarith
  left_inv' t ht := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add, mem_Ioo] at ht
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
    dsimp only
    ring
  right_inv' s _ := by
    rw [sub_add_cancel, mul_div_cancel_left₀ _ two_ne_zero, projIcc_val]

@[simp]
theorem intervalCellMap_source : intervalCellMap.source = ball 0 1 :=
  (rfl)

@[simp]
theorem intervalCellMap_target : intervalCellMap.target = Ioo 0 1 :=
  (rfl)

theorem intervalCellMap_apply (t : ℝ) :
    intervalCellMap t = projIcc 0 1 zero_le_one ((t + 1) / 2) :=
  (rfl)

/-- The affine inverse coordinate of the interval cell map. -/
theorem intervalCellMap_symm_apply (s : I) : intervalCellMap.symm s = 2 * (s : ℝ) - 1 :=
  (rfl)

theorem coe_intervalCellMap_apply_of_mem_closedBall {t : ℝ} (ht : t ∈ closedBall 0 1) :
    (intervalCellMap t : ℝ) = (t + 1) / 2 := by
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at ht
  have h : (t + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  rw [intervalCellMap_apply, projIcc_of_mem _ h]

theorem continuous_intervalCellMap : Continuous intervalCellMap :=
  (continuous_projIcc (h := zero_le_one)).comp ((continuous_id.add continuous_const).div_const _)

theorem continuous_intervalCellMap_symm : Continuous intervalCellMap.symm :=
  (continuous_const.mul continuous_subtypeVal).sub continuous_const

theorem image_ball_intervalCellMap : intervalCellMap '' ball 0 1 = Ioo 0 1 := by
  simpa only [intervalCellMap_source, intervalCellMap_target] using
    intervalCellMap.image_source_eq_target

theorem image_sphere_intervalCellMap : intervalCellMap '' sphere 0 1 = {0, 1} := by
  rw [Real.sphere_eq_pair 0 zero_le_one, image_pair, intervalCellMap_apply, intervalCellMap_apply]
  norm_num [projIcc_left, projIcc_right]

theorem image_closedBall_intervalCellMap : intervalCellMap '' closedBall 0 1 = univ := by
  rw [← ball_union_sphere, image_union, image_ball_intervalCellMap, image_sphere_intervalCellMap,
    Ioo_union_both zero_le_one, unitInterval.univ_eq_Icc]

end TauCeti
