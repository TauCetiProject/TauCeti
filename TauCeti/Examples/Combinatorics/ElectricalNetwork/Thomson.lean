/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.Thomson
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.Capacity
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.Flow

/-!
# Thomson's principle on the weighted triangle

On the triangle of conductances `1, 2, 3` with a loop of weight one at vertex `2`, the optimal
flow from `0` to `2` sends `8/11` directly and `3/11` via `1`. Its energy is `4/11`, whereas
sending the entire unit directly costs `1/2`.

Allowing current to leave either `0` or `1` lowers the least energy to `1/5`. The optimal
flow then sends `2/5` from `0` and `3/5` from `1`, with no current between the two sources.
-/

public section

namespace TauCeti.Examples.ElectricalNetworkThomson

open TauCeti.ElectricalNetwork ElectricalNetworkCapacity ElectricalNetworkFlow

/-- With vertex `0` at potential one and `2` grounded, the potential at `1` is `1/4`. -/
theorem hitBefore_triangle_zero_two :
    triangle.hitBefore {0} {2} 1 = 1 / 4 := by
  have h := sum_cond_mul_hitBefore_sub_eq_zero (N := triangle) (A := {0}) (B := {2})
    (x := 1) (by simp) (by simp)
  norm_num [Fin.sum_univ_three, triangle_cond] at h
  linarith

/-- The minimizing unit flow sends `8/11` along the edge `02` and `3/11` along `01` and `12`. -/
theorem currentBetween_triangle_zero_two :
    triangle.currentBetween {0} {2} =
      ![![0, 3 / 11, 8 / 11], ![-3 / 11, 0, 3 / 11], ![-8 / 11, -3 / 11, 0]] := by
  funext i j
  rw [currentBetween_apply, capacity_triangle_zero_two, triangle_cond]
  fin_cases i <;> fin_cases j <;> norm_num [hitBefore_triangle_zero_two]

/-- The least energy from `0` to `2` is `4/11`. -/
theorem isLeast_flowEnergy_triangle_zero_two :
    IsLeast (triangle.flowEnergy '' {θ | triangle.IsUnitFlowBetween {0} {2} θ}) (4 / 11) := by
  have hc : 0 < triangle.capacity {0} {2} := by norm_num [capacity_triangle_zero_two]
  have h := isLeast_flowEnergy_capacity (by decide) hc
  norm_num only [capacity_triangle_zero_two] at h
  exact h

/-- Sending a unit along `02` alone is admissible on the weighted triangle. -/
theorem isUnitFlowBetween_directFlow_triangle :
    triangle.IsUnitFlowBetween {0} {2} directFlow := by
  rw [isUnitFlowBetween_singleton]
  refine ⟨directFlow_antisymm, ?_, sum_directFlow_eq_zero, sum_directFlow_eq_one⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [triangle_cond, directFlow_apply]

/-- The direct flow costs `1/2`, strictly more than the minimum `4/11`. -/
theorem flowEnergy_directFlow_triangle : triangle.flowEnergy directFlow = 1 / 2 := by
  norm_num [flowEnergy_def, Fin.sum_univ_three, triangle_cond, directFlow_apply]

/-- With two sources the minimizing current splits in proportion to their conductances to
the sink, and vanishes between the sources. -/
theorem currentBetween_triangle_pair :
    triangle.currentBetween {0, 1} {2} =
      ![![0, 0, 2 / 5], ![0, 0, 3 / 5], ![-2 / 5, -3 / 5, 0]] := by
  funext i j
  rw [currentBetween_apply, capacity_triangle_pair, hitBefore_triangle, triangle_cond]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The least energy of a unit flow from the pair `{0, 1}` to `{2}` is `1/5`. -/
theorem isLeast_flowEnergy_triangle_pair :
    IsLeast (triangle.flowEnergy '' {θ | triangle.IsUnitFlowBetween {0, 1} {2} θ}) (1 / 5) := by
  have hc : 0 < triangle.capacity {0, 1} {2} := by norm_num [capacity_triangle_pair]
  simpa only [capacity_triangle_pair] using isLeast_flowEnergy_capacity (by decide) hc

end TauCeti.Examples.ElectricalNetworkThomson
