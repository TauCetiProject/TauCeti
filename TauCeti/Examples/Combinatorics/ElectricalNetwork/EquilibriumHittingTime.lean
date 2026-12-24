/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.EquilibriumHittingTime
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.Capacity

/-!
# Mean hitting times on a weighted triangle

The mean hitting time formula `E_{ν_{A,B}} τ_B = (∑ y, c y * P_y(τ_A < τ_B)) / cap(A, B)`
(`TauCeti.ElectricalNetwork.meanHittingTime_equilibriumMeasure`) on the triangle
`TauCeti.Examples.ElectricalNetworkCapacity.triangle` with conductances `c(0, 1) = 1`,
`c(0, 2) = 2`, `c(1, 2) = 3` and a unit loop at `2`, whose weights are `3, 4, 6`.

* From the vertex `0` the potential is `(1, 1/4, 0)` and `cap({0}, {2}) = 11/4`, so
  `E_0 τ_2 = (3 + 4 · 1/4) / (11/4) = 16/11`.
* Back from `2` the potential is `(0, 3/4, 1)` and the loop counts in the weight `6` of `2`, so
  `E_2 τ_0 = (4 · 3/4 + 6) / (11/4) = 36/11`.
* The sets `{0, 1}` and `{2}` cover the triangle and `cap({0, 1}, {2}) = 5`, so from the equilibrium
  measure on `{0, 1}` the walk hits `2` in mean time `(3 + 4) / 5 = 7/5`.
-/

public section

open MeasureTheory

namespace TauCeti.Examples.ElectricalNetworkCapacity

open TauCeti ElectricalNetwork

/-- The weights of the weighted triangle are `3, 4, 6`: the loop at `2` counts once. -/
theorem weight_triangle : triangle.weight = ![3, 4, 6] := by
  funext x
  fin_cases x <;> norm_num [weight_eq_sum, Fin.sum_univ_three, triangle_cond]

/-- The equilibrium potential `P_·(τ_0 < τ_2)` on the weighted triangle is `(1, 1/4, 0)`. -/
theorem hitBefore_triangle_zero_two : triangle.hitBefore {0} {2} = ![1, 1 / 4, 0] := by
  have h0 : triangle.hitBefore {0} {2} 0 = 1 := by simp
  have h2 : triangle.hitBefore {0} {2} 2 = 0 := by simp
  have h1 := sum_cond_mul_hitBefore_sub_eq_zero (N := triangle) (A := {0}) (B := {2}) (x := 1)
    (by simp) (by simp)
  simp only [Fin.sum_univ_three, h0, h2, triangle_cond] at h1
  funext x
  fin_cases x
  · exact h0
  · simp at h1 ⊢
    linarith
  · exact h2

/-- The equilibrium potential `P_·(τ_2 < τ_0)` on the weighted triangle is `(0, 3/4, 1)`, the
complement of `P_·(τ_0 < τ_2)`. -/
theorem hitBefore_triangle_two_zero : triangle.hitBefore {2} {0} = ![0, 3 / 4, 1] := by
  funext x
  have h := hitBefore_add_hitBefore (N := triangle) (A := {0}) (B := {2}) (by simp)
    ⟨0, by simp, preconnected_triangle x 0⟩
  rw [hitBefore_triangle_zero_two] at h
  fin_cases x
  · simp
  · simp at h ⊢
    linarith
  · simp

/-- From `0`, the walk on the weighted triangle hits `2` in mean time `16/11`. -/
theorem meanHittingTime_triangle_zero_two :
    triangle.walk.meanHittingTime (Measure.dirac 0) {2} = ENNReal.ofReal (16 / 11) := by
  have h := meanHittingTime_walk_eq_sum_hitBefore_div_capacity (N := triangle) (B := {2})
    (fun v => ⟨2, by simp, preconnected_triangle v 2⟩) (x := 0) (by simp)
  rw [capacity_triangle_zero_two, Finset.coe_singleton, hitBefore_triangle_zero_two,
    weight_triangle] at h
  rw [h]
  norm_num [Fin.sum_univ_three]

/-- From `2`, the walk on the weighted triangle hits `0` in mean time `36/11`. -/
theorem meanHittingTime_triangle_two_zero :
    triangle.walk.meanHittingTime (Measure.dirac 2) {0} = ENNReal.ofReal (36 / 11) := by
  have h := meanHittingTime_walk_eq_sum_hitBefore_div_capacity (N := triangle) (B := {0})
    (fun v => ⟨0, by simp, preconnected_triangle v 0⟩) (x := 2) (by simp)
  rw [capacity_triangle_two_zero, Finset.coe_singleton, hitBefore_triangle_two_zero,
    weight_triangle] at h
  rw [h]
  norm_num [Fin.sum_univ_three]

/-- From the equilibrium measure on `{0, 1}`, the walk on the weighted triangle hits `2` in mean
time `7/5`, the weight `7` of `{0, 1}` over the capacity `5`. -/
theorem meanHittingTime_triangle_pair :
    triangle.walk.meanHittingTime (triangle.equilibriumMeasure {0, 1} {2}) {2} =
      ENNReal.ofReal (7 / 5) := by
  have h := meanHittingTime_equilibriumMeasure_of_union_eq_univ (N := triangle)
    (A := {0, 1}) (B := {2}) (by decide) (fun v => ⟨2, by simp, preconnected_triangle v 2⟩)
    (by decide)
  rw [capacity_triangle_pair, Finset.coe_singleton, weight_triangle] at h
  rw [h]
  norm_num

end TauCeti.Examples.ElectricalNetworkCapacity
