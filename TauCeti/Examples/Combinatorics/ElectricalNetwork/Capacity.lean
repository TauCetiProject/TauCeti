/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.Capacity

/-!
# Capacities on a weighted triangle

Checks of the capacity between sets on the triangle with conductances `c(0, 1) = 1`,
`c(0, 2) = 2`, `c(1, 2) = 3` and a unit loop at `2`, whose weights are `3, 4, 6`.

* Between the vertices `0` and `2` the capacity is the effective conductance:
  `cap({0}, {2}) = 11/4`, read off the potential `(1, 1/4, 0)` harmonic at `1`, and by symmetry
  `cap({2}, {0}) = 11/4` as well.
* Between `A = {0, 1}` and `B = {2}` every vertex lies in `A ∪ B`, so the equilibrium potential is
  `(1, 1, 0)` and the capacity is its energy `2 + 3 = 5`, the total conductance from `A` to `B`.
  The current leaving `0` is `2`, so the equilibrium measure gives `0` the mass `2/5`.
-/

public section

namespace TauCeti.Examples.ElectricalNetworkCapacity

open TauCeti ElectricalNetwork

/-- The triangle with `c(0, 1) = 1`, `c(0, 2) = 2`, `c(1, 2) = 3` and a unit loop at `2`. -/
noncomputable def triangle : ElectricalNetwork (Fin 3) where
  cond i j := ![![0, 1, 2], ![1, 0, 3], ![2, 3, 1]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The conductances of the weighted triangle. -/
theorem triangle_cond (i j : Fin 3) :
    triangle.cond i j = ![![0, 1, 2], ![1, 0, 3], ![2, 3, 1]] i j := (rfl)

/-- The weights of the weighted triangle are `3, 4, 6`: the loop at `2` counts once. -/
theorem weight_triangle : triangle.weight = ![3, 4, 6] := by
  funext x
  fin_cases x <;> norm_num [weight_eq_sum, Fin.sum_univ_three, triangle_cond]

/-- The weighted triangle is connected. -/
theorem preconnected_triangle : triangle.graph.Preconnected := by
  have h (u : Fin 3) : triangle.graph.Reachable u 0 := by
    fin_cases u
    · exact .refl _
    · exact (triangle.graph_adj.2 ⟨by decide, by simp [triangle]⟩).reachable
    · exact (triangle.graph_adj.2 ⟨by decide, by simp [triangle]⟩).reachable
  exact fun u v => (h u).trans (h v).symm

/-- The effective resistance between `0` and `2` is `R(0 ↔ 2) = 4/11`. -/
theorem effResistance_triangle : triangle.effResistance 0 2 = 4 / 11 := by
  have hW : ∀ x ∉ ({0, 2} : Set (Fin 3)), triangle.HarmonicAt ![1, 1 / 4, 0] x := by
    intro x hx
    fin_cases x
    · simp at hx
    · norm_num [harmonicAt_def, Fin.sum_univ_three, triangle]
    · simp at hx
  rw [triangle.effResistance_eq_div preconnected_triangle hW (by simp), Fin.sum_univ_three]
  norm_num [triangle]

/-- The capacity between the vertices `0` and `2` is `cap({0}, {2}) = 11/4`. -/
theorem capacity_triangle_zero_two : triangle.capacity {0} {2} = 11 / 4 := by
  rw [capacity_singleton preconnected_triangle (by decide), effResistance_triangle]
  norm_num

/-- The capacity is symmetric: `cap({2}, {0}) = 11/4`. -/
theorem capacity_triangle_two_zero : triangle.capacity {2} {0} = 11 / 4 := by
  rw [← capacity_comm (by decide), capacity_triangle_zero_two]

/-- Every vertex lies in `{0, 1} ∪ {2}`, so the equilibrium potential of `({0, 1}, {2})` is
`(1, 1, 0)`. -/
theorem hitBefore_triangle :
    triangle.hitBefore ({0, 1} : Finset (Fin 3)) ({2} : Finset (Fin 3)) = ![1, 1, 0] := by
  funext x
  fin_cases x <;> simp

/-- The capacity between `{0, 1}` and `{2}` is the total conductance `5` of the edges between
them. -/
theorem capacity_triangle_pair : triangle.capacity {0, 1} {2} = 5 := by
  rw [capacity_eq_dirichletEnergy (by decide), hitBefore_triangle, dirichletEnergy_def]
  norm_num [Fin.sum_univ_three, triangle]

/-- The equilibrium measure of `({0, 1}, {2})` gives the vertex `0` the mass `2/5`: the current
leaving `0` under the equilibrium potential is `c(0, 2) = 2`. -/
theorem equilibriumMeasure_triangle_zero :
    triangle.equilibriumMeasure {0, 1} {2} {0} = ENNReal.ofReal (2 / 5) := by
  rw [equilibriumMeasure_singleton_of_mem (by decide), capacity_triangle_pair,
    ← sum_cond_mul_sub_hitBefore (by simp) (by simp), hitBefore_triangle]
  norm_num [Fin.sum_univ_three, triangle]

end TauCeti.Examples.ElectricalNetworkCapacity
