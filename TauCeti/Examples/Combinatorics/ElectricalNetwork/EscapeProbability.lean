/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.EscapeProbability

/-!
# Escape probabilities on a path, a triangle and an edge with a loop

Three checks of the escape probability formula `P_a(τ_z < τ_a⁺) = 1 / (c a * R(a ↔ z))` of
`TauCeti.ElectricalNetwork.escapeProb_eq`. Each effective resistance is read off an explicit
potential that is harmonic away from the two terminals, through
`TauCeti.ElectricalNetwork.effResistance_eq_div`.

* On the unit path `0 — 1 — 2`, `c 0 = 1` and `R(0 ↔ 2) = 2`, so the walk started at `0` reaches
  `2` before it returns to `0` with probability `1/2`.
* On the unit triangle, `c 0 = 2` and `R(0 ↔ 2) = 2/3`, the value of a unit resistor in parallel
  with two in series, so the escape probability is `3/4`. A direct first-step count agrees: the
  walk steps to `2` with probability `1/2`, or to `1` and from there to `2` with probability
  `1/2 · 1/2`.
* On the unit edge `0 — 1` with a unit loop at `0`, the weight `c 0 = 2` counts the loop,
  `R(0 ↔ 1) = 1`, and the escape probability is `1/2`, the probability that the first step leaves
  `0`. Leaving the loop out of `c 0` would give the wrong value `1`.
-/

public section

namespace TauCeti.Examples.ElectricalNetworkEscapeProbability

open TauCeti ElectricalNetwork

/-! ### The unit path -/

/-- The path `0 — 1 — 2` with unit conductances. -/
noncomputable def unitPath : ElectricalNetwork (Fin 3) where
  cond i j := ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The unit path is connected. -/
theorem preconnected_unitPath : unitPath.graph.Preconnected := by
  have h01 : unitPath.graph.Adj 0 1 := unitPath.graph_adj.2 ⟨by decide, by simp [unitPath]⟩
  have h12 : unitPath.graph.Adj 1 2 := unitPath.graph_adj.2 ⟨by decide, by simp [unitPath]⟩
  have h (u : Fin 3) : unitPath.graph.Reachable u 0 := by
    fin_cases u
    · exact .refl _
    · exact h01.symm.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
  exact fun u v => (h u).trans (h v).symm

/-- Two unit resistors in series: `R(0 ↔ 2) = 2` on the unit path. -/
theorem effResistance_unitPath : unitPath.effResistance 0 2 = 2 := by
  have hW : ∀ x ∉ ({0, 2} : Set (Fin 3)), unitPath.HarmonicAt ![2, 1, 0] x := by
    intro x hx
    fin_cases x
    · simp at hx
    · norm_num [harmonicAt_def, Fin.sum_univ_three, unitPath]
    · simp at hx
  rw [unitPath.effResistance_eq_div preconnected_unitPath hW (by simp), Fin.sum_univ_three]
  norm_num [unitPath]

/-- On the unit path, the walk started at `0` reaches `2` before it returns to `0` with
probability `1/2`. -/
theorem escapeProb_unitPath : unitPath.escapeProb {0} {2} 0 = 1 / 2 := by
  rw [escapeProb_eq preconnected_unitPath (by decide), effResistance_unitPath, weight_eq_sum,
    Fin.sum_univ_three]
  norm_num [unitPath]

/-! ### The unit triangle -/

/-- The triangle on `0, 1, 2` with unit conductances. -/
noncomputable def unitTriangle : ElectricalNetwork (Fin 3) where
  cond i j := ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The unit triangle is connected. -/
theorem preconnected_unitTriangle : unitTriangle.graph.Preconnected := by
  have h (u : Fin 3) : unitTriangle.graph.Reachable u 0 := by
    fin_cases u
    · exact .refl _
    · exact (unitTriangle.graph_adj.2 ⟨by decide, by simp [unitTriangle]⟩).reachable
    · exact (unitTriangle.graph_adj.2 ⟨by decide, by simp [unitTriangle]⟩).reachable
  exact fun u v => (h u).trans (h v).symm

/-- A unit resistor in parallel with two in series: `R(0 ↔ 2) = 2/3` on the unit triangle. -/
theorem effResistance_unitTriangle : unitTriangle.effResistance 0 2 = 2 / 3 := by
  have hW : ∀ x ∉ ({0, 2} : Set (Fin 3)), unitTriangle.HarmonicAt ![1, 1 / 2, 0] x := by
    intro x hx
    fin_cases x
    · simp at hx
    · norm_num [harmonicAt_def, Fin.sum_univ_three, unitTriangle]
    · simp at hx
  rw [unitTriangle.effResistance_eq_div preconnected_unitTriangle hW (by simp),
    Fin.sum_univ_three]
  norm_num [unitTriangle]

/-- On the unit triangle, the walk started at `0` reaches `2` before it returns to `0` with
probability `3/4`. -/
theorem escapeProb_unitTriangle : unitTriangle.escapeProb {0} {2} 0 = 3 / 4 := by
  rw [escapeProb_eq preconnected_unitTriangle (by decide), effResistance_unitTriangle,
    weight_eq_sum, Fin.sum_univ_three]
  norm_num [unitTriangle]

/-! ### An edge with a loop -/

/-- The unit edge `0 — 1` with a unit loop at `0`. -/
noncomputable def loopEdge : ElectricalNetwork (Fin 2) where
  cond i j := ![![1, 1], ![1, 0]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The conductances of the unit edge with a loop. -/
theorem loopEdge_cond (i j : Fin 2) : loopEdge.cond i j = ![![1, 1], ![1, 0]] i j :=
  (rfl)

/-- The unit edge with a loop is connected. -/
theorem preconnected_loopEdge : loopEdge.graph.Preconnected := by
  have h01 : loopEdge.graph.Adj 0 1 := loopEdge.graph_adj.2 ⟨by decide, by simp [loopEdge]⟩
  have h (u : Fin 2) : loopEdge.graph.Reachable u 0 := by
    fin_cases u
    · exact .refl _
    · exact h01.symm.reachable
  exact fun u v => (h u).trans (h v).symm

/-- The loop does not change the effective resistance of the unit edge: `R(0 ↔ 1) = 1`. -/
theorem effResistance_loopEdge : loopEdge.effResistance 0 1 = 1 := by
  have hW : ∀ x ∉ ({0, 1} : Set (Fin 2)), loopEdge.HarmonicAt ![1, 0] x := by
    intro x hx
    fin_cases x <;> simp at hx
  rw [loopEdge.effResistance_eq_div preconnected_loopEdge hW (by simp), Fin.sum_univ_two]
  norm_num [loopEdge]

/-- On the unit edge with a loop at `0`, the walk started at `0` reaches `1` before it returns to
`0` with probability `1/2`: the loop counts in the weight `c 0 = 2`. -/
theorem escapeProb_loopEdge : loopEdge.escapeProb {0} {1} 0 = 1 / 2 := by
  rw [escapeProb_eq preconnected_loopEdge (by decide), effResistance_loopEdge, weight_eq_sum,
    Fin.sum_univ_two]
  norm_num [loopEdge]

end TauCeti.Examples.ElectricalNetworkEscapeProbability
