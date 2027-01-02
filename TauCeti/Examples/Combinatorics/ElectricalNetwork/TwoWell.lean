/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Combinatorics.ElectricalNetwork.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# The two-well network

The path `0, 1, 2, 3, 4` with conductances `c(0, 1) = c(3, 4) = 1` and `c(1, 2) = c(2, 3) = e`, and
with loops `c(0, 0) = 10` and `c(4, 4) = 20`, is the network `saddle e`. For small `e > 0` the
random walk on it stays for a long time near one of the wells `0` and `4`, which the small
conductances at the saddle `2` separate. The network `twoWell` is the member `e = 1/20` of this
family.
-/

public section

open scoped NNReal

namespace TauCeti.Examples.ElectricalNetworkTwoWell

open TauCeti ElectricalNetwork SimpleGraph

/-- The network with the wells `0` and `4` and with conductance `e` on both edges at the saddle
`2`. -/
noncomputable def saddle (e : ℝ≥0) : ElectricalNetwork (Fin 5) where
  cond i j := ![![10, 1, 0, 0, 0], ![1, 0, (e : ℝ), 0, 0], ![0, (e : ℝ), 0, (e : ℝ), 0],
    ![0, 0, (e : ℝ), 0, 1], ![0, 0, 0, 1, 20]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> simp

/-- The conductances of `saddle e`. -/
theorem saddle_cond (e : ℝ≥0) (i j : Fin 5) :
    (saddle e).cond i j = ![![10, 1, 0, 0, 0], ![1, 0, (e : ℝ), 0, 0],
      ![0, (e : ℝ), 0, (e : ℝ), 0], ![0, 0, (e : ℝ), 0, 1], ![0, 0, 0, 1, 20]] i j := (rfl)

/-- For `e > 0` the graph of `saddle e` is the path on five vertices. -/
theorem graph_saddle {e : ℝ≥0} (he : 0 < e) : (saddle e).graph = pathGraph 5 := by
  ext i j
  rw [graph_adj, saddle_cond, pathGraph_adj]
  fin_cases i <;> fin_cases j <;> simp [he]

/-- The weights of `saddle e` are `11, 1 + e, 2 e, 1 + e, 21`. -/
theorem weight_saddle (e : ℝ≥0) :
    (saddle e).weight = ![11, 1 + (e : ℝ), 2 * e, 1 + e, 21] := by
  funext x
  fin_cases x <;> simp [weight_eq_sum, Fin.sum_univ_five, saddle_cond] <;> ring

/-- For `e > 0` the network `saddle e` is connected. -/
theorem preconnected_saddle {e : ℝ≥0} (he : 0 < e) : (saddle e).graph.Preconnected :=
  graph_saddle he ▸ preconnected_pathGraph 5

/-- The two-well network: the wells `0` and `4`, and conductance `1/20` on both edges at the saddle
`2`. -/
noncomputable def twoWell : ElectricalNetwork (Fin 5) := saddle (1 / 20)

/-- The two-well network is the member `e = 1/20` of the family `saddle e`. -/
theorem saddle_one_div_twenty : saddle (1 / 20) = twoWell := (rfl)

/-- The conductances of the two-well network. -/
theorem twoWell_cond (i j : Fin 5) :
    twoWell.cond i j = ![![10, 1, 0, 0, 0], ![1, 0, 1 / 20, 0, 0], ![0, 1 / 20, 0, 1 / 20, 0],
      ![0, 0, 1 / 20, 0, 1], ![0, 0, 0, 1, 20]] i j := by
  rw [← saddle_one_div_twenty, saddle_cond]
  norm_num

/-- The graph of the two-well network is the path on five vertices. -/
theorem graph_twoWell : twoWell.graph = pathGraph 5 := by
  rw [← saddle_one_div_twenty, graph_saddle (by norm_num)]

/-- The weights of the two-well network are `11, 21/20, 1/10, 21/20, 21`. -/
theorem weight_twoWell : twoWell.weight = ![11, 21 / 20, 1 / 10, 21 / 20, 21] := by
  rw [← saddle_one_div_twenty, weight_saddle]
  norm_num

/-- The two-well network is connected. -/
theorem preconnected_twoWell : twoWell.graph.Preconnected :=
  graph_twoWell ▸ preconnected_pathGraph 5

end TauCeti.Examples.ElectricalNetworkTwoWell
