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

The path `0, 1, 2, 3, 4` with conductances `c(0, 1) = c(3, 4) = 1` and `c(1, 2) = c(2, 3) = 1/20`,
and with loops `c(0, 0) = 10` and `c(4, 4) = 20`. The random walk on it stays for a long time near
one of the wells `0` and `4`, which the small conductances at the saddle `2` separate.
-/

public section

namespace TauCeti.Examples.ElectricalNetworkTwoWell

open TauCeti ElectricalNetwork SimpleGraph

/-- The network with the wells `0` and `4` and the saddle `2`. -/
noncomputable def twoWell : ElectricalNetwork (Fin 5) where
  cond i j := ![![10, 1, 0, 0, 0], ![1, 0, 1 / 20, 0, 0], ![0, 1 / 20, 0, 1 / 20, 0],
    ![0, 0, 1 / 20, 0, 1], ![0, 0, 0, 1, 20]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The conductances of the two-well network. -/
theorem twoWell_cond (i j : Fin 5) :
    twoWell.cond i j = ![![10, 1, 0, 0, 0], ![1, 0, 1 / 20, 0, 0], ![0, 1 / 20, 0, 1 / 20, 0],
      ![0, 0, 1 / 20, 0, 1], ![0, 0, 0, 1, 20]] i j := (rfl)

/-- The graph of the two-well network is the path on five vertices. -/
theorem graph_twoWell : twoWell.graph = pathGraph 5 := by
  ext i j
  rw [graph_adj, twoWell_cond, pathGraph_adj]
  fin_cases i <;> fin_cases j <;> simp

/-- The weights of the two-well network are `11, 21/20, 1/10, 21/20, 21`. -/
theorem weight_twoWell : twoWell.weight = ![11, 21 / 20, 1 / 10, 21 / 20, 21] := by
  funext x
  fin_cases x <;> norm_num [weight_eq_sum, Fin.sum_univ_five, twoWell_cond]

/-- The two-well network is connected. -/
theorem preconnected_twoWell : twoWell.graph.Preconnected :=
  graph_twoWell ▸ preconnected_pathGraph 5

end TauCeti.Examples.ElectricalNetworkTwoWell
