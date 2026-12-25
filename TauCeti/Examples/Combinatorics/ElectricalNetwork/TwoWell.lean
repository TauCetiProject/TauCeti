/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Combinatorics.ElectricalNetwork.Basic
import Mathlib.Tactic.FinCases

/-!
# The two-well network

The path `0, 1, 2, 3, 4` with conductances `c(0, 1) = c(3, 4) = 1` and `c(1, 2) = c(2, 3) = 1/20`,
and with loops `c(0, 0) = 10` and `c(4, 4) = 20`. The random walk on it stays for a long time near
one of the wells `0` and `4`, which the small conductances at the saddle `2` separate.
-/

public section

namespace TauCeti.Examples.ElectricalNetworkTwoWell

open TauCeti ElectricalNetwork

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

/-- The two-well network is connected. -/
theorem preconnected_twoWell : twoWell.graph.Preconnected := by
  have h (i j : Fin 5) (hij : i ≠ j) (hc : 0 < twoWell.cond i j) : twoWell.graph.Reachable i j :=
    (twoWell.graph_adj.2 ⟨hij, hc⟩).reachable
  have h1 := h 1 0 (by decide) (by simp [twoWell_cond])
  have h2 := (h 2 1 (by decide) (by simp [twoWell_cond])).trans h1
  have h3 := (h 3 2 (by decide) (by simp [twoWell_cond])).trans h2
  have h4 := (h 4 3 (by decide) (by simp [twoWell_cond])).trans h3
  have h0 (u : Fin 5) : twoWell.graph.Reachable u 0 := by
    fin_cases u
    exacts [.refl _, h1, h2, h3, h4]
  exact fun u v => (h0 u).trans (h0 v).symm

end TauCeti.Examples.ElectricalNetworkTwoWell
