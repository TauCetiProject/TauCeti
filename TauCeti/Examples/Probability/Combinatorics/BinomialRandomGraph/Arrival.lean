/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Arrival
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic

/-!
# Regression examples: arrival times of graph properties

* On two vertices, connectivity arrives when the clock of the only edge rings
  (`TauCeti.Examples.GraphArrival.arrival_connected_fin_two`), and the graph is
  connected at that very time. With the strict threshold `U e < t` it would not be.
* For independent uniform clocks this arrival time is uniform.
* A property of no graph arrives at time `1`, although it does not hold then.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph TauCeti.RandomGraph unitInterval

namespace TauCeti.Examples.GraphArrival

/-- A graph on two vertices is connected exactly when it has its only possible edge. -/
theorem connected_fin_two_iff (G : SimpleGraph (Fin 2)) : G.Connected ↔ G.Adj 0 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, hy⟩ := h.preconnected.exists_adj_of_nontrivial 0
    fin_cases y
    · exact absurd hy (G.irrefl)
    · exact hy
  · have : G = ⊤ := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [h, h.symm]
    exact this ▸ connected_top

/-- On two vertices, connectivity arrives with the only edge. -/
theorem arrival_connected_fin_two (U : Sym2 (Fin 2) → I) :
    arrival Connected U = U s(0, 1) :=
  eq_of_forall_ge_iff fun t => by
    rw [arrival_le_iff (fun _ _ h hG => hG.mono h) connected_top, connected_fin_two_iff, atTime_adj]
    simp

example (U : Sym2 (Fin 2) → I) : (atTime U (U s(0, 1))).Connected :=
  arrival_connected_fin_two U ▸ atTime_arrival ⟨1, by simp⟩

example (U : Sym2 (Fin 2) → I) :
    ¬(fromEdgeSet {e | U e < arrival Connected U}).Connected := by
  simp [connected_fin_two_iff, arrival_connected_fin_two]

example (t : I) : (clocks (Fin 2)).real {U | arrival Connected U ≤ t} = t := by
  rw [clocks_real_setOf_arrival_le (fun _ _ h hG => hG.mono h) connected_top]
  simp [connected_fin_two_iff, binomialRandom_real_setOf_adj]

example {V : Type*} (U : Sym2 V → I) : arrival (fun _ => False) U = 1 :=
  arrival_eq_one fun _ => id

end TauCeti.Examples.GraphArrival
