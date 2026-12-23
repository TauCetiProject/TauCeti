/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Menger.CutValue
public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric

/-!
# Edge connectivity and edge boundaries

On a finite simple graph, edge connectivity is the minimum size of the edge boundary of a nonempty
proper vertex set.

## Main results

* `SimpleGraph.le_edgeConnectivity_iff_forall_le_card_edgeBoundary`: on a finite vertex type,
  `k` is at most the edge connectivity if and only if every nonempty proper vertex set has at
  least `k` pairs in its edge boundary.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a finite vertex type, `k` is at most the edge connectivity exactly when every nonempty
proper vertex set has at least `k` pairs in its edge boundary. -/
theorem le_edgeConnectivity_iff_forall_le_card_edgeBoundary {k : ℕ} :
    (k : ℕ∞) ≤ G.edgeConnectivity ↔
      ∀ S : Finset V, S.Nonempty → S ≠ univ → k ≤ #(G.edgeBoundary S) := by
  constructor
  · rintro h S ⟨u, hu⟩ hS
    obtain ⟨v, -, hv⟩ := exists_of_ssubset (ssubset_univ_iff.2 hS)
    have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
    have := h.trans (G.edgeConnectivity_le_edgeReachability u v)
    rw [G.edgeReachability_eq_pairMinimumValue_unitCutCapacity huv, Nat.cast_le] at this
    rw [card_edgeBoundary_eq_unitCutCapacity]
    exact this.trans (TauCeti.TerminalCut.pairMinimumValue_le _ hu hv)
  · intro h
    rw [edgeConnectivity_eq_iInf_edgeReachability]
    refine le_iInf₂ fun u v ↦ ?_
    rcases eq_or_ne u v with rfl | huv
    · simp
    rw [G.edgeReachability_eq_pairMinimumValue_unitCutCapacity huv, Nat.cast_le]
    obtain ⟨S, hS⟩ := TauCeti.TerminalCut.exists_minimum G.unitCutCapacity
      (disjoint_singleton.mpr huv)
    obtain ⟨hu, hv⟩ := TauCeti.TerminalCut.isAdmissible_singleton.1 hS.admissible
    rw [hS.pairMinimumValue_eq, ← card_edgeBoundary_eq_unitCutCapacity]
    exact h S ⟨u, hu⟩ fun hS ↦ hv (hS ▸ mem_univ v)

end SimpleGraph
