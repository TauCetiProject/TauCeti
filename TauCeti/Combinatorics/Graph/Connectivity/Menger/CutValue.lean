/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.CutCapacity
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.Graph.Connectivity.Separator
public import Mathlib.Data.Set.Card

/-!
# Edge reachability and unit-capacity minimum cuts

Menger's theorem identifies the number of edge-disjoint paths between two vertices with the
least size of an edge separator. This file gives the equivalent cut-value interface: assigning
unit capacity to every actual edge makes the minimum cut value between two distinct actual
vertices equal to their local edge reachability. Parallel edges contribute separately, while
loops never contribute to a cut.

The threshold form is useful without choosing a minimum cut. The numerical form lets results about
minimum cut values, such as cut trees, apply to the deletion-based invariant.

## Main results

* `Graph.isEdgeReachable_iff_le_pairMinimumValue`: edge reachability at threshold `k` is
  equivalent to `k` being at most the minimum unit cut value.
* `Graph.edgeReachability_eq_pairMinimumValue`: the numerical local edge reachability is the
  minimum unit cut value, viewed in `ℕ∞`.
* `Graph.edgeReachability_eq_pairMinimumValue_pairCapacity`: aggregating parallel unit edges by
  their unordered endpoint pairs preserves this value.
* `SimpleGraph.edgeReachability_eq_pairMinimumValue_unitCutCapacity`: the native simple-graph
  specialization.

## References

* K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927).
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003,
  Section 9.1.
-/

public section

open Finset TauCeti

universe u v

namespace Graph

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- For distinct actual vertices of a finite multigraph, edge reachability at threshold `k` is
equivalent to `k` being at most the minimum cut value when every edge has capacity one. -/
theorem isEdgeReachable_iff_le_pairMinimumValue [Finite V(G)] [Fintype E(G)]
    {s t : V(G)} (hst : s ≠ t) (k : ℕ) :
    G.IsEdgeReachable k s t ↔
      k ≤ TerminalCut.pairMinimumValue (G.edgeCutCapacity fun _ ↦ (1 : ℕ)) s t := by
  classical
  let _ := Fintype.ofFinite V(G)
  constructor
  · intro hk
    obtain ⟨S, hS⟩ := TerminalCut.exists_minimum
      (G.edgeCutCapacity fun _ ↦ (1 : ℕ)) (disjoint_singleton.mpr hst)
    obtain ⟨hs, ht⟩ := TerminalCut.isAdmissible_singleton.mp hS.admissible
    let C := G.edgeCut (Subtype.val '' (S : Set V(G)))
    have hCfin : C.Finite := (Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet
    have hle : (k : ℕ∞) ≤ C.encard := not_lt.mp fun hlt ↦ by
      have hs' : (s : α) ∈ Subtype.val '' (S : Set V(G)) := ⟨s, hs, rfl⟩
      have ht' : (t : α) ∉ Subtype.val '' (S : Set V(G)) := by
        rintro ⟨w, hw, hwt⟩
        exact ht (Subtype.ext hwt ▸ hw)
      exact G.not_reachable_deleteEdges_edgeCut hs' ht'
        ((isEdgeReachable_def.mp hk) (F := C) hlt)
    rw [← hCfin.cast_ncard_eq, Nat.cast_le] at hle
    rwa [hS.pairMinimumValue_eq, edgeCutCapacity_one]
  · intro hk
    rw [isEdgeReachable_def]
    intro F hFk
    by_contra hF
    have hFfin : F.Finite := Set.encard_ne_top_iff.mp
      (ne_top_of_lt (hFk.trans (ENat.natCast_lt_top k)))
    obtain ⟨S, hs, ht, hSF⟩ := IsEdgeSetSeparator.exists_finset_edgeCut_subset
      (A := {s}) (B := {t}) (by simpa [isEdgeSetSeparator_def] using hF)
    rw [Set.singleton_subset_iff, Finset.mem_coe] at hs
    rw [Set.disjoint_singleton_right, Finset.mem_coe] at ht
    have hmin :
        TerminalCut.pairMinimumValue (G.edgeCutCapacity fun _ ↦ (1 : ℕ)) s t ≤ F.ncard :=
      (TerminalCut.pairMinimumValue_le _ hs ht).trans <| by
        rw [edgeCutCapacity_one]
        exact Set.ncard_le_ncard hSF hFfin
    have hFcard : F.ncard < k := by
      rw [← Nat.cast_lt (α := ℕ∞), hFfin.cast_ncard_eq]
      exact hFk
    exact (not_lt_of_ge (hk.trans hmin)) hFcard

/-- For distinct actual vertices of a finite multigraph, local edge reachability is its minimum
unit-capacity cut value, viewed in `ℕ∞`. -/
theorem edgeReachability_eq_pairMinimumValue [Finite V(G)] [Fintype E(G)] {s t : V(G)}
    (hst : s ≠ t) :
    G.edgeReachability s t =
      ((TerminalCut.pairMinimumValue (G.edgeCutCapacity fun _ ↦ (1 : ℕ)) s t : ℕ) : ℕ∞) := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro k
  rw [← isEdgeReachable_iff_le_edgeReachability,
    isEdgeReachable_iff_le_pairMinimumValue hst, Nat.cast_le]

/-- Local edge reachability is the pair minimum value extended to `ℕ∞`, with value `⊤` on
the diagonal. -/
theorem edgeReachability_eq_iInf_pairMinimumValue (G : Graph α β)
    [Finite V(G)] [Fintype E(G)] (s t : V(G)) :
    G.edgeReachability s t =
      ⨅ (_ : s ≠ t),
        ((TerminalCut.pairMinimumValue (G.edgeCutCapacity fun _ ↦ (1 : ℕ)) s t : ℕ) : ℕ∞) := by
  by_cases hst : s = t
  · subst t
    simp [G.edgeReachability_self s.property]
  · simp [hst, G.edgeReachability_eq_pairMinimumValue hst]

/-- Aggregating the unit capacities of parallel edges by their unordered pairs does not change
the minimum cut value computing local edge reachability. The aggregated capacity of a pair is its
edge multiplicity, rather than merely the adjacency indicator. -/
theorem edgeReachability_eq_pairMinimumValue_pairCapacity [Fintype V(G)] [Fintype E(G)]
    {s t : V(G)} (hst : s ≠ t) :
    G.edgeReachability s t =
      ((TerminalCut.pairMinimumValue
        (pairCutCapacity (G.pairCapacity fun _ ↦ (1 : ℕ))) s t : ℕ) : ℕ∞) := by
  rw [G.pairCutCapacity_pairCapacity (fun _ ↦ (1 : ℕ)),
    edgeReachability_eq_pairMinimumValue hst]

end Graph

open scoped Graph

namespace SimpleGraph

variable {V : Type*}

/-- For distinct vertices, simple-graph edge reachability is the minimum unit cut value, viewed
in `ℕ∞`. -/
theorem edgeReachability_eq_pairMinimumValue_unitCutCapacity [Finite V] (G : SimpleGraph V)
    {s t : V} (hst : s ≠ t) :
    G.edgeReachability s t =
      ((TerminalCut.pairMinimumValue G.unitCutCapacity s t : ℕ) : ℕ∞) := by
  let _ := Fintype.ofFinite V
  let e := G.ofSimpleGraphVertexEquiv
  have hmap (S : Finset V) :
      S.map e.toEmbedding = G.toOfSimpleGraphFinset S := by
    exact (G.toOfSimpleGraphFinset_eq_map S).symm
  have he (S : Finset V) :
      (Graph.ofSimpleGraph G).edgeCutCapacity (fun _ ↦ (1 : ℕ))
          (S.map e.toEmbedding) = G.unitCutCapacity S := by
    rw [hmap]
    exact (G.unitCutCapacity_eq_edgeCutCapacity S).symm
  have hst' : e s ≠ e t := e.injective.ne hst
  have hreach :=
    (Graph.ofSimpleGraph G).edgeReachability_eq_pairMinimumValue (s := e s) (t := e t) hst'
  have hmin := TerminalCut.pairMinimumValue_map G.unitCutCapacity e
    ((Graph.ofSimpleGraph G).edgeCutCapacity fun _ ↦ (1 : ℕ)) he s t
  simp only [e, Graph.edgeReachability_ofSimpleGraph,
    G.ofSimpleGraphVertexEquiv_apply_val] at hreach
  exact hreach.trans (congrArg (↑· : ℕ → ℕ∞) hmin)

/-- Simple-graph edge reachability is the unit pair minimum value extended to `ℕ∞`, with
value `⊤` on the diagonal. -/
theorem edgeReachability_eq_iInf_pairMinimumValue_unitCutCapacity [Finite V]
    (G : SimpleGraph V) (s t : V) :
    G.edgeReachability s t =
      ⨅ (_ : s ≠ t), ((TerminalCut.pairMinimumValue G.unitCutCapacity s t : ℕ) : ℕ∞) := by
  by_cases hst : s = t
  · subst t
    simp
  · simp [hst, G.edgeReachability_eq_pairMinimumValue_unitCutCapacity hst]

end SimpleGraph
