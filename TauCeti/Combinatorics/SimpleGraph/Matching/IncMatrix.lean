/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.Matching
import TauCeti.Combinatorics.SimpleGraph.IncMatrix

/-!
# Matchings and the incidence matrix

Let `G` be a simple graph on a finite vertex type. An edge vector `x : G.edgeSet → R` has, at a
vertex `v`, the sum `∑ e, G.incMatrix R v e * x e` of its values on the edges at `v`. The indicator
vector of a matching has sum `1` at the vertices it covers and `0` elsewhere.

## Main results

* `SimpleGraph.Subgraph.IsMatching.sum_incMatrix_mul_indicator`: the sum at a vertex `v` of the
  indicator vector of a matching `M` is `1` when `M` covers `v` and `0` otherwise.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The indicator vector of a matching has sum `1` at each vertex the matching covers and sum `0`
at every other vertex. -/
theorem Subgraph.IsMatching.sum_incMatrix_mul_indicator {R : Type*} [NonAssocSemiring R]
    {M : G.Subgraph} (hM : M.IsMatching) (v : V) :
    ∑ e : G.edgeSet, G.incMatrix R v e * {e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet}.indicator 1 e =
      M.verts.indicator 1 v := by
  classical
  have hterm (e : G.edgeSet) : G.incMatrix R v e *
      {e : G.edgeSet | (e : Sym2 V) ∈ M.edgeSet}.indicator 1 e =
        if (e : Sym2 V) ∈ M.edgeSet ∧ v ∈ (e : Sym2 V) then 1 else 0 := by
    simp [← unsignedIncMatrix_apply_eq_incMatrix, Set.indicator_apply, ← ite_and]
  simp only [hterm]
  by_cases hv : v ∈ M.verts
  · rw [indicator_of_mem hv, Pi.one_apply]
    obtain ⟨w, hvw, -⟩ := hM hv
    rw [Finset.sum_eq_single ⟨s(v, w), M.adj_sub hvw⟩]
    · simp [hvw]
    · rintro ⟨e, he⟩ - hne
      refine ite_eq_right_iff.2 fun ⟨heM, hve⟩ ↦ absurd ?_ hne
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hve
      obtain rfl := hM.eq_of_adj_left hvw heM
      rfl
    · simp
  · rw [indicator_of_notMem hv]
    exact Finset.sum_eq_zero fun e _ ↦
      ite_eq_right_iff.2 fun h ↦ absurd (M.mem_verts_of_mem_edge h.1 h.2) hv

end SimpleGraph
