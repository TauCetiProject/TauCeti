/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Unions of connected components

A set of vertices of a graph is a union of connected components exactly when no edge leaves it.

## Main results

* `SimpleGraph.exists_biUnion_supp_eq_iff`: a set `A` is a union of supports of connected components
  exactly when every neighbour of a vertex of `A` lies in `A`.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Unions of connected components are the sets closed under adjacency.** -/
theorem exists_biUnion_supp_eq_iff {A : Set V} :
    (∃ 𝒞 : Set G.ConnectedComponent, ⋃ C ∈ 𝒞, C.supp = A) ↔
      ∀ ⦃v w : V⦄, G.Adj v w → v ∈ A → w ∈ A := by
  refine ⟨?_, fun h ↦ ⟨G.connectedComponentMk '' A, Set.ext fun w ↦ ?_⟩⟩
  · rintro ⟨𝒞, rfl⟩ v w hvw hv
    simp only [Set.mem_iUnion, exists_prop] at hv ⊢
    obtain ⟨C, hC, hvC⟩ := hv
    exact ⟨C, hC, C.mem_supp_of_adj_mem_supp hvC hvw⟩
  · simp only [Set.mem_iUnion, exists_prop, Set.exists_mem_image,
      ConnectedComponent.mem_supp_connectedComponentMk_iff]
    exact ⟨fun ⟨_, hv, hvw⟩ ↦ hvw.imp_of_adj h hv, fun hw ↦ ⟨w, hw, .rfl⟩⟩

end SimpleGraph
