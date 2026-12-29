/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Clique.Blowup
public import TauCeti.Combinatorics.SimpleGraph.Perfect.Basic

import TauCeti.Combinatorics.SimpleGraph.Perfect.Complement
import TauCeti.Combinatorics.SimpleGraph.Perfect.Replicate

/-!
# Clique blow-ups and weighted covers of perfect graphs

* `SimpleGraph.IsPerfect.cliqueBlowup` specializes Lovász's replication lemma to natural weights.
* `SimpleGraph.IsPerfect.exists_weighted_cover` is Lovász's weighted cover theorem in the
  form used by Chvátal and Sbihi in *Bull-free Berge graphs are perfect*, The Homogeneous
  Pair Lemma. Compactness in `SimpleGraph.IsPerfect.colorable_compl_of_indepSetFree` allows
  the vertex type to be infinite.
-/

public section

namespace SimpleGraph

open scoped Finset

variable {V : Type*} {G : SimpleGraph V} {w : V → ℕ} {k : ℕ}

/-- Clique blow-ups preserve perfection, even for unbounded weights. -/
theorem IsPerfect.cliqueBlowup (hG : G.IsPerfect) (w : V → ℕ) :
    (G.cliqueBlowup w).IsPerfect := by
  rw [cliqueBlowup_def]
  exact hG.compl_comap_compl Sigma.fst

/-- Lovász's weighted cover theorem. If every finite clique of a perfect graph has weight
at most `k`, there are `k` independent sets covering each vertex exactly its weight many times.
The sets may repeat and may be empty. -/
theorem IsPerfect.exists_weighted_cover (hG : G.IsPerfect)
    (h : ∀ s : Finset V, G.IsClique s → ∑ v ∈ s, w v ≤ k) :
    ∃ S : Fin k → Set V, (∀ i, G.IsIndepSet (S i)) ∧ ∀ v, {i | v ∈ S i}.ncard = w v := by
  have hf := (indepSetFree_compl _).mpr (cliqueFree_cliqueBlowup_iff.mpr h)
  have hc := (hG.cliqueBlowup w).compl.colorable_compl_of_indepSetFree hf
  rw [compl_compl] at hc
  exact hc.exists_weighted_cover

/-- On a perfect induced subgraph, give each vertex a set of colours of the prescribed size,
with adjacent vertices receiving disjoint sets. The colour sets are indexed by the original
vertices and disjointness holds along every edge of the ambient graph. -/
theorem IsPerfect.exists_multicoloring_induce {s : Set V} (hs : (G.induce s).IsPerfect)
    (h : ∀ t : Finset V, ↑t ⊆ s → G.IsClique t → ∑ v ∈ t, w v ≤ k) :
    ∃ P : V → Set (Fin k), (∀ v ∈ s, (P v).ncard = w v) ∧
      ∀ ⦃u v⦄, G.Adj u v → Disjoint (P u) (P v) := by
  have bound (t : Finset s) (ht : (G.induce s).IsClique t) : ∑ v ∈ t, w v.val ≤ k := by
    have hcl := isClique_induce_iff.mp ht
    simpa only [Finset.sum_map, Function.Embedding.subtype_apply] using
      h _ t.map_subtype_subset (by rwa [Finset.coe_map])
  obtain ⟨S, hS, hw⟩ := hs.exists_weighted_cover (w := fun v ↦ w v.val) bound
  refine ⟨fun v ↦ {i | v ∈ Subtype.val '' S i}, ?_, ?_⟩
  · intro v hv
    simpa [hv] using hw ⟨v, hv⟩
  · intro u v huv
    apply Set.disjoint_left.mpr
    rintro i ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact hS i ha hb (Subtype.coe_ne_coe.mp huv.ne) (induce_adj.mpr huv)

end SimpleGraph
