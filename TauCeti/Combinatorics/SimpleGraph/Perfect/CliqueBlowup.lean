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
import TauCeti.Combinatorics.SimpleGraph.Maps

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
  have heq : G.cliqueBlowup w = (Gᶜ.comap Sigma.fst)ᶜ := by
    ext a b
    rw [cliqueBlowup_adj, compl_comap_compl_adj]
  rw [heq]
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

end SimpleGraph
