/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Perfect matchings in forests

`SimpleGraph.IsAcyclic.eq_of_isPerfectMatching` combines
`SimpleGraph.Subgraph.IsPerfectMatching.symmDiff_isCycles` with
`SimpleGraph.isAcyclic_iff_forall_adj_isBridge` to show that forests have at most one perfect
matching.
-/

public section

open scoped symmDiff

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A finite acyclic graph satisfying `IsCycles` has no edges. -/
theorem IsAcyclic.eq_bot_of_isCycles [Finite V] (hG : G.IsAcyclic)
    (hCycles : G.IsCycles) : G = ⊥ := by
  apply eq_bot_iff_forall_not_adj.mpr
  intro v w hadj
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG hadj)
    (hCycles.reachable_deleteEdges hadj)

/-- If `G` is a finite acyclic graph and `M` and `N` are perfect matchings of `G`, then
`M = N`. -/
theorem IsAcyclic.eq_of_isPerfectMatching [Finite V] (hG : G.IsAcyclic)
    {M N : G.Subgraph} (hM : M.IsPerfectMatching) (hN : N.IsPerfectMatching) : M = N := by
  let D := M.spanningCoe ∆ N.spanningCoe
  have hD : D.IsCycles := hM.symmDiff_isCycles hN
  have hle : D ≤ G :=
    symmDiff_le_sup.trans (sup_le M.spanningCoe_le N.spanningCoe_le)
  have hforest : D.IsAcyclic := hG.anti hle
  have hbot : D = ⊥ := hforest.eq_bot_of_isCycles hD
  have hverts : M.verts = N.verts := hM.2.verts_eq_univ.trans hN.2.verts_eq_univ.symm
  have hadj : M.Adj = N.Adj := Subgraph.spanningCoe_inj.mp (symmDiff_eq_bot.mp hbot)
  exact Subgraph.ext hverts hadj

end SimpleGraph
