/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Replicate
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Replication with a deleted edge

Suppose that an edge `uv` lies in no triangle. Replicate `v`, then delete the edge from `u` to
the replica. By `SimpleGraph.isPerfect_replicate_deleteEdges_iff`, the resulting graph is perfect
exactly when the original graph is perfect. This is the variant of Lovász's replication lemma
used to colour a block of a 2-join when its marker path has odd length.

The key is a local criterion for deleting an edge `xy` from a perfect graph. In each induced
subgraph containing both ends, either `x` can take the colour of `y` after deletion, or a
neighbour of `x` can replace `y` in every clique containing the edge. In the latter case the
clique number stays the same, so the old colouring suffices.

## References

* G. Cornuéjols, *The strong perfect graph conjecture*, Proceedings of the International
  Congress of Mathematicians, Beijing 2002, Vol. III, §3, Claim 2 in the proof of Theorem 3.2.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y : V}

/-- The colouring step of the edge deletion criterion on a finite vertex set. -/
private theorem colorable_cliqueNum_of_isPerfect_sup_edge [Finite V]
    (hG : (G ⊔ edge x y).IsPerfect)
    (h : G.IsCompleteBetween (G.commonNeighbors x y) (G.neighborSet x \ G.neighborSet y)) :
    G.Colorable G.cliqueNum := by
  classical
  by_cases he : edge x y ≤ G
  · rw [sup_of_le_left he] at hG
    exact hG.colorable_cliqueNum
  rw [edge_le_iff, not_or] at he
  obtain ⟨hxy, hn⟩ := he
  by_cases hsub : G.neighborSet x ⊆ G.neighborSet y
  · -- Colour without x, then give x the colour of y.
    have heq : (G ⊔ edge x y).induce {x}ᶜ = G.induce {x}ᶜ := by
      ext a b
      simp only [induce_adj, sup_adj, edge_adj]
      grind [a.property, b.property]
    have hp := hG.induce {x}ᶜ
    rw [heq] at hp
    have hc := hp.colorable_cliqueNum.mono (G.cliqueNum_induce_le _)
    exact hc.of_induce_compl_singleton_of_neighborSet_subset hxy hsub
  obtain ⟨w, hw⟩ := Set.nonempty_of_not_subset hsub
  apply (hG.colorable_cliqueNum.mono_left (le_sup_left : G ≤ G ⊔ edge x y)).mono
  obtain ⟨s, hs⟩ := (G ⊔ edge x y).exists_isNClique_cliqueNum
  by_cases hc : G.IsClique (s : Set V)
  · exact hs.card_eq ▸ hc.card_le_cliqueNum
  obtain ⟨hxs, hys⟩ := (hs.isClique.not_isClique_iff_of_sup_edge hxy hn).mp hc
  obtain ⟨hx, hy⟩ := (isClique_sup_edge_of_ne_iff hxy).mp hs.isClique
  -- Replace y by w. Every other vertex except x is a common neighbour of x and y.
  have hs' := (edge_comm x y ▸ hs : (G ⊔ edge y x).IsNClique (G ⊔ edge x y).cliqueNum s)
  have ht := (hs'.erase_of_sup_edge_of_mem hys).insert (a := w) (by
    intro z hz
    obtain ⟨hzy, hzs⟩ := Finset.mem_erase.mp hz
    by_cases hzx : z = x
    · subst z
      exact ((G.mem_neighborSet _ _).mp hw.1).symm
    have hxz := hy ⟨hxs, hxy⟩ ⟨hzs, hzy⟩ (Ne.symm hzx)
    have hyz := hx ⟨hys, Ne.symm hxy⟩ ⟨hzs, hzx⟩ hzy.symm
    exact (h (G.mem_commonNeighbors.mpr ⟨hxz, hyz⟩) hw).symm)
  have hle := ht.isClique.card_le_cliqueNum
  rw [ht.card_eq] at hle
  omega

/-- Deleting an edge `xy` preserves perfection if the common neighbours of `x` and `y` are
complete to the neighbours of `x` that do not see `y`. The condition is stated in the graph
after deletion. -/
theorem IsPerfect.of_sup_edge_of_isCompleteBetween (hG : (G ⊔ edge x y).IsPerfect)
    (h : G.IsCompleteBetween (G.commonNeighbors x y) (G.neighborSet x \ G.neighborSet y)) :
    G.IsPerfect := by
  refine isPerfect_iff_forall_colorable.mpr fun s ↦ ?_
  have hp := hG.induce (s : Set V)
  by_cases hmem : x ∈ s ∧ y ∈ s
  · let a : (s : Set V) := ⟨x, hmem.1⟩
    let b : (s : Set V) := ⟨y, hmem.2⟩
    have heq : (G ⊔ edge x y).induce (s : Set V) = G.induce (s : Set V) ⊔ edge a b := by
      ext u v
      simp only [induce_adj, sup_adj, edge_adj, ne_eq, Subtype.ext_iff, a, b]
    rw [heq] at hp
    apply colorable_cliqueNum_of_isPerfect_sup_edge hp
    simpa only [commonNeighbors_eq, neighborSet_induce, Set.preimage_inter, Set.preimage_sdiff,
      a, b] using h.induce G (s : Set V)
  have heq : (G ⊔ edge x y).induce (s : Set V) = G.induce (s : Set V) := by
    ext u v
    simp only [induce_adj, sup_adj, edge_adj]
    grind [u.property, v.property]
  rw [heq] at hp
  exact hp.colorable_cliqueNum

/-- Replicating `y` and removing the edge from its replica to `x` preserves and reflects
perfection when `x` and `y` have no common neighbour (Cornuéjols, §3, Claim 2). -/
@[simp]
theorem isPerfect_replicate_deleteEdges_iff (h : G.commonNeighbors x y = ∅) :
    ((G.replicate y).deleteEdges {s(none, some x)}).IsPerfect ↔ G.IsPerfect := by
  constructor
  · intro hp
    exact hp.of_isIndContained ⟨{
      toFun := some
      inj' := Option.some_injective V
      map_rel_iff' := by simp }⟩
  intro hp
  rw [deleteEdges, ← edge]
  have hr := hp.replicate y
  by_cases he : (G.replicate y).Adj none (some x)
  · have hle := ((G.replicate y).edge_le_iff (v := none) (w := some x)).mpr (Or.inr he)
    rw [← sdiff_sup_cancel hle] at hr
    apply hr.of_sup_edge_of_isCompleteBetween
    -- The only possible common neighbour of the replica and x is y.
    rintro (_ | z) hz
    · simp [mem_commonNeighbors] at hz
    rintro (_ | w) hw
    · simp [mem_neighborSet] at hw
    simp only [mem_commonNeighbors, mem_neighborSet, Set.mem_sdiff, sdiff_adj, edge_adj,
      replicate_adj_none_some, replicate_adj_some_some] at hz hw ⊢
    have hzy : z = y := hz.1.1.resolve_right fun hyz ↦ by
      have hz' := G.mem_commonNeighbors.mpr ⟨hz.2.1, hyz⟩
      simp [h] at hz'
    subst z
    grind [adj_comm]
  · rw [sdiff_edge _ he]
    exact hr

end SimpleGraph
