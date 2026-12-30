/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
public import TauCeti.Combinatorics.SimpleGraph.Transitive.Basic

/-!
# Cliques in edge-transitive graphs

`SimpleGraph.IsEdgeTransitive.cliqueFree_iff` reduces clique exclusion to the common
neighbours of any fixed edge.
-/

public section

open Finset

namespace SimpleGraph

/-- An edge-transitive graph contains no clique of size `n + 2` exactly when the common
neighbours of the endpoints of a fixed edge contain no clique of size `n`. -/
theorem IsEdgeTransitive.cliqueFree_iff {V : Type*} {G : SimpleGraph V} {a b : V} {n : ℕ}
    (hG : G.IsEdgeTransitive) (hab : G.Adj a b) :
    G.CliqueFree (n + 2) ↔ G.CliqueFreeOn (G.commonNeighbors a b) n := by
  classical
  constructor
  · intro h
    have ha := (h.cliqueFreeOn _ (s := Set.univ)).of_succ _ (Set.mem_univ a)
    rw [Set.univ_inter] at ha
    rw [commonNeighbors_eq]
    exact ha.of_succ _ ((G.mem_neighborSet a b).2 hab)
  intro h s hs
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (show 1 < #s by rw [hs.card_eq]; omega)
  obtain ⟨e, he⟩ := isEdgeTransitive_iff.mp hG _ (G.mem_edgeSet.mpr (hs.isClique hu hv huv))
    _ (G.mem_edgeSet.mpr hab)
  let t := s.image e.toHom
  have ht : G.IsNClique (n + 2) t := e.toHom.isNClique_image hs
  have heu : e u ∈ t := mem_image.mpr ⟨u, hu, rfl⟩
  have hev : e v ∈ t := mem_image.mpr ⟨v, hv, rfl⟩
  have ⟨ha, hb⟩ : a ∈ t ∧ b ∈ t := by
    rcases Sym2.eq_iff.mp (by simpa using he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨heu, hev⟩
    · exact ⟨hev, heu⟩
  refine h ?_ ((ht.erase_of_mem hb).erase_of_mem (mem_erase_of_ne_of_mem hab.ne ha))
  intro x hx
  obtain ⟨hxa, hx⟩ := mem_erase.mp hx
  obtain ⟨hxb, hxt⟩ := mem_erase.mp hx
  exact (mem_commonNeighbors _).mpr
    ⟨ht.isClique ha hxt hxa.symm, ht.isClique hb hxt hxb.symm⟩

end SimpleGraph
