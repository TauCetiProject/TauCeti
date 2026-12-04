/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix
public import TauCeti.Combinatorics.SimpleGraph.TwoGraph

/-!
# Two-graphs and switching classes

The odd triples of a graph determine its Seidel switching class. Conversely every two-graph
arises this way. Fixing a vertex gives a canonical representative with that vertex isolated. The
coherent triples through it give the edges on the other vertices.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, §10.2, pp. 148–149.
-/

public section

open Finset

variable {V : Type*}

namespace SimpleGraph

/-- Seidel switching preserves the set of triples spanning an odd number of edges. -/
@[simp]
theorem oddTripleSet_switch (G : SimpleGraph V) (U : Set V) :
    (G.switch U).oddTripleSet = G.oddTripleSet := by
  classical
  ext t
  by_cases ht : t.card = 3
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht
    rw [triple_mem_oddTripleSet_iff, triple_mem_oddTripleSet_iff]
    simp only [switch_adj]
    grind only [xor_def]
  · simp [mem_oddTripleSet, ht]

/-- Two graphs on the same vertices have equal odd triples exactly when one is a Seidel
switch of the other. -/
theorem oddTripleSet_eq_oddTripleSet_iff {G H : SimpleGraph V} :
    G.oddTripleSet = H.oddTripleSet ↔ ∃ U : Set V, H = G.switch U := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨∅, Subsingleton.elim _ _⟩
    obtain ⟨o⟩ := hV
    refine ⟨{v | Xor (G.Adj o v) (H.Adj o v)}, ?_⟩
    ext a b
    obtain rfl | hab := eq_or_ne a b
    · simp
    have htr := Set.ext_iff.mp h ({o, a, b} : Finset V)
    simp only [triple_mem_oddTripleSet_iff, xor_def] at htr
    simp only [switch_adj, Set.mem_ofPred_eq, xor_def]
    grind only
  · rintro ⟨U, rfl⟩
    exact (G.oddTripleSet_switch U).symm

end SimpleGraph

namespace TauCeti.IsTwoGraph

variable {Δ : Set (Finset V)}

/-- For any prescribed vertex there is a unique graph realizing the two-graph in which
that vertex is isolated. -/
theorem existsUnique_oddTripleSet_eq_and_isIsolated (hΔ : IsTwoGraph Δ) (o : V) :
    ∃! G : SimpleGraph V, G.oddTripleSet = Δ ∧ G.IsIsolated o := by
  classical
  have hpair (a b : V) : ({a, b} : Finset V) ∉ Δ := fun h =>
    (card_le_two (a := a) (b := b)).not_gt (by rw [(isTwoGraph_iff.mp hΔ).1 _ h]; decide)
  let G := SimpleGraph.fromRel fun a b => ({o, a, b} : Finset V) ∈ Δ
  have adj (a b : V) : G.Adj a b ↔ {o, a, b} ∈ Δ := by
    rw [SimpleGraph.fromRel_adj, pair_comm b a, or_self]
    exact and_iff_right_of_imp fun h heq => by
      subst b
      exact hpair o a (by simpa using h)
  have iso (v : V) : ¬G.Adj o v := by simpa [adj] using hpair o v
  refine ⟨G, ⟨G.isTwoGraph_oddTripleSet.eq_of_triple_mem_iff hΔ o ?_, iso⟩, ?_⟩
  · intro a b
    rw [SimpleGraph.triple_mem_oddTripleSet_iff]
    simp [iso, adj, xor_def]
  · rintro H ⟨hH, ho⟩
    ext a b
    rw [adj, ← hH, SimpleGraph.triple_mem_oddTripleSet_iff]
    simp [ho a, ho b]

/-- Every two-graph is the family of odd triples of a graph on the same vertex type. -/
theorem exists_oddTripleSet_eq (hΔ : IsTwoGraph Δ) : ∃ G : SimpleGraph V, G.oddTripleSet = Δ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨⊥, ?_⟩
    ext t
    have ht : t.card ≠ 3 := by simp [Subsingleton.elim t ∅]
    exact iff_of_false (fun h => ht (SimpleGraph.mem_oddTripleSet.mp h).1)
      (fun h => ht ((isTwoGraph_iff.mp hΔ).1 t h))
  · obtain ⟨o⟩ := hV
    obtain ⟨G, ⟨hG, _⟩, _⟩ := hΔ.existsUnique_oddTripleSet_eq_and_isIsolated o
    exact ⟨G, hG⟩

end TauCeti.IsTwoGraph
