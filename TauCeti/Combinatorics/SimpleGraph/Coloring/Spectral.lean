/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import TauCeti.Combinatorics.SimpleGraph.Coloring.Degeneracy

/-!
# Colouring a graph by its largest adjacency eigenvalue

Wilf's bound: a finite simple graph on a nonempty vertex type can be properly coloured with
`⌊λ₁⌋ + 1` colours, where `λ₁` is the largest eigenvalue of its adjacency matrix. Since the
chromatic number is an integer, this says `χ(G) ≤ 1 + λ₁`. The bound is attained by complete
graphs and odd cycles, and it sharpens the greedy bound `χ(G) ≤ Δ + 1` because `λ₁ ≤ Δ`
(`SimpleGraph.largestEigenvalue_le_maxDegree`).

Every induced subgraph has largest eigenvalue at most `λ₁` by interlacing, and its minimum degree
is at most its own largest eigenvalue. So every nonempty set of vertices contains a vertex with at
most `⌊λ₁⌋` neighbours in the set, and the degeneracy colouring
`SimpleGraph.colorable_succ_of_forall_exists_card_le` applies.

## Main results

* `SimpleGraph.colorable_floor_largestEigenvalue_add_one`: Wilf's bound.
* `SimpleGraph.chromaticNumber_toNat_le_one_add_largestEigenvalue`: Wilf's bound in the real
  form `χ(G) ≤ 1 + λ₁`.

## References

* H. S. Wilf, *The eigenvalues of a graph and its chromatic number*, J. London Math. Soc. 42
  (1967), 330–332.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Proposition 3.6.1.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every nonempty finite set of vertices contains a vertex whose number of neighbours in the set
is at most the largest adjacency eigenvalue. -/
theorem exists_mem_card_filter_adj_le_largestEigenvalue [Nonempty V] {s : Finset V}
    (hs : s.Nonempty) :
    ∃ v ∈ s, (#{w ∈ s | G.Adj v w} : ℝ) ≤ G.largestEigenvalue := by
  have : Nonempty (s : Set V) := hs.to_subtype
  obtain ⟨v, hv⟩ := (G.induce (s : Set V)).exists_minimal_degree_vertex
  refine ⟨v, v.property, ?_⟩
  have hdeg : (G.induce (s : Set V)).degree v = #{w ∈ s | G.Adj v w} := by
    rw [← card_neighborFinset_eq_degree,
      ← card_map (Function.Embedding.subtype (· ∈ (s : Set V)))]
    congr 1
    ext w
    simp [and_comm]
  rw [← hdeg, ← hv]
  exact (G.induce (s : Set V)).minDegree_le_largestEigenvalue.trans
    (Embedding.induce (s : Set V)).largestEigenvalue_le

/-- **Wilf's bound.** A finite simple graph on a nonempty vertex type can be properly coloured with
`⌊λ₁⌋ + 1` colours, where `λ₁` is its largest adjacency eigenvalue (Wilf, 1967; Brouwer–Haemers,
Proposition 3.6.1). -/
theorem colorable_floor_largestEigenvalue_add_one [Nonempty V] :
    G.Colorable (⌊G.largestEigenvalue⌋₊ + 1) := by
  refine colorable_succ_of_forall_exists_card_le fun s hs => ?_
  obtain ⟨v, hv, hle⟩ := G.exists_mem_card_filter_adj_le_largestEigenvalue hs
  exact ⟨v, hv, Nat.le_floor hle⟩

/-- **Wilf's bound** in real form: `χ(G) ≤ 1 + λ₁`, where `λ₁` is the largest adjacency
eigenvalue. -/
theorem chromaticNumber_toNat_le_one_add_largestEigenvalue [Nonempty V] :
    (G.chromaticNumber.toNat : ℝ) ≤ 1 + G.largestEigenvalue := by
  have h := ENat.toNat_le_toNat G.colorable_floor_largestEigenvalue_add_one.chromaticNumber_le
    (ENat.natCast_ne_top _)
  rw [ENat.toNat_natCast] at h
  calc (G.chromaticNumber.toNat : ℝ) ≤ (⌊G.largestEigenvalue⌋₊ + 1 : ℕ) := by exact_mod_cast h
    _ ≤ 1 + G.largestEigenvalue := by
      push_cast
      linarith [Nat.floor_le G.largestEigenvalue_nonneg]

end SimpleGraph
