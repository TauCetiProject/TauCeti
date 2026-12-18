/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Basic results about Hamiltonian walks

These results describe Hamiltonian paths obtained by deleting a vertex from a Hamiltonian path or
cycle, and show that being Hamiltonian is invariant under graph isomorphism.

## Main results

* `SimpleGraph.Walk.IsHamiltonian.exists_isHamiltonian_walk_induce_ne`: deleting the final
  vertex of a nontrivial Hamiltonian path gives a Hamiltonian path on the remaining vertices.
* `SimpleGraph.Walk.IsHamiltonianCycle.exists_isHamiltonian_walk_induce_ne`: deleting the base
  vertex of a Hamiltonian cycle gives a Hamiltonian path on the remaining vertices.
* `SimpleGraph.Embedding.exists_isHamiltonian_walk_of_range_eq_compl`: a graph embedded onto all
  but one vertex of a nontrivial Hamiltonian graph has a Hamiltonian path.
* `SimpleGraph.Iso.isHamiltonian_iff`: isomorphic graphs are Hamiltonian together.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v : V}

namespace Walk

omit [Fintype V] in
/-- Deleting the final vertex `v` of a Hamiltonian path with at least one edge leaves a
Hamiltonian path in the induced graph on the other vertices, with the same starting vertex. -/
theorem IsHamiltonian.exists_isHamiltonian_walk_induce_ne
    {p : G.Walk u v} (hp : p.IsHamiltonian) (hn : ¬p.Nil) :
    ∃ (a b : {w : V // w ≠ v}) (q : (G.induce {w | w ≠ v}).Walk a b),
      a.val = u ∧ q.IsHamiltonian := by
  classical
  have hs : p.dropLast.support ++ [v] = p.support :=
    Walk.support_dropLast_concat hn
  have hnd : v ∉ p.dropLast.support ∧ p.dropLast.support.Nodup := by
    have ht : p.support.Nodup := hp.isPath.support_nodup
    rwa [← hs, ← List.concat_eq_append, List.nodup_concat] at ht
  have hmem : ∀ w ∈ p.dropLast.support, w ∈ {w | w ≠ v} :=
    fun w hw he ↦ hnd.1 (he ▸ hw)
  let q := p.dropLast.induce {w | w ≠ v} hmem
  have hpath : q.IsPath := by
    simpa only [q, Walk.isPath_def, Walk.support_induce, List.nodup_attachWith] using hnd.2
  refine ⟨_, _, q, rfl, hpath.isHamiltonian_iff.2 fun w ↦ ?_⟩
  have hw : w.val ∈ p.support := hp.mem_support w.val
  rw [← hs, List.mem_append] at hw
  have hwne : w.val ≠ v := w.property
  simpa only [q, Walk.support_induce, List.mem_attachWith] using
    hw.resolve_right (hwne ∘ List.mem_singleton.mp)

omit [Fintype V] in
/-- Removing the base vertex `v` of a Hamiltonian cycle gives a Hamiltonian path in the
induced graph on the remaining vertices. -/
theorem IsHamiltonianCycle.exists_isHamiltonian_walk_induce_ne
    {p : G.Walk v v} (hp : p.IsHamiltonianCycle) :
    ∃ (a b : {w : V // w ≠ v}) (q : (G.induce {w | w ≠ v}).Walk a b), q.IsHamiltonian := by
  have htail : ¬p.tail.Nil := by
    rw [← Walk.length_eq_zero_iff, Walk.length_tail]
    have hlen : 3 ≤ p.length := hp.three_le_length
    omega
  obtain ⟨a, b, q, _, hq⟩ := hp.isHamiltonian_tail.exists_isHamiltonian_walk_induce_ne htail
  exact ⟨a, b, q, hq⟩

end Walk

omit [Fintype V] in
/-- A graph embedded onto all but one vertex of a nontrivial Hamiltonian graph has a Hamiltonian
path, obtained by deleting the omitted vertex from a Hamiltonian cycle. -/
theorem Embedding.exists_isHamiltonian_walk_of_range_eq_compl
    {W : Type*} [Fintype W] [DecidableEq W] [Nontrivial W] {H : SimpleGraph W}
    (f : G ↪g H) {v : W} (hf : Set.range f = {v}ᶜ) (hH : H.IsHamiltonian) :
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  classical
  let e : G ≃g H.induce {v}ᶜ := by
    rw [← hf]
    exact f.isoInduceRange
  obtain ⟨p, hp⟩ := hH.exists_isHamiltonianCycle v
  obtain ⟨a, b, q, hq⟩ := hp.exists_isHamiltonian_walk_induce_ne
  exact ⟨e.symm a, e.symm b, q.map e.symm.toHom, hq.map e.symm.bijective⟩

/-- Isomorphic graphs are Hamiltonian together. -/
theorem Iso.isHamiltonian_iff {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (e : G ≃g H) : G.IsHamiltonian ↔ H.IsHamiltonian := by
  have hcard := Fintype.card_congr e.toEquiv
  refine ⟨fun hG hW ↦ ?_, fun hH hV ↦ ?_⟩
  · obtain ⟨a, p, hp⟩ := hG (hcard ▸ hW)
    exact ⟨e a, p.map e.toHom, hp.map e.bijective⟩
  · obtain ⟨a, p, hp⟩ := hH (hcard ▸ hV)
    exact ⟨e.symm a, p.map e.symm.toHom, hp.map e.symm.bijective⟩

end SimpleGraph
