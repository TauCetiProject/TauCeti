/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Kneser
public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Basic
public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Toughness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Hamiltonian vertex deletions and toughness of the Petersen graph

Deleting any vertex of the Petersen graph leaves a Hamiltonian graph. The graph itself has a
Hamiltonian path starting at any prescribed vertex. It is also 1-tough: deleting any nonempty
vertex set leaves at most as many components as deleted vertices.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, North-Holland, 1976,
  Theorem 4.2 and Exercise 4.2.12.
-/

public section

namespace TauCeti

open SimpleGraph

private theorem isHamiltonian_petersenGraph_induce_ne_zero_one :
    (petersenGraph.induce {w | w ≠ ⟨{0, 1}, by decide⟩}).IsHamiltonian := by
  -- List the remaining vertices in cyclic order; disjoint pairs are adjacent.
  let f : Fin 9 → {w : {s : Finset (Fin 5) | s.card = 2} // w ≠ ⟨{0, 1}, by decide⟩} :=
    fun i ↦ ⟨(![⟨{0, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{2, 4}, by decide⟩,
      ⟨{0, 3}, by decide⟩, ⟨{1, 4}, by decide⟩, ⟨{2, 3}, by decide⟩,
      ⟨{0, 4}, by decide⟩, ⟨{1, 2}, by decide⟩, ⟨{3, 4}, by decide⟩] :
      Fin 9 → {s : Finset (Fin 5) | s.card = 2}) i,
      by fin_cases i <;> decide⟩
  have hf : Function.Bijective f := by decide
  have hadj : cycleGraph 9 ≤ (petersenGraph.induce {w | w ≠ ⟨{0, 1}, by decide⟩}).comap f := by
    rw [le_iff_adj]
    decide
  let e := Equiv.ofBijective f hf
  exact (Iso.comap e _).isHamiltonian_iff.mp
    ((isHamiltonian_cycleGraph (by decide : 3 ≤ 9)).mono hadj)

/-- Deleting any vertex of the Petersen graph leaves a Hamiltonian graph
(Bondy–Murty, Exercise 4.2.12). -/
theorem isHamiltonian_petersenGraph_induce_ne
    (v : {s : Finset (Fin 5) | s.card = 2}) :
    (petersenGraph.induce {w | w ≠ v}).IsHamiltonian := by
  obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.mp (isVertexTransitive_kneserGraph (Fin 5) 2)
    ⟨{0, 1}, by decide⟩ v
  have hbij := (Set.bijOn_singleton.mpr hφ).compl φ.bijective
  exact (φ.induce hbij).isHamiltonian_iff.mp
    isHamiltonian_petersenGraph_induce_ne_zero_one

/-- The Petersen graph has a Hamiltonian path starting at any prescribed vertex. -/
theorem exists_isHamiltonian_walk_petersenGraph
    (v : {s : Finset (Fin 5) | s.card = 2}) :
    ∃ w, ∃ p : petersenGraph.Walk v w, p.IsHamiltonian := by
  have : Nontrivial {w : {s : Finset (Fin 5) | s.card = 2} // w ≠ v} :=
    Fintype.one_lt_card_iff_nontrivial.mp (by
      simp [Fintype.card_subtype_compl, petersenGraph_card.1])
  obtain ⟨w, hw⟩ := (petersenGraph.degree_pos_iff_exists_adj v).mp (by
    rw [petersenGraph_card.2.1 v]
    decide)
  obtain ⟨c, hc⟩ := (isHamiltonian_petersenGraph_induce_ne v).exists_isHamiltonianCycle
    ⟨w, hw.ne.symm⟩
  let e := Embedding.induce (G := petersenGraph) {w | w ≠ v}
  let p := c.dropLast.map e.toHom
  have hw' : petersenGraph.Adj v (e.toHom ⟨w, hw.ne.symm⟩) := by
    simpa only [e, Embedding.coe_toHom, Embedding.comap_apply,
      Function.Embedding.subtype_apply] using hw
  have hp := hc.isHamiltonian_dropLast
  refine ⟨_, p.cons hw', ?_⟩
  refine ((hp.isPath.map (f := e.toHom) e.injective).cons ?_).isHamiltonian_of_mem ?_
  · simp only [Walk.support_map, List.mem_map]
    rintro ⟨x, _, hx⟩
    exact x.property hx
  · intro x
    by_cases hx : x = v
    · subst x
      exact Walk.start_mem_support _
    · simp only [Walk.support_cons, Walk.support_map, List.mem_cons, List.mem_map]
      exact Or.inr ⟨⟨x, hx⟩, hp.mem_support _, rfl⟩

/-- The Petersen graph is 1-tough: deleting a nonempty vertex set leaves at most as many
components as deleted vertices. -/
theorem card_connectedComponent_petersenGraph_induce_compl_le
    {S : Finset {s : Finset (Fin 5) | s.card = 2}} (hS : S.Nonempty) :
    Nat.card (petersenGraph.induce ((S : Set _)ᶜ)).ConnectedComponent ≤ S.card := by
  obtain ⟨v, hv⟩ := hS
  exact card_connectedComponent_induce_compl_le_of_isHamiltonian_induce_ne
    (isHamiltonian_petersenGraph_induce_ne v) hv

end TauCeti
