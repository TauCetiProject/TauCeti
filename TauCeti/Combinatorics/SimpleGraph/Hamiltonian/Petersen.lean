/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Kneser
public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Hamiltonian vertex deletions of the Petersen graph

Deleting any vertex of the Petersen graph leaves a Hamiltonian graph. Thus the failure of
Hamiltonicity of the Petersen graph disappears after any single vertex deletion. The graph
itself has a Hamiltonian path starting at any prescribed vertex.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, North-Holland, 1976,
  Exercise 4.2.12.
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
  let l : List {s : Finset (Fin 5) | s.card = 2} :=
    [⟨{0, 1}, by decide⟩, ⟨{3, 4}, by decide⟩, ⟨{0, 2}, by decide⟩,
      ⟨{1, 3}, by decide⟩, ⟨{2, 4}, by decide⟩, ⟨{0, 3}, by decide⟩,
      ⟨{1, 4}, by decide⟩, ⟨{2, 3}, by decide⟩, ⟨{0, 4}, by decide⟩, ⟨{1, 2}, by decide⟩]
  have hchain : l.IsChain petersenGraph.Adj := by decide
  let p := Walk.ofSupport l (by decide) hchain
  have hp : p.IsHamiltonian := by
    simp only [Walk.IsHamiltonian, p, Walk.support_ofSupport]
    decide
  obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.mp (isVertexTransitive_kneserGraph (Fin 5) 2)
    (l.head (by decide)) v
  exact ⟨_, (p.map φ.toHom).copy hφ rfl, (hp.map φ.bijective).copy hφ rfl⟩

end TauCeti
