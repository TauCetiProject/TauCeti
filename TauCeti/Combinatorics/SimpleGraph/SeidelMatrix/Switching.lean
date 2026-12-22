/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.OddTriple
public import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.Basic

/-!
# Odd triples and Seidel switching

Two graphs on the same vertex type have the same odd triples exactly when one is a Seidel
switch of the other. At a fixed vertex, the pairs on which the graphs disagree determine a
switching set.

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
