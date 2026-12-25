/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Odd cycles and the graphs with `χ = Δ + 1`

The greedy bound `χ(G) ≤ Δ(G) + 1` is attained by complete graphs and by odd cycles, and Brooks'
theorem says that, for connected graphs, these are the only examples. This file defines odd
cycles, shows that they have odd order and proves that both families attain the bound.

## Main definitions

* `SimpleGraph.IsOddCycle G`: `G` is isomorphic to `cycleGraph n` for some odd `n ≥ 3`.

## Main statements

* `SimpleGraph.IsOddCycle.odd_natCard`: an odd cycle has an odd number of vertices.
* `SimpleGraph.IsOddCycle.chromaticNumber_eq`, `SimpleGraph.IsOddCycle.maxDegree_eq`: an odd
  cycle has chromatic number `3` and maximum degree `2`.
* `SimpleGraph.chromaticNumber_eq_maxDegree_add_one_of_eq_top_or_isOddCycle`: a nonempty finite
  graph that is complete or an odd cycle has `χ(G) = Δ(G) + 1`.

The last statement is the easy direction of the characterisation of the connected graphs with
`χ(G) = Δ(G) + 1`; the converse, for connected graphs, is Brooks' theorem. The triangle
`cycleGraph 3` is both complete and an odd cycle.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, 1976, §8.2, p. 122.
* R. Diestel, *Graph Theory*, 6th ed., 2025, §5.2 (Brooks' theorem).
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph is an *odd cycle* when it is isomorphic to Mathlib's cycle graph on an odd number, at
least three, of vertices. -/
def IsOddCycle (G : SimpleGraph V) : Prop :=
  ∃ n, 3 ≤ n ∧ Odd n ∧ Nonempty (G ≃g cycleGraph n)

/-- Unfolds `IsOddCycle`, so that files importing this one can recover the number of vertices and
the isomorphism to the cycle graph. -/
theorem isOddCycle_iff : G.IsOddCycle ↔ ∃ n, 3 ≤ n ∧ Odd n ∧ Nonempty (G ≃g cycleGraph n) :=
  Iff.rfl

/-- The cycle graph on an odd number, at least three, of vertices is an odd cycle. -/
theorem isOddCycle_cycleGraph {n : ℕ} (h3 : 3 ≤ n) (hn : Odd n) : (cycleGraph n).IsOddCycle :=
  ⟨n, h3, hn, ⟨Iso.refl⟩⟩

/-- Being an odd cycle is invariant under graph isomorphism. -/
theorem Iso.isOddCycle_iff (e : G ≃g H) : G.IsOddCycle ↔ H.IsOddCycle :=
  ⟨fun ⟨n, h3, hn, ⟨f⟩⟩ ↦ ⟨n, h3, hn, ⟨f.comp e.symm⟩⟩,
    fun ⟨n, h3, hn, ⟨f⟩⟩ ↦ ⟨n, h3, hn, ⟨f.comp e⟩⟩⟩

namespace IsOddCycle

/-- An odd cycle is connected. -/
theorem connected (h : G.IsOddCycle) : G.Connected := by
  obtain ⟨n, h3, -, ⟨e⟩⟩ := h
  have : NeZero n := ⟨by omega⟩
  exact e.connected_iff.mpr connected_cycleGraph

/-- An odd cycle has an odd number of vertices. -/
theorem odd_natCard (h : G.IsOddCycle) : Odd (Nat.card V) := by
  obtain ⟨n, _, hn, ⟨e⟩⟩ := isOddCycle_iff.mp h
  rwa [Nat.card_congr e.toEquiv, Nat.card_fin]

/-- An odd cycle has chromatic number `3`. -/
theorem chromaticNumber_eq (h : G.IsOddCycle) : G.chromaticNumber = 3 := by
  obtain ⟨n, h3, hn, ⟨e⟩⟩ := h
  rw [chromaticNumber_congr e, chromaticNumber_cycleGraph_of_odd n (by omega) hn]

/-- An odd cycle has maximum degree `2`. -/
theorem maxDegree_eq [Fintype V] [DecidableRel G.Adj] (h : G.IsOddCycle) : G.maxDegree = 2 := by
  obtain ⟨n, h3, -, ⟨e⟩⟩ := h
  rw [e.maxDegree_eq, maxDegree_cycleGraph h3]

/-- An odd cycle attains the greedy bound: `χ(G) = Δ(G) + 1`. -/
theorem chromaticNumber_eq_maxDegree_add_one [Fintype V] [DecidableRel G.Adj]
    (h : G.IsOddCycle) : G.chromaticNumber = G.maxDegree + 1 := by
  rw [h.chromaticNumber_eq, h.maxDegree_eq]
  norm_cast

end IsOddCycle

/-- A nonempty finite complete graph attains the greedy bound: `χ(⊤) = Δ(⊤) + 1`. This holds for
any decidability instance on the adjacency of `⊤`. -/
theorem chromaticNumber_top_eq_maxDegree_add_one [Fintype V] [Nonempty V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).chromaticNumber = (⊤ : SimpleGraph V).maxDegree + 1 := by
  classical
  obtain rfl : ‹DecidableRel (⊤ : SimpleGraph V).Adj› = Top.adjDecidable (V := V) :=
    Subsingleton.elim _ _
  rw [chromaticNumber_top, maxDegree_top]
  norm_cast
  have := Fintype.card_pos (α := V)
  omega

/-- A nonempty finite graph that is complete or an odd cycle has `χ(G) = Δ(G) + 1`. This is the
easy direction of the characterisation of the connected graphs attaining the greedy bound; Brooks'
theorem is the other. -/
theorem chromaticNumber_eq_maxDegree_add_one_of_eq_top_or_isOddCycle [Fintype V] [Nonempty V]
    [DecidableRel G.Adj] (h : G = ⊤ ∨ G.IsOddCycle) : G.chromaticNumber = G.maxDegree + 1 := by
  obtain rfl | h := h
  · exact chromaticNumber_top_eq_maxDegree_add_one
  · exact h.chromaticNumber_eq_maxDegree_add_one

end SimpleGraph
