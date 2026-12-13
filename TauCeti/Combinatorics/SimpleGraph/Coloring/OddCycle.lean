/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Odd cycles and the graphs with `χ = Δ + 1`

The greedy bound `χ(G) ≤ Δ(G) + 1` is attained by complete graphs and by odd cycles, and Brooks'
theorem says that, for connected graphs, these are the only examples. This file defines odd
cycles and proves that both families attain the bound.

## Main definitions

* `SimpleGraph.IsOddCycle G`: `G` is isomorphic to `cycleGraph n` for some odd `n ≥ 3`.

## Main statements

* `SimpleGraph.maxDegree_cycleGraph`: the cycle on `n ≥ 3` vertices has maximum degree `2`.
* `SimpleGraph.IsOddCycle.chromaticNumber_eq`, `SimpleGraph.IsOddCycle.maxDegree_eq`: an odd
  cycle has chromatic number `3` and maximum degree `2`.
* `SimpleGraph.chromaticNumber_eq_maxDegree_add_one_of_eq_top_or_isOddCycle`: a nonempty finite
  graph that is complete or an odd cycle has `χ(G) = Δ(G) + 1`.

The last statement is the easy direction of the characterisation
`chromaticNumber_eq_maxDegree_add_one_iff` of the GraphColouring roadmap (§2.2); the other
direction is Brooks' theorem (§2.1). The triangle `cycleGraph 3` is both complete and an odd cycle.

See Bondy–Murty, *Graph Theory*, §8.2, p. 122, and Diestel, *Graph Theory*, p. 127.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph is an *odd cycle* when it is isomorphic to Mathlib's cycle graph on an odd number, at
least three, of vertices. -/
def IsOddCycle (G : SimpleGraph V) : Prop :=
  ∃ n, 3 ≤ n ∧ Odd n ∧ Nonempty (G ≃g cycleGraph n)

theorem isOddCycle_cycleGraph {n : ℕ} (h3 : 3 ≤ n) (hn : Odd n) : (cycleGraph n).IsOddCycle :=
  ⟨n, h3, hn, ⟨Iso.refl⟩⟩

/-- Being an odd cycle is invariant under graph isomorphism. -/
theorem Iso.isOddCycle_iff (e : G ≃g H) : G.IsOddCycle ↔ H.IsOddCycle :=
  ⟨fun ⟨n, h3, hn, ⟨f⟩⟩ ↦ ⟨n, h3, hn, ⟨f.comp e.symm⟩⟩,
    fun ⟨n, h3, hn, ⟨f⟩⟩ ↦ ⟨n, h3, hn, ⟨f.comp e⟩⟩⟩

/-- The cycle on at least three vertices is `2`-regular. -/
theorem isRegularOfDegree_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact fun _ ↦ cycleGraph_degree_three_le

/-- The cycle on at least three vertices has maximum degree `2`. -/
theorem maxDegree_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).maxDegree = 2 := by
  have : NeZero n := ⟨by omega⟩
  exact (isRegularOfDegree_cycleGraph hn).maxDegree_eq

namespace IsOddCycle

theorem connected (h : G.IsOddCycle) : G.Connected := by
  obtain ⟨n, h3, -, ⟨e⟩⟩ := h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  exact e.connected_iff.mpr connected_cycleGraph_add_one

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
  rfl

end IsOddCycle

/-- A nonempty finite complete graph attains the greedy bound: `χ(⊤) = Δ(⊤) + 1`. -/
theorem chromaticNumber_top_eq_maxDegree_add_one [Fintype V] [DecidableEq V] [Nonempty V] :
    (⊤ : SimpleGraph V).chromaticNumber = (⊤ : SimpleGraph V).maxDegree + 1 := by
  rw [chromaticNumber_top, maxDegree_top]
  norm_cast
  have := Fintype.card_pos (α := V)
  omega

/-- A nonempty finite graph that is complete or an odd cycle has `χ(G) = Δ(G) + 1`. This is the
easy direction of the characterisation of the graphs attaining the greedy bound; Brooks' theorem
is the other. -/
theorem chromaticNumber_eq_maxDegree_add_one_of_eq_top_or_isOddCycle [Fintype V] [Nonempty V]
    [DecidableRel G.Adj] (h : G = ⊤ ∨ G.IsOddCycle) : G.chromaticNumber = G.maxDegree + 1 := by
  obtain rfl | h := h
  · classical
    convert chromaticNumber_top_eq_maxDegree_add_one (V := V) using 3
    congr!
  · exact h.chromaticNumber_eq_maxDegree_add_one

end SimpleGraph
