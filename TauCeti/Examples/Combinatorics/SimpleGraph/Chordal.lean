/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Chordal.Elimination.Order

import Mathlib.Order.SuccPred.Int

/-!
# Examples of chordal graphs

This file exercises the theory of chordal graphs, simplicial vertices, minimal separators and
perfect elimination orderings on the standard small examples.

* *Complete graphs* are chordal, every vertex is simplicial, every ordering is a perfect elimination
  ordering, and no set separates two of their vertices.
* *Forests* are chordal, and their simplicial vertices are those with at most one neighbour. On the
  path `0 1 2` the simplicial vertices are `0` and `2`; the ordering `0, 1, 2` is a perfect
  elimination ordering and `1, 0, 2` is not.
* *Two isolated vertices* are separated by the empty set, a minimal separator and a clique.
* *The diamond*, the complete graph on `Fin 4` without the edge `03`, is chordal; its simplicial
  vertices are `0` and `3`, and `{1, 2}` is the only minimal separator of any pair of its vertices.
* *The cycle graphs* on at least four vertices are not chordal and have no perfect elimination
  ordering; in `cycleGraph 4` no vertex is simplicial, and `{1, 3}` is a minimal `0`–`2` separator
  that is not a clique.
* *The 4-cycle with a pendant vertex at each of its vertices*: `{1, 3}` is again a minimal `0`–`2`
  separator and not a clique, so by Dirac's separator theorem the graph is not chordal. Its subset
  `{1}` already separates the pendant vertex `5` from every other vertex: minimal separators are
  minimal for a fixed pair of vertices, not among all sets whose deletion disconnects the graph.
* *The two-way infinite path on `ℤ`* is chordal and not complete, and has no simplicial vertex, so
  Dirac's simplicial vertex theorem needs finiteness. The set `{1}` is its only minimal `0`–`2`
  separator; the set `{-1, 1}` of all neighbours of `0` also separates `0` from `2` but is not
  minimal.

## References

* L. Vandenberghe and M. S. Andersen, *Chordal Graphs and Semidefinite Optimization*, Foundations
  and Trends in Optimization 1 (4), 2014, Chapters 3 and 4.
-/

public section

open SimpleGraph

namespace TauCeti.ChordalExample

/-! ### Complete graphs -/

/-- A complete graph is chordal, each of its vertices is simplicial, and each ordering of its
vertices is a perfect elimination ordering. -/
example {V : Type*} {n : ℕ} (σ : V ≃ Fin n) (v : V) :
    (⊤ : SimpleGraph V).IsChordal ∧ (⊤ : SimpleGraph V).IsSimplicial v ∧
      (⊤ : SimpleGraph V).IsPerfectEliminationOrder σ :=
  ⟨isChordal_top, isSimplicial_top, isPerfectEliminationOrder_top σ⟩

/-- No set separates two vertices of a complete graph. -/
example {V : Type*} (a b : V) (S : Set V) : ¬(⊤ : SimpleGraph V).IsSeparator a b S :=
  fun h ↦ h.not_adj ((top_adj _ _).2 h.ne)

/-! ### Forests -/

/-- A forest is chordal, and its simplicial vertices are those with at most one neighbour. -/
example {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) (v : V) :
    G.IsChordal ∧ (G.IsSimplicial v ↔ (G.neighborSet v).Subsingleton) :=
  ⟨hG.isChordal, isSimplicial_iff_subsingleton_neighborSet hG.cliqueFree_three⟩

/-- Path graphs are chordal. -/
example (n : ℕ) : (pathGraph n).IsChordal :=
  (isAcyclic_pathGraph n).isChordal

/-- The simplicial vertices of the path `0 1 2` are its endpoints `0` and `2`. -/
example (v : Fin 3) : (pathGraph 3).IsSimplicial v ↔ v = 0 ∨ v = 2 := by
  revert v
  simp only [isSimplicial_iff, pathGraph_adj]
  decide

/-- On the path `0 1 2`, the ordering `0, 1, 2` is a perfect elimination ordering. -/
example : (pathGraph 3).IsPerfectEliminationOrder (Equiv.refl (Fin 3)) := by
  simp only [isPerfectEliminationOrder_iff, pathGraph_adj, Equiv.refl_apply]
  decide

/-- On the path `0 1 2`, the ordering `1, 0, 2` is not a perfect elimination ordering: the
neighbours `0` and `2` of `1` both come after it and are not adjacent. -/
example : ¬(pathGraph 3).IsPerfectEliminationOrder (Equiv.swap 0 1) := by
  simp only [isPerfectEliminationOrder_iff, pathGraph_adj]
  decide

/-! ### Two isolated vertices -/

/-- On two isolated vertices, the empty set is a minimal separator of the pair, and it is a
clique. -/
example : (⊥ : SimpleGraph (Fin 2)).IsMinimalSeparator 0 1 ∅ ∧
    (⊥ : SimpleGraph (Fin 2)).IsClique ∅ := by
  refine ⟨isMinimalSeparator_def.2 ⟨isSeparator_iff_exists_set.2 ?_, fun _ _ _ ↦ by simp⟩,
    Set.pairwise_empty _⟩
  exact ⟨id, id, {0}, rfl, by decide, by simp⟩

/-! ### The diamond -/

/-- The *diamond*: the complete graph on `Fin 4` without the edge `03`. -/
abbrev diamond : SimpleGraph (Fin 4) :=
  (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 3)}

/-- Two vertices of the diamond are adjacent when they are distinct and not `0` and `3`. -/
theorem diamond_adj {u v : Fin 4} :
    diamond.Adj u v ↔ u ≠ v ∧ ¬(u = 0 ∧ v = 3) ∧ ¬(u = 3 ∧ v = 0) := by
  simp [diamond, deleteEdges_adj]

/-- The ordering `0, 1, 2, 3` of the diamond is a perfect elimination ordering. -/
theorem isPerfectEliminationOrder_diamond :
    diamond.IsPerfectEliminationOrder (Equiv.refl (Fin 4)) := by
  simp only [isPerfectEliminationOrder_iff, diamond_adj, Equiv.refl_apply]
  decide

/-- The diamond is chordal. -/
example : diamond.IsChordal :=
  isPerfectEliminationOrder_diamond.isChordal

/-- The simplicial vertices of the diamond are `0` and `3`, which are not adjacent. -/
example (v : Fin 4) : (diamond.IsSimplicial v ↔ v = 0 ∨ v = 3) ∧ ¬diamond.Adj 0 3 := by
  refine ⟨?_, by simp⟩
  revert v
  simp only [isSimplicial_iff, diamond_adj]
  decide

/-- The only set separating `0` from `3` in the diamond is `{1, 2}`. -/
theorem diamond_isSeparator_zero_three_iff {S : Set (Fin 4)} :
    diamond.IsSeparator 0 3 S ↔ S = {1, 2} := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- the walks `0 1 3` and `0 2 3` each meet `S` in their middle vertex
    have h0 := h.left_notMem
    have h3 := h.right_notMem
    have hmid (x : Fin 4) (hx : x = 1 ∨ x = 2) : x ∈ S := by
      obtain ⟨v, hv, hvS⟩ := h.exists_mem_support
        (.cons (v := x) (diamond_adj.2 (by rcases hx with rfl | rfl <;> decide))
          (.cons (diamond_adj.2 (by rcases hx with rfl | rfl <;> decide)) .nil))
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      rcases hv with rfl | rfl | rfl
      exacts [absurd hvS h0, hvS, absurd hvS h3]
    ext x
    have := hmid 1 (.inl rfl)
    have := hmid 2 (.inr rfl)
    fin_cases x <;> simp_all
  · rintro rfl
    refine isSeparator_iff_exists_set.2 ⟨by decide, by decide, {0}, rfl, by decide, ?_⟩
    rintro u w rfl huw hw
    simp only [diamond_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at huw hw ⊢
    revert w
    decide

/-- In the diamond, `{1, 2}` is the only minimal separator of any pair of vertices, and it is a
clique. -/
example {a b : Fin 4} {S : Set (Fin 4)} :
    diamond.IsMinimalSeparator a b S ↔ ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ S = {1, 2} := by
  have h03 : diamond.IsMinimalSeparator 0 3 S ↔ S = {1, 2} := by
    refine ⟨fun h ↦ diamond_isSeparator_zero_three_iff.1 h.isSeparator, ?_⟩
    rintro rfl
    refine isMinimalSeparator_def.2 ⟨diamond_isSeparator_zero_three_iff.2 rfl, fun T hT _ ↦ ?_⟩
    rw [diamond_isSeparator_zero_three_iff.1 hT]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have key : ∀ a b : Fin 4, a ≠ b → ¬(a ≠ b ∧ ¬(a = 0 ∧ b = 3) ∧ ¬(a = 3 ∧ b = 0)) →
        (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) := by
      decide
    have hab := key a b h.isSeparator.ne (diamond_adj.not.1 h.isSeparator.not_adj)
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.inl ⟨rfl, rfl⟩, h03.1 h⟩
    · exact ⟨.inr ⟨rfl, rfl⟩, h03.1 h.symm⟩
  · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hS⟩
    exacts [h03.2 hS, (h03.2 hS).symm]

/-- The minimal separator `{1, 2}` of the diamond is a clique. -/
example : diamond.IsClique {1, 2} := by
  simp [isClique_insert]

/-! ### Cycle graphs -/

/-- A cycle graph on at least four vertices has no perfect elimination ordering. -/
example {n m : ℕ} (hn : 4 ≤ n) (σ : Fin n ≃ Fin m) :
    ¬(cycleGraph n).IsPerfectEliminationOrder σ :=
  fun hσ ↦ not_isChordal_cycleGraph hn hσ.isChordal

/-- No vertex of `cycleGraph 4` is simplicial: each has two nonadjacent neighbours. -/
example (v : Fin 4) : ¬(cycleGraph 4).IsSimplicial v := by
  revert v
  simp only [isSimplicial_iff, cycleGraph_adj]
  decide

/-- In `cycleGraph 4`, `{1, 3}` is a minimal `0`–`2` separator that is not a clique. -/
example : (cycleGraph 4).IsMinimalSeparator 0 2 {1, 3} ∧ ¬(cycleGraph 4).IsClique {1, 3} := by
  refine ⟨isMinimalSeparator_iff.2 ⟨isSeparator_iff_exists_set.2
    ⟨by decide, by decide, {0}, rfl, by decide, ?_⟩, ?_⟩, ?_⟩
  · rintro u w rfl huw hw
    simp only [cycleGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at huw hw ⊢
    revert w
    decide
  · -- deleting `x` from `{1, 3}` reopens the walk `0 x 2`
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro x hx h
    obtain ⟨v, hv, hvS⟩ := h.exists_mem_support
      (.cons (v := x) (cycleGraph_adj.2 (by rcases hx with rfl | rfl <;> decide))
        (.cons (cycleGraph_adj.2 (by rcases hx with rfl | rfl <;> decide)) .nil))
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> simp at hvS
  · simp [isClique_insert, cycleGraph_adj]

/-! ### The 4-cycle with pendant vertices -/

/-- The 4-cycle `0 1 2 3` with a pendant vertex `v + 4` attached to each vertex `v` of the
cycle. -/
abbrev pendantCycle : SimpleGraph (Fin 8) :=
  fromRel fun u v ↦ (u.val < 4 ∧ v.val = (u.val + 1) % 4) ∨ v.val = u.val + 4

/-- Adjacency in the 4-cycle with pendant vertices, unfolded from `SimpleGraph.fromRel`. -/
theorem pendantCycle_adj {u v : Fin 8} :
    pendantCycle.Adj u v ↔ u ≠ v ∧ (((u.val < 4 ∧ v.val = (u.val + 1) % 4) ∨ v.val = u.val + 4) ∨
      ((v.val < 4 ∧ u.val = (v.val + 1) % 4) ∨ u.val = v.val + 4)) :=
  fromRel_adj ..

/-- In the 4-cycle with pendant vertices, `{1, 3}` is a minimal `0`–`2` separator that is not a
clique. -/
theorem pendantCycle_isMinimalSeparator :
    pendantCycle.IsMinimalSeparator 0 2 {1, 3} ∧ ¬pendantCycle.IsClique {1, 3} := by
  refine ⟨isMinimalSeparator_iff.2 ⟨isSeparator_iff_exists_set.2
    ⟨by decide, by decide, {0, 4}, by simp, by decide, ?_⟩, ?_⟩, ?_⟩
  · intro u w hu huw hw
    simp only [pendantCycle_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hu huw hw ⊢
    revert u w
    decide
  · -- deleting `x` from `{1, 3}` reopens the walk `0 x 2`
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro x hx h
    obtain ⟨v, hv, hvS⟩ := h.exists_mem_support
      (.cons (v := x) (pendantCycle_adj.2 (by rcases hx with rfl | rfl <;> decide))
        (.cons (pendantCycle_adj.2 (by rcases hx with rfl | rfl <;> decide)) .nil))
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> simp at hvS
  · simp [isClique_insert]

/-- By Dirac's separator theorem, the 4-cycle with pendant vertices is not chordal. -/
example : ¬pendantCycle.IsChordal := fun h ↦
  pendantCycle_isMinimalSeparator.2
    (isChordal_iff_forall_isMinimalSeparator_isClique.1 h _ _ _ pendantCycle_isMinimalSeparator.1)

/-- In the 4-cycle with pendant vertices, the single vertex `1`, a proper subset of the minimal
`0`–`2` separator `{1, 3}`, separates its pendant vertex `5` from every other vertex. -/
example (b : Fin 8) (hb : b ≠ 1) (hb' : b ≠ 5) : pendantCycle.IsSeparator 5 b {1} := by
  refine isSeparator_iff_exists_set.2 ⟨by decide, by simpa using hb, {5}, rfl, by simpa using hb',
    ?_⟩
  rintro u w rfl huw hw
  simp only [pendantCycle_adj, Set.mem_singleton_iff] at huw hw ⊢
  revert w
  decide

/-! ### The two-way infinite path on `ℤ` -/

/-- Two integers are adjacent on the path on `ℤ` when they differ by one. -/
theorem hasse_int_adj {u v : ℤ} : (hasse ℤ).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  simp [hasse_adj, Order.covBy_iff_add_one_eq, eq_comm]

/-- The two-way infinite path on `ℤ` is chordal, is not complete, and has no simplicial vertex:
the conclusion of Dirac's simplicial vertex theorem fails without finiteness. -/
example : (hasse ℤ).IsChordal ∧ hasse ℤ ≠ ⊤ ∧ ∀ v, ¬(hasse ℤ).IsSimplicial v := by
  refine ⟨(isAcyclic_hasse_of_linearOrder ℤ).isChordal, fun h ↦ ?_, fun v hv ↦ ?_⟩
  · have h02 : (hasse ℤ).Adj 0 2 := h ▸ (top_adj _ _).2 (by decide)
    have := hasse_int_adj.1 h02
    lia
  · have := (isSimplicial_iff_subsingleton_neighborSet cliqueFree_hasse_three).1 hv
      (x := v + 1) (by simp) (y := v - 1) (by simp)
    lia

/-- Every set separating `0` from `2` in the path on `ℤ` contains `1`. -/
theorem hasse_int_one_mem_of_isSeparator {S : Set ℤ} (h : (hasse ℤ).IsSeparator 0 2 S) : 1 ∈ S := by
  obtain ⟨v, hv, hvS⟩ := h.exists_mem_support
    (.cons (v := 1) (hasse_int_adj.2 (by lia)) (.cons (hasse_int_adj.2 (by lia)) .nil))
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hv
  rcases hv with rfl | rfl | rfl
  exacts [absurd hvS h.left_notMem, hvS, absurd hvS h.right_notMem]

/-- The set `{1}` separates `0` from `2` in the path on `ℤ`. -/
theorem hasse_int_isSeparator_singleton : (hasse ℤ).IsSeparator 0 2 {1} :=
  isSeparator_iff_exists_set.2 ⟨by simp, by simp, Set.Iio 1, by simp, by simp,
    fun u w hu huw hw ↦ by
      simp only [Set.mem_Iio, Set.mem_singleton_iff, hasse_int_adj] at hu huw hw ⊢
      lia⟩

/-- The only minimal `0`–`2` separator of the path on `ℤ` is `{1}`. -/
example {S : Set ℤ} : (hasse ℤ).IsMinimalSeparator 0 2 S ↔ S = {1} := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 := hasse_int_one_mem_of_isSeparator h.isSeparator
    exact (isMinimalSeparator_def.1 h |>.2 hasse_int_isSeparator_singleton
      (Set.singleton_subset_iff.2 h1)).antisymm (Set.singleton_subset_iff.2 h1)
  · rintro rfl
    exact isMinimalSeparator_def.2 ⟨hasse_int_isSeparator_singleton, fun T hT _ ↦
      Set.singleton_subset_iff.2 (hasse_int_one_mem_of_isSeparator hT)⟩

/-- The set `{-1, 1}` of all neighbours of `0` separates `0` from `2` in the path on `ℤ`, but it is
not a minimal separator. -/
example : (hasse ℤ).IsSeparator 0 2 {-1, 1} ∧ ¬(hasse ℤ).IsMinimalSeparator 0 2 {-1, 1} := by
  refine ⟨hasse_int_isSeparator_singleton.mono (by simp) (by simp) (by simp), fun h ↦ ?_⟩
  have := (isMinimalSeparator_def.1 h).2 hasse_int_isSeparator_singleton (by simp)
    (Set.mem_insert (-1) {1})
  simp at this

end TauCeti.ChordalExample
