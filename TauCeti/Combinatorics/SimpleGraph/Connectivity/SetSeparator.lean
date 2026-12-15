/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Separator

/-!
# Vertex separators of two sets of vertices

A set `S` of vertices of a simple graph `G` *separates* a set `A` from a set `B`
(`SimpleGraph.IsVertexSetSeparator G S A B`) when every walk of `G` from a vertex of `A` to a
vertex of `B` visits a vertex of `S`. The separator may meet `A` and `B`, and a vertex of `A ∩ B`
is joined to itself by the walk of length `0`, so it lies in every separator of `A` from `B`.
This is the set-to-set notion of `Graph.IsVertexSetSeparator` for simple graphs; the separator
`SimpleGraph.IsSeparator` of two vertices additionally avoids them.

Separation of sets of variables is what the global Markov property of an undirected graphical
model reads as conditional independence. Besides the basic monotonicity and symmetry, this file
proves the two graph-theoretic facts that comparing the Markov properties uses: the neighbours of
a vertex separate it from every vertex other than itself and its neighbours, and, if `S`
separates `A` from `B`, then every vertex `c` is separated from `B` by `S ∪ A` or from `A` by
`S ∪ B`.

## Main definitions

* `SimpleGraph.IsVertexSetSeparator G S A B`: `S` separates `A` from `B` in `G`.

## Main statements

* `SimpleGraph.isVertexSetSeparator_iff_not_reachable`: `S` separates `A` from `B` exactly when
  no vertex of `B` outside `S` is reachable from a vertex of `A` outside `S` in the subgraph
  induced on the complement of `S`.
* `SimpleGraph.isSeparator_iff_isVertexSetSeparator`: a separator of two vertices is a separator
  of their singletons that avoids both.
* `SimpleGraph.IsVertexSetSeparator.inter_subset`: a separator of `A` from `B` contains `A ∩ B`.
* `SimpleGraph.isVertexSetSeparator_neighborSet`: the neighbours of `v` separate `v` from the
  vertices other than `v` and its neighbours.
* `SimpleGraph.IsVertexSetSeparator.union_left_or_union_right`: if `S` separates `A` from `B`,
  then `S ∪ A` separates `{c}` from `B` or `S ∪ B` separates `{c}` from `A`.
* `SimpleGraph.IsVertexSetSeparator.eq_add_two_and_mem_of_cycleGraph_four`: in the four-cycle,
  if `S` separates `A` from `B`, then two vertices `a ∈ A` and `b ∈ B` outside `S` are opposite,
  `b = a + 2`, and the two other vertices `a + 1` and `a + 3` lie in `S`.

## References

* R. Evans, *Graphical Models*, lecture notes, University of Oxford, Michaelmas 2018, version of
  January 17, 2019: Definition 4.3.
* S. L. Lauritzen, *Graphical Models*, Oxford University Press, 1996, §3.2.1.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {S T A A' B B' : Set V} {a b c v : V}

/-- A set `S` of vertices *separates* `A` from `B` in `G` when every walk of `G` from a vertex of
`A` to a vertex of `B` visits a vertex of `S`. The separator may meet `A` and `B`. -/
def IsVertexSetSeparator (G : SimpleGraph V) (S A B : Set V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, ∃ v ∈ p.support, v ∈ S

theorem isVertexSetSeparator_def : G.IsVertexSetSeparator S A B ↔
    ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, ∃ v ∈ p.support, v ∈ S :=
  Iff.rfl

/-- A separator of `A` from `B` meets every walk from a vertex of `A` to a vertex of `B`. -/
theorem IsVertexSetSeparator.exists_mem_support (h : G.IsVertexSetSeparator S A B) (ha : a ∈ A)
    (hb : b ∈ B) (p : G.Walk a b) : ∃ v ∈ p.support, v ∈ S :=
  h a ha b hb p

/-- `S` separates `A` from `B` exactly when, in the subgraph induced on the complement of `S`, no
vertex of `B` is reachable from a vertex of `A`. -/
theorem isVertexSetSeparator_iff_not_reachable : G.IsVertexSetSeparator S A B ↔
    ∀ a ∈ A, ∀ b ∈ B, ∀ (ha : a ∈ Sᶜ) (hb : b ∈ Sᶜ), ¬(G.induce Sᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  refine forall₄_congr fun a _ b _ => ⟨fun h ha hb hr => ?_, fun h p => ?_⟩
  · obtain ⟨p, hp⟩ := reachable_induce_iff.1 hr
    obtain ⟨v, hv, hvS⟩ := h p
    exact hp v hv hvS
  · by_contra! hp
    exact h (hp a p.start_mem_support) (hp b p.end_mem_support) (reachable_induce_iff.2 ⟨p, hp⟩)

/-- A set separates two vertices exactly when it avoids both and separates their singletons. -/
theorem isSeparator_iff_isVertexSetSeparator :
    G.IsSeparator a b S ↔ a ∉ S ∧ b ∉ S ∧ G.IsVertexSetSeparator S {a} {b} := by
  simp [isSeparator_iff, isVertexSetSeparator_def]

/-- A separator of two vertices separates their singletons. -/
theorem IsSeparator.isVertexSetSeparator (h : G.IsSeparator a b S) :
    G.IsVertexSetSeparator S {a} {b} :=
  (isSeparator_iff_isVertexSetSeparator.1 h).2.2

/-- Separation is symmetric in the two separated sets. -/
theorem IsVertexSetSeparator.symm (h : G.IsVertexSetSeparator S A B) :
    G.IsVertexSetSeparator S B A := fun b hb a ha p => by
  simpa using h a ha b hb p.reverse

theorem isVertexSetSeparator_comm : G.IsVertexSetSeparator S A B ↔ G.IsVertexSetSeparator S B A :=
  ⟨.symm, .symm⟩

/-- A set containing a separator of `A` from `B` separates `A` from `B`. -/
theorem IsVertexSetSeparator.mono (h : G.IsVertexSetSeparator S A B) (hST : S ⊆ T) :
    G.IsVertexSetSeparator T A B := fun a ha b hb p =>
  let ⟨v, hv, hvS⟩ := h a ha b hb p
  ⟨v, hv, hST hvS⟩

/-- A separator of `A` from `B` separates every subset of `A` from every subset of `B`. -/
theorem IsVertexSetSeparator.anti (h : G.IsVertexSetSeparator S A B) (hA : A' ⊆ A)
    (hB : B' ⊆ B) : G.IsVertexSetSeparator S A' B' := fun a ha b hb =>
  h a (hA ha) b (hB hb)

/-- A set separates `A ∪ A'` from `B` exactly when it separates both `A` and `A'` from `B`. -/
@[simp]
theorem isVertexSetSeparator_union_left_iff : G.IsVertexSetSeparator S (A ∪ A') B ↔
    G.IsVertexSetSeparator S A B ∧ G.IsVertexSetSeparator S A' B := by
  simp only [isVertexSetSeparator_def, Set.forall_mem_union]

/-- A set separates `A` from `B ∪ B'` exactly when it separates `A` from both `B` and `B'`. -/
@[simp]
theorem isVertexSetSeparator_union_right_iff : G.IsVertexSetSeparator S A (B ∪ B') ↔
    G.IsVertexSetSeparator S A B ∧ G.IsVertexSetSeparator S A B' := by
  simp only [isVertexSetSeparator_comm (A := A), isVertexSetSeparator_union_left_iff]

/-- A separator of `A` from `B` contains every common vertex of `A` and `B`, which is joined to
itself by the walk of length `0`. -/
theorem IsVertexSetSeparator.inter_subset (h : G.IsVertexSetSeparator S A B) : A ∩ B ⊆ S :=
  fun v hv => by simpa using h v hv.1 v hv.2 .nil

/-- A separator of `A` from `B` that is disjoint from `A` makes `A` and `B` disjoint. -/
theorem IsVertexSetSeparator.disjoint_of_disjoint_left (h : G.IsVertexSetSeparator S A B)
    (hA : Disjoint A S) : Disjoint A B :=
  Set.disjoint_left.2 fun _ ha hb => Set.disjoint_left.1 hA ha (h.inter_subset ⟨ha, hb⟩)

/-- A set containing `A` separates `A` from every set. -/
theorem isVertexSetSeparator_of_subset_left (hA : A ⊆ S) : G.IsVertexSetSeparator S A B :=
  fun a ha _ _ p => ⟨a, p.start_mem_support, hA ha⟩

/-- A set containing `B` separates every set from `B`. -/
theorem isVertexSetSeparator_of_subset_right (hB : B ⊆ S) : G.IsVertexSetSeparator S A B :=
  (isVertexSetSeparator_of_subset_left hB).symm

@[simp]
theorem isVertexSetSeparator_empty_left : G.IsVertexSetSeparator S ∅ B :=
  isVertexSetSeparator_of_subset_left (Set.empty_subset S)

@[simp]
theorem isVertexSetSeparator_empty_right : G.IsVertexSetSeparator S A ∅ :=
  isVertexSetSeparator_of_subset_right (Set.empty_subset S)

/-- The empty set separates `A` from `B` exactly when no vertex of `B` is reachable from a vertex
of `A`. -/
theorem isVertexSetSeparator_empty_iff :
    G.IsVertexSetSeparator ∅ A B ↔ ∀ a ∈ A, ∀ b ∈ B, ¬G.Reachable a b := by
  simp [isVertexSetSeparator_def, Reachable, isEmpty_iff]

/-- A separator of `A` from `B` separates the parts of `A` and of `B` outside it. -/
theorem IsVertexSetSeparator.sdiff (h : G.IsVertexSetSeparator S A B) :
    G.IsVertexSetSeparator S (A \ S) (B \ S) :=
  h.anti Set.sdiff_subset Set.sdiff_subset

/-- A set separates `A` from `B` exactly when it separates the parts of `A` and of `B` outside
it. -/
@[simp]
theorem isVertexSetSeparator_sdiff_iff :
    G.IsVertexSetSeparator S (A \ S) (B \ S) ↔ G.IsVertexSetSeparator S A B := by
  refine ⟨fun h a ha b hb p => ?_, .sdiff⟩
  by_cases haS : a ∈ S
  · exact ⟨a, p.start_mem_support, haS⟩
  by_cases hbS : b ∈ S
  · exact ⟨b, p.end_mem_support, hbS⟩
  exact h a ⟨ha, haS⟩ b ⟨hb, hbS⟩ p

/-- The neighbours of `v` separate `v` from every vertex other than `v` and its neighbours: a walk
leaving `v` visits a neighbour of `v` first. -/
theorem isVertexSetSeparator_neighborSet (G : SimpleGraph V) (v : V) :
    G.IsVertexSetSeparator (G.neighborSet v) {v} (insert v (G.neighborSet v))ᶜ := by
  rintro a rfl b hb p
  cases p with
  | nil => simp at hb
  | cons h q => exact ⟨_, List.mem_cons_of_mem _ q.start_mem_support, h⟩

/-- If `S` separates `A` from `B`, then every vertex `c` is separated from `B` by `S ∪ A` or from
`A` by `S ∪ B`: otherwise walks from `c` to `B` avoiding `S ∪ A` and from `c` to `A` avoiding
`S ∪ B` would combine to a walk from `A` to `B` avoiding `S`. -/
theorem IsVertexSetSeparator.union_left_or_union_right (h : G.IsVertexSetSeparator S A B)
    (c : V) : G.IsVertexSetSeparator (S ∪ A) {c} B ∨ G.IsVertexSetSeparator (S ∪ B) {c} A := by
  by_contra! hc
  obtain ⟨hB, hA⟩ := hc
  simp only [isVertexSetSeparator_def, Set.mem_singleton_iff, forall_eq] at hA hB
  push Not at hA hB
  obtain ⟨b, hb, q, hq⟩ := hB
  obtain ⟨a, ha, r, hr⟩ := hA
  obtain ⟨v, hv, hvS⟩ := h a ha b hb (r.reverse.append q)
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv
  rcases hv with hv | hv
  · exact hr v hv (.inl hvS)
  · exact hq v hv (.inl hvS)

/-- In the four-cycle, if `S` separates `A` from `B`, then a vertex `a ∈ A` and a vertex `b ∈ B`
outside `S` are opposite, `b = a + 2`, and the two other vertices `a + 1` and `a + 3` lie in
`S`. -/
theorem IsVertexSetSeparator.eq_add_two_and_mem_of_cycleGraph_four {S A B : Set (Fin 4)}
    {a b : Fin 4} (h : (cycleGraph 4).IsVertexSetSeparator S A B) (ha : a ∈ A) (hb : b ∈ B)
    (haS : a ∉ S) (hbS : b ∉ S) : b = a + 2 ∧ a + 1 ∈ S ∧ a + 3 ∈ S := by
  have hab : a ≠ b := by
    rintro rfl
    exact haS (h.inter_subset ⟨ha, hb⟩)
  -- The walk `a - b` along an edge avoids `S`.
  have hadj : ¬(cycleGraph 4).Adj a b := fun hadj => by
    obtain ⟨v, hv, hvS⟩ := h.exists_mem_support ha hb (.cons hadj .nil)
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | rfl
    exacts [haS hvS, hbS hvS]
  -- The middle vertex of a walk `a - c - b` lies in `S`.
  have hmid : ∀ c, (cycleGraph 4).Adj a c → (cycleGraph 4).Adj c b → c ∈ S := fun c hac hcb => by
    obtain ⟨v, hv, hvS⟩ := h.exists_mem_support ha hb (.cons hac (.cons hcb .nil))
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | rfl | rfl
    exacts [(haS hvS).elim, hvS, (hbS hvS).elim]
  -- Two distinct vertices that are not adjacent are opposite.
  obtain rfl : b = a + 2 := (by decide : ∀ a b : Fin 4, a ≠ b → ¬(cycleGraph 4).Adj a b →
    b = a + 2) a b hab hadj
  obtain ⟨h1, h2, h3, h4⟩ := (by decide : ∀ a : Fin 4, (cycleGraph 4).Adj a (a + 1) ∧
    (cycleGraph 4).Adj (a + 1) (a + 2) ∧ (cycleGraph 4).Adj a (a + 3) ∧
    (cycleGraph 4).Adj (a + 3) (a + 2)) a
  exact ⟨rfl, hmid _ h1 h2, hmid _ h3 h4⟩

end SimpleGraph
