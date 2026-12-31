/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import TauCeti.Combinatorics.MultiDigraph.AdjMatrix
public import TauCeti.Combinatorics.MultiDigraph.Walk

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Strongly connected multidigraphs

The predicate `TauCeti.MultiDigraph.IsSStronglyConnected` says that every vertex is joined to every
vertex, itself included, by a walk with at least one edge. As in Mathlib's
`Quiver.IsSStronglyConnected`, the doubled `S` stands for this requirement, which
`Quiver.IsStronglyConnected` does not make. So a single vertex without a loop does not satisfy the
predicate, and in a multidigraph that does, every vertex is the source of an edge
(`TauCeti.MultiDigraph.IsSStronglyConnected.surjective_src`).

This is the convention for which strong connectivity is the irreducibility of the matrices of the
multidigraph: a matrix with nonnegative entries, whose `(u, v)` entry is positive exactly when some
edge runs from `u` to `v`, is irreducible exactly when the multidigraph is strongly connected in
this sense (`TauCeti.MultiDigraph.isIrreducible_iff_isSStronglyConnected`). The matrix of edge
counts (`TauCeti.MultiDigraph.isIrreducible_adjMatrix_iff`) and matrices of sums of positive weights
of the edges are of this kind.

If the vertices are partially ordered, there is more than one of them and no edge descends, then the
multidigraph is not strongly connected
(`TauCeti.MultiDigraph.not_isSStronglyConnected_of_src_le_tgt`).
-/

public section

namespace TauCeti.MultiDigraph

variable {V E : Type*} (G : MultiDigraph V E)

/-- Positive strong connectivity of a multidigraph: for all vertices `v` and `w`, equal or not, some
walk with at least one edge leads from `v` to `w`. -/
def IsSStronglyConnected : Prop :=
  ∀ v w, ∃ l, l ≠ [] ∧ G.IsWalk v w l

variable {G}

theorem isSStronglyConnected_iff :
    G.IsSStronglyConnected ↔ ∀ v w, ∃ l, l ≠ [] ∧ G.IsWalk v w l :=
  Iff.rfl

/-- If all vertices are joined by walks with at least one edge, then every vertex is the source of
an edge. -/
theorem IsSStronglyConnected.surjective_src (h : G.IsSStronglyConnected) :
    Function.Surjective G.src := fun v ↦ by
  obtain ⟨l, hl, hw⟩ := h v v
  obtain ⟨e, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  exact ⟨e, (isWalk_cons.1 hw).1⟩

/-- All vertices of a multidigraph are joined by walks with at least one edge exactly when every
vertex reaches every vertex, itself included, through a nonempty chain of vertices in which some
edge runs from each vertex to the next. -/
theorem isSStronglyConnected_iff_forall_transGen :
    G.IsSStronglyConnected ↔
      ∀ v w, Relation.TransGen (fun u v ↦ ∃ e, G.src e = u ∧ G.tgt e = v) v w := by
  refine forall₂_congr fun v w ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨l, hl, hw⟩
    induction hw with
    | nil => exact absurd rfl hl
    | @cons e w l hw ih =>
      rcases eq_or_ne l [] with rfl | hl
      · exact .single ⟨e, rfl, isWalk_nil.1 hw⟩
      · exact .head ⟨e, rfl, rfl⟩ (ih hl)
  · induction h with
    | single h =>
      obtain ⟨e, he⟩ := h
      exact ⟨[e], by simp [he]⟩
    | tail _ h ih =>
      obtain ⟨e, he⟩ := h
      obtain ⟨l, -, hw⟩ := ih
      exact ⟨l ++ [e], by simp, isWalk_append.2 ⟨_, hw, by simp [he]⟩⟩

/-- Let the vertices be partially ordered, with at least two of them, such that the source of every
edge is at most its target. Then the multidigraph is not strongly connected: not all vertices are
joined by walks with at least one edge. -/
theorem not_isSStronglyConnected_of_src_le_tgt [PartialOrder V] [Nontrivial V]
    (h : ∀ e, G.src e ≤ G.tgt e) : ¬ G.IsSStronglyConnected := fun hG ↦ by
  have hle (u v : V) : u ≤ v :=
    Relation.transGen_minimal (r' := (· ≤ ·)) (by rintro _ _ ⟨e, rfl, rfl⟩; exact h e) u v
      (isSStronglyConnected_iff_forall_transGen.1 hG u v)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact huv ((hle u v).antisymm (hle v u))

/-- Let `A` be a matrix with nonnegative entries whose `(u, v)` entry is positive exactly when some
edge of the multidigraph `G` runs from `u` to `v`. Then `A` is irreducible exactly when all vertices
of `G` are joined by walks with at least one edge. -/
theorem isIrreducible_iff_isSStronglyConnected {R : Type*} [Ring R] [LinearOrder R]
    {A : Matrix V V R} (hA : ∀ u v, 0 ≤ A u v)
    (h : ∀ u v, 0 < A u v ↔ ∃ e, G.src e = u ∧ G.tgt e = v) :
    A.IsIrreducible ↔ G.IsSStronglyConnected := by
  simp only [Matrix.isIrreducible_iff_forall_transGen hA, h,
    isSStronglyConnected_iff_forall_transGen]

/-- The adjacency matrix of a multidigraph is irreducible exactly when all vertices are joined by
walks with at least one edge. -/
theorem isIrreducible_adjMatrix_iff [Fintype E] [DecidableEq V] {R : Type*} [Ring R]
    [LinearOrder R] [AddLeftMono R] [ZeroLEOneClass R] [NeZero (1 : R)] :
    (G.adjMatrix R).IsIrreducible ↔ G.IsSStronglyConnected :=
  isIrreducible_iff_isSStronglyConnected G.adjMatrix_nonneg fun _ _ ↦ G.adjMatrix_pos_iff

end TauCeti.MultiDigraph
