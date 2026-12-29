/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import TauCeti.Combinatorics.MultiDigraph.Walk

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Strongly connected multidigraphs

A multidigraph is strongly connected when every vertex is joined to every vertex, itself included,
by a walk with at least one edge. So a single vertex without a loop is not strongly connected, and
in a strongly connected multidigraph every vertex is the source of an edge
(`TauCeti.MultiDigraph.IsStronglyConnected.surjective_src`).

This is the convention for which strong connectivity is the irreducibility of the matrices of the
multidigraph: a matrix with nonnegative entries, whose `(u, v)` entry is positive exactly when some
edge runs from `u` to `v`, is irreducible exactly when the multidigraph is strongly connected
(`TauCeti.MultiDigraph.isIrreducible_iff_isStronglyConnected`). Matrices of edge counts and matrices
of sums of positive weights of the edges are of this kind.
-/

public section

namespace TauCeti.MultiDigraph

variable {V E : Type*} (G : MultiDigraph V E)

/-- A multidigraph is strongly connected if for all vertices `v` and `w`, equal or not, some walk
with at least one edge leads from `v` to `w`. -/
def IsStronglyConnected : Prop :=
  ∀ v w, ∃ l, l ≠ [] ∧ G.IsWalk v w l

variable {G}

theorem isStronglyConnected_iff :
    G.IsStronglyConnected ↔ ∀ v w, ∃ l, l ≠ [] ∧ G.IsWalk v w l :=
  Iff.rfl

/-- In a strongly connected multidigraph every vertex is the source of an edge. -/
theorem IsStronglyConnected.surjective_src (h : G.IsStronglyConnected) :
    Function.Surjective G.src := fun v ↦ by
  obtain ⟨l, hl, hw⟩ := h v v
  obtain ⟨e, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  exact ⟨e, (isWalk_cons.1 hw).1⟩

/-- A multidigraph is strongly connected exactly when every vertex reaches every vertex, itself
included, through a nonempty chain of vertices in which some edge runs from each vertex to the
next. -/
theorem isStronglyConnected_iff_forall_transGen :
    G.IsStronglyConnected ↔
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

/-- Let `A` be a matrix with nonnegative entries whose `(u, v)` entry is positive exactly when some
edge of the multidigraph `G` runs from `u` to `v`. Then `A` is irreducible exactly when `G` is
strongly connected. -/
theorem isIrreducible_iff_isStronglyConnected {R : Type*} [Ring R] [LinearOrder R]
    {A : Matrix V V R} (hA : ∀ u v, 0 ≤ A u v)
    (h : ∀ u v, 0 < A u v ↔ ∃ e, G.src e = u ∧ G.tgt e = v) :
    A.IsIrreducible ↔ G.IsStronglyConnected := by
  simp only [Matrix.isIrreducible_iff_forall_transGen hA, h,
    isStronglyConnected_iff_forall_transGen]

end TauCeti.MultiDigraph
