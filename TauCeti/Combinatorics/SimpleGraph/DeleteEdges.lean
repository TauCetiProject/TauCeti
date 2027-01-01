/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Finset.Sym

/-!
# Erasing the edges at a vertex

This file supplements `Mathlib.Combinatorics.SimpleGraph.DeleteEdges` with the effect of
`SimpleGraph.deleteIncidenceSet`, which erases the edges at a vertex `v`, on the isolated vertices
of a graph: it makes `v` isolated, it isolates exactly the vertices whose only neighbour is `v`,
and it changes nothing when `v` is already isolated. It also counts the edges that a
finite set of vertices loses or gains with one vertex.

## Main results

* `SimpleGraph.isIsolated_deleteIncidenceSet_self`: erasing the edges at `v` makes `v` isolated;
* `SimpleGraph.IsIsolated.deleteIncidenceSet_eq`: erasing the edges at an isolated vertex changes
  nothing;
* `SimpleGraph.isIsolated_deleteIncidenceSet_iff`: a vertex `w ≠ v` is isolated after erasing the
  edges at `v` exactly when it was isolated or its only neighbour was `v`;
* `SimpleGraph.card_edgeFinset_inter_sym2_insert`: a new vertex `x` adds to the edges inside a
  finite set `B` as many edges as `x` has neighbours in `B`.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- Erasing the edges at `v` makes `v` isolated. -/
@[simp]
theorem isIsolated_deleteIncidenceSet_self (G : SimpleGraph V) (v : V) :
    (G.deleteIncidenceSet v).IsIsolated v :=
  fun _ h ↦ (deleteIncidenceSet_adj.1 h).2.1 rfl

/-- Erasing the edges at an isolated vertex changes nothing. -/
@[simp]
theorem IsIsolated.deleteIncidenceSet_eq {G : SimpleGraph V} {v : V} (h : G.IsIsolated v) :
    G.deleteIncidenceSet v = G :=
  deleteEdges_eq_self.2 <| Set.disjoint_left.2 fun e he h' ↦
    isIsolated_iff_forall_edgeSet_notMem.1 h e he h'.2

/-- After erasing the edges at `v`, a vertex `w ≠ v` is isolated exactly when it was isolated or
its only neighbour was `v`. -/
theorem isIsolated_deleteIncidenceSet_iff {G : SimpleGraph V} {v w : V} (hw : w ≠ v) :
    (G.deleteIncidenceSet v).IsIsolated w ↔ G.IsIsolated w ∨ G.neighborSet w = {v} := by
  simp only [IsIsolated, deleteIncidenceSet_adj, Set.ext_iff, mem_neighborSet,
    Set.mem_singleton_iff, not_and]
  constructor
  · intro h
    by_cases hwv : G.Adj w v
    · exact .inr fun u ↦ ⟨fun hu ↦ by_contra fun huv ↦ h u hu hw huv, fun huv ↦ huv ▸ hwv⟩
    · exact .inl fun u hu ↦ h u hu hw fun huv ↦ hwv (huv ▸ hu)
  · rintro (h | h) u hu - huv
    · exact h u hu
    · exact huv ((h u).1 hu)

open Finset in
/-- For `x ∉ B`, the edges inside `insert x B` are those inside `B` and those joining `x` to `B`. -/
theorem card_edgeFinset_inter_sym2_insert {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] [Fintype G.edgeSet] {x : V} {B : Finset V} (hx : x ∉ B) :
    #(G.edgeFinset ∩ (insert x B).sym2) = #(G.edgeFinset ∩ B.sym2) + #{y ∈ B | G.Adj x y} := by
  have hunion : G.edgeFinset ∩ (insert x B).sym2 =
      G.edgeFinset ∩ B.sym2 ∪ {y ∈ B | G.Adj x y}.image (s(x, ·)) := by
    ext e
    induction e with
    | mk a b =>
      simp only [mem_inter, mem_union, mem_image, mem_filter, mem_edgeFinset, mem_edgeSet,
        mk_mem_sym2_iff, mem_insert, Sym2.eq_iff]
      constructor
      · rintro ⟨hab, rfl | ha, rfl | hb⟩
        exacts [absurd rfl hab.ne, .inr ⟨b, ⟨hb, hab⟩, .inl ⟨rfl, rfl⟩⟩,
          .inr ⟨a, ⟨ha, hab.symm⟩, .inr ⟨rfl, rfl⟩⟩, .inl ⟨hab, ha, hb⟩]
      · rintro (⟨hab, ha, hb⟩ | ⟨y, ⟨hy, hxy⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        exacts [⟨hab, .inr ha, .inr hb⟩, ⟨hxy, .inl rfl, .inr hy⟩, ⟨hxy.symm, .inr hy, .inl rfl⟩]
  rw [hunion, card_union_of_disjoint, card_image_of_injective _ fun _ _ h ↦ Sym2.congr_right.1 h]
  refine Finset.disjoint_left.2 fun e he he' ↦ ?_
  obtain ⟨y, -, rfl⟩ := mem_image.1 he'
  exact hx (mk_mem_sym2_iff.1 (mem_inter.1 he).2).1

end SimpleGraph
