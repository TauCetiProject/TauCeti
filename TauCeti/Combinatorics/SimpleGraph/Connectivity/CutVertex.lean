/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.CutVertex

import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Cut vertices of simple graphs

A vertex of a simple graph is a cut vertex when deleting it separates two vertices that were
previously connected. The predicate is defined through the native multigraph cut-vertex API for
`Graph.ofSimpleGraph`, and `SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support` restates it
with walks of the simple graph itself: a cut vertex lies on every walk between two other mutually
reachable vertices. Conversely, `Graph.isCutVertex_iff_toSimpleGraph_isCutVertex` identifies the
cut vertices of a multigraph with those of its underlying simple graph on the actual vertices, so
loops and parallel edges do not affect cut vertices.

Suppose a vertex in `s` can reach a vertex outside `s` distinct from a prescribed non-cut
vertex `x`. Then some edge leaves `s` with outside endpoint different from `x`
(`SimpleGraph.Reachable.exists_adj_of_not_isCutVertex`).

For a vertex set inducing a connected graph without cut vertices, any two of its vertices other
than a given vertex are joined by a walk inside the set avoiding it
(`SimpleGraph.exists_walk_forall_mem_support_mem_and_ne`); conversely, such walks rule out cut
vertices (`SimpleGraph.not_isCutVertex_induce_of_exists_walk`). Together these give the ear lemma
`SimpleGraph.Walk.IsPath.not_isCutVertex_induce_union_support`: adding the vertices of a path
between two vertices of such a set preserves the absence of cut vertices (R. Diestel,
*Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017, Section 3.1).
-/

public section

open Set

universe u

namespace SimpleGraph

variable {V : Type u}

/-- A vertex of a simple graph is a cut vertex when deleting it separates two vertices that were
previously connected. -/
def IsCutVertex (G : SimpleGraph V) (v : V) : Prop :=
  (Graph.ofSimpleGraph G).IsCutVertex v

/-- The cut-vertex predicate for a simple graph is the native multigraph predicate after applying
`Graph.ofSimpleGraph`. -/
theorem isCutVertex_def (G : SimpleGraph V) (v : V) :
    G.IsCutVertex v ↔ (Graph.ofSimpleGraph G).IsCutVertex v :=
  Iff.rfl

/-- A vertex is a cut vertex exactly when it lies on every walk between some two other vertices
that are reachable from each other. -/
theorem isCutVertex_iff_exists_forall_walk_mem_support {G : SimpleGraph V} {v : V} :
    G.IsCutVertex v ↔
      ∃ u w, u ≠ v ∧ w ≠ v ∧ G.Reachable u w ∧ ∀ p : G.Walk u w, v ∈ p.support := by
  rw [isCutVertex_def, Graph.isCutVertex_def]
  simp only [reachable_ofSimpleGraph_iff, Graph.reachable_deleteVerts_iff_exists_walk,
    Set.mem_singleton_iff, not_exists, not_and, not_forall, not_not]
  refine exists₂_congr fun u w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h p ↦ ?_, fun h p _ ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := h p.toGraph (by simp)
    simpa using hz
  · exact ⟨v, by simpa using h p.toSimpleGraph, rfl⟩

/-- Graph isomorphisms preserve cut vertices. -/
theorem IsCutVertex.map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {v : V}
    (h : G.IsCutVertex v) (e : G ≃g H) : H.IsCutVertex (e v) := by
  obtain ⟨a, b, hav, hbv, hab, hall⟩ :=
    isCutVertex_iff_exists_forall_walk_mem_support.mp h
  refine isCutVertex_iff_exists_forall_walk_mem_support.mpr
    ⟨e a, e b, e.injective.ne hav, e.injective.ne hbv, hab.map e.toHom, fun p ↦ ?_⟩
  have hv := hall ((p.map e.symm.toHom).copy (e.symm_apply_apply a) (e.symm_apply_apply b))
  simp only [Walk.support_copy, Walk.support_map, List.mem_map] at hv
  obtain ⟨w, hw, hwv⟩ := hv
  simpa [← hwv] using hw

/-- A vertex is a cut vertex if and only if its image under a graph isomorphism is. -/
@[simp]
theorem Iso.isCutVertex_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {v : V} : H.IsCutVertex (e v) ↔ G.IsCutVertex v := by
  constructor
  · intro h
    simpa using h.map e.symm
  · exact fun h ↦ h.map e

/-- A cut vertex is not isolated. -/
theorem IsCutVertex.not_isIsolated {G : SimpleGraph V} {v : V} (h : G.IsCutVertex v) :
    ¬G.IsIsolated v := by
  classical
  intro hiso
  obtain ⟨u, w, huv, -, ⟨p⟩, hp⟩ := isCutVertex_iff_exists_forall_walk_mem_support.1 h
  exact not_reachable_of_neighborSet_right_eq_empty huv hiso.neighborSet_eq_empty
    (p.takeUntil v (hp p)).reachable

/-- If `x` is not a cut vertex, then two vertices other than `x` that are reachable from each other
are joined by a walk avoiding `x`. -/
theorem Reachable.exists_walk_notMem_support_of_not_isCutVertex {G : SimpleGraph V} {a z x : V}
    (h : G.Reachable a z) (hx : ¬G.IsCutVertex x) (hax : a ≠ x) (hzx : z ≠ x) :
    ∃ p : G.Walk a z, x ∉ p.support := by
  by_contra hn
  simp only [not_exists, not_not] at hn
  exact hx (isCutVertex_iff_exists_forall_walk_mem_support.2 ⟨a, z, hax, hzx, h, hn⟩)

/-- A graph induced on a singleton has no cut vertex. -/
theorem not_isCutVertex_induce_singleton (G : SimpleGraph V) (v : V)
    (w : ↑({v} : Set V)) :
    ¬(G.induce {v}).IsCutVertex w := by
  apply Graph.not_isCutVertex_of_compl_subsingleton
  intro x _ y _
  apply Subtype.ext
  have hxv := x.property
  have hyv := y.property
  simp only [Set.mem_singleton_iff] at hxv hyv
  exact hxv.trans hyv.symm

/-- A graph induced on a pair of vertices has no cut vertex. -/
@[simp]
theorem not_isCutVertex_induce_pair (G : SimpleGraph V) (u v : V)
    (w : ↑({u, v} : Set V)) :
    ¬(G.induce {u, v}).IsCutVertex w := by
  apply Graph.not_isCutVertex_of_compl_subsingleton
  rintro ⟨x, hx⟩ ⟨-, hxw⟩ ⟨y, hy⟩ ⟨-, hyw⟩
  apply Subtype.ext
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · rcases w.property with hw | hw
    · exact (hxw (Set.mem_singleton_iff.mpr (Subtype.ext hw.symm))).elim
    · exact (hyw (Set.mem_singleton_iff.mpr (Subtype.ext hw.symm))).elim
  · rcases w.property with hw | hw
    · exact (hyw (Set.mem_singleton_iff.mpr (Subtype.ext hw.symm))).elim
    · exact (hxw (Set.mem_singleton_iff.mpr (Subtype.ext hw.symm))).elim
  · rfl

/-! ### Induced graphs without cut vertices -/

section Induce

variable {G : SimpleGraph V} {B : Set V}

/-- Suppose `a ∈ s` can reach `b ∉ s`. For any non-cut vertex `x` distinct from `b`, some
edge leaves `s` with its outside endpoint different from `x`. The vertex `x` may lie in `s`. -/
theorem Reachable.exists_adj_of_not_isCutVertex {a b x : V} {s : Set V} (h : G.Reachable a b)
    (hx : ¬G.IsCutVertex x) (ha : a ∈ s) (hb : b ∉ s) (hbx : b ≠ x) :
    ∃ v ∈ s, ∃ w ∉ s, w ≠ x ∧ G.Adj v w := by
  obtain ⟨p, hp⟩ : ∃ p : G.Walk a b, x ∈ s ∨ x ∉ p.support := by
    by_cases hxs : x ∈ s
    · exact ⟨h.some, .inl hxs⟩
    obtain ⟨p, hp⟩ := h.exists_walk_notMem_support_of_not_isCutVertex hx
      (ne_of_mem_of_not_mem ha hxs) hbx
    exact ⟨p, .inr hp⟩
  obtain ⟨d, hd, hv, hw⟩ := p.exists_boundary_dart s ha hb
  refine ⟨d.fst, hv, d.snd, hw, ?_, d.adj⟩
  exact hp.elim (fun hxs ↦ (ne_of_mem_of_not_mem hxs hw).symm)
    (ne_of_mem_of_not_mem (p.dart_snd_mem_support_of_mem_darts hd))

/-- If a vertex set induces a connected graph without cut vertices, then any two of its vertices
other than `x` are joined by a walk of `G` inside the set avoiding `x`. -/
theorem exists_walk_forall_mem_support_mem_and_ne (hconn : (G.induce B).Connected)
    (hcut : ∀ v, ¬(G.induce B).IsCutVertex v) {a z x : V} (ha : a ∈ B) (hz : z ∈ B)
    (hax : a ≠ x) (hzx : z ≠ x) :
    ∃ p : G.Walk a z, ∀ y ∈ p.support, y ∈ B ∧ y ≠ x := by
  have hreach := hconn.preconnected ⟨a, ha⟩ ⟨z, hz⟩
  obtain ⟨p, hp⟩ : ∃ p : (G.induce B).Walk ⟨a, ha⟩ ⟨z, hz⟩, ∀ y ∈ p.support, (y : V) ≠ x := by
    by_cases hx : x ∈ B
    · obtain ⟨p, hp⟩ := hreach.exists_walk_notMem_support_of_not_isCutVertex (hcut ⟨x, hx⟩)
        (fun h ↦ hax (congrArg Subtype.val h)) (fun h ↦ hzx (congrArg Subtype.val h))
      exact ⟨p, fun y hy hyx ↦ hp (by obtain rfl : y = ⟨x, hx⟩ := Subtype.ext hyx; exact hy)⟩
    · exact hreach.elim fun p ↦ ⟨p, fun y _ hyx ↦ hx (hyx ▸ y.property)⟩
  have hq : ∀ y ∈ (p.map (Embedding.induce B).toHom).support, y ∈ B ∧ y ≠ x := by
    intro y hy
    simp only [Walk.support_map, List.mem_map] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨y.property, hp y hy⟩
  exact ⟨_, hq⟩

/-- A vertex set induces a graph without cut vertices when, for each vertex `x`, any two other
vertices of the set are joined by a walk of `G` inside the set avoiding `x`. -/
theorem not_isCutVertex_induce_of_exists_walk
    (h : ∀ x ∈ B, ∀ a ∈ B, ∀ b ∈ B, a ≠ x → b ≠ x →
      ∃ p : G.Walk a b, ∀ y ∈ p.support, y ∈ B ∧ y ≠ x) (x : B) :
    ¬(G.induce B).IsCutVertex x := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨a, b, hax, hbx, -, hall⟩
  obtain ⟨p, hp⟩ := h x x.property a a.property b b.property
    (fun h ↦ hax (Subtype.ext h)) (fun h ↦ hbx (Subtype.ext h))
  have hx := hall (p.induce B fun y hy ↦ (hp y hy).1)
  rw [Walk.support_induce, List.mem_attachWith] at hx
  exact (hp x hx).2 rfl

/-- A vertex is not a cut vertex of a directed union if it is not a cut vertex of any member
containing it. No connectedness or finiteness of the family or of the vertex sets is needed. -/
theorem not_isCutVertex_induce_sUnion_of_directedOn {S : Set (Set V)}
    (hS : DirectedOn (· ⊆ ·) S) {x : ↑(⋃₀ S)}
    (hcut : ∀ B ∈ S, ∀ hx : (x : V) ∈ B, ¬(G.induce B).IsCutVertex ⟨(x : V), hx⟩) :
    ¬(G.induce (⋃₀ S)).IsCutVertex x := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨a, b, hax, hbx, ⟨p⟩, hall⟩
  have hinduce (v : ↑(⋃₀ S)) : (Embedding.induce (⋃₀ S) (G := G)).toHom v = (v : V) := by
    simp
  set q : G.Walk a b := (p.map (Embedding.induce (⋃₀ S)).toHom).copy (hinduce a) (hinduce b)
    with hq_def
  have hq : ∀ y ∈ q.support, y ∈ ⋃₀ S := by
    intro y hy
    rw [hq_def, Walk.support_copy, Walk.support_map] at hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
    simp
  obtain ⟨B, hB, -⟩ := Set.mem_sUnion.mp x.property
  -- A single member contains the finite witness walk and the proposed cut vertex.
  obtain ⟨D, hD, hsub⟩ := hS.exists_mem_subset_of_finite_of_subset_sUnion ⟨B, hB⟩
    (q.support.finite_toSet.insert (x : V)) (by
      intro y hy
      rcases hy with rfl | hy
      · exact x.property
      · exact hq y hy)
  let xD : D := ⟨x, hsub (Set.mem_insert _ _)⟩
  have hcutD : ¬(G.induce D).IsCutVertex xD := hcut D hD xD.property
  have hqD := (q.induce D fun y hy ↦ hsub (Set.mem_insert_of_mem _ hy)).reachable
  obtain ⟨r, hr⟩ := hqD.exists_walk_notMem_support_of_not_isCutVertex hcutD
    (fun h ↦ hax (Subtype.ext (congrArg (Subtype.val : D → V) h)))
    (fun h ↦ hbx (Subtype.ext (congrArg (Subtype.val : D → V) h)))
  have hval (v : D) : ((G.induceHomOfLE (Set.subset_sUnion_of_mem hD)).toHom v : V) = v := by
    simp only [Embedding.coe_toHom, induceHomOfLE_apply, Set.coe_inclusion]
  have hx := hall ((r.map (G.induceHomOfLE (Set.subset_sUnion_of_mem hD)).toHom).copy
    (Subtype.ext (hval _)) (Subtype.ext (hval _)))
  simp only [Walk.support_copy, Walk.support_map, List.mem_map] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  have hyD : y = xD := Subtype.ext ((hval y).symm.trans (congrArg Subtype.val hyx))
  exact hr (hyD ▸ hy)

/-- **Adding an ear.** If a vertex set induces a connected graph without cut vertices, then adding
the vertices of a path between two of its vertices gives a vertex set whose induced graph still
has no cut vertex. -/
theorem Walk.IsPath.not_isCutVertex_induce_union_support (hconn : (G.induce B).Connected)
    (hcut : ∀ v, ¬(G.induce B).IsCutVertex v) {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (ha : a ∈ B) (hb : b ∈ B) (x : ↑(B ∪ {y | y ∈ p.support})) :
    ¬(G.induce (B ∪ {y | y ∈ p.support})).IsCutVertex x := by
  apply not_isCutVertex_induce_of_exists_walk
  intro x _
  -- Each vertex other than `x` reaches a vertex of `B` other than `x` inside the union.
  have hreach : ∀ c ∈ B ∪ {y | y ∈ p.support}, c ≠ x → ∃ z ∈ B, z ≠ x ∧
      ∃ q : G.Walk c z, ∀ y ∈ q.support, y ∈ B ∪ {y | y ∈ p.support} ∧ y ≠ x := by
    rintro c (hcB | hcp) hcx
    · exact ⟨c, hcB, hcx, Walk.nil, by simp [hcB, hcx]⟩
    · -- Split the path at `c`; since it is a path, `x` lies on at most one of the two pieces.
      obtain ⟨q, r, -, -, hqr⟩ := hp.mem_support_iff_exists_append.mp hcp
      have hsupp : ∀ y, y ∈ q.support ∨ y ∈ r.support → y ∈ B ∪ {y | y ∈ p.support} :=
        fun y hy ↦ Or.inr (by rw [Set.mem_ofPred_eq, hqr, Walk.mem_support_append_iff]; exact hy)
      by_cases hxq : x ∈ q.support
      · have hxr : x ∉ r.support := fun hxr ↦
          (hqr ▸ hp).ne_of_mem_support_of_append (Ne.symm hcx) hxq hxr rfl
        refine ⟨b, hb, fun hbx ↦ hxr (hbx ▸ r.end_mem_support), r, fun y hy ↦
          ⟨hsupp y (Or.inr hy), fun hyx ↦ hxr (hyx ▸ hy)⟩⟩
      · refine ⟨a, ha, fun hax ↦ hxq (hax ▸ q.start_mem_support), q.reverse, fun y hy ↦ ?_⟩
        rw [Walk.support_reverse, List.mem_reverse] at hy
        exact ⟨hsupp y (Or.inl hy), fun hyx ↦ hxq (hyx ▸ hy)⟩
  intro c hc d hd hcx hdx
  obtain ⟨z, hzB, hzx, q, hq⟩ := hreach c hc hcx
  obtain ⟨z', hz'B, hz'x, r, hr⟩ := hreach d hd hdx
  obtain ⟨m, hm⟩ := exists_walk_forall_mem_support_mem_and_ne hconn hcut hzB hz'B hzx hz'x
  refine ⟨(q.append m).append r.reverse, fun y hy ↦ ?_⟩
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy
  rcases hy with (hy | hy) | hy
  · exact hq y hy
  · exact ⟨Or.inl (hm y hy).1, (hm y hy).2⟩
  · exact hr y hy

end Induce

/-- If every neighbour of the start of a path lies on that path, then the start is not a cut
vertex. -/
theorem Walk.IsPath.not_isCutVertex_of_forall_adj_mem_support {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v}
    (hp : p.IsPath) (hnbr : ∀ z, G.Adj z u → z ∈ p.support) : ¬G.IsCutVertex u := by
  classical
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨x, y, hxu, hyu, ⟨r₀⟩, hall⟩
  have hru : u ∈ r₀.support := hall r₀
  have hrx : G.Reachable x u := r₀.reachable_of_mem_support r₀.start_mem_support hru
  have hry : G.Reachable y u := r₀.reachable_of_mem_support r₀.end_mem_support hru
  -- Any vertex other than `u` that reaches `u` reaches `v` without passing through `u`.
  have hreach : ∀ z, z ≠ u → G.Reachable z u → ∃ q : G.Walk z v, u ∉ q.support := by
    intro z hzu hrz
    obtain ⟨r, hr⟩ := hrz.symm.exists_isPath
    cases r with
    | nil => exact (hzu rfl).elim
    | @cons _ w _ hadj r' =>
      have hmem : w ∈ p.support := hnbr w hadj.symm
      refine ⟨r'.reverse.append (p.dropUntil w hmem), ?_⟩
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse]
      rintro (h | h)
      · exact hr.start_notMem_tail_support h
      · exact hp.start_notMem_support_dropUntil hmem hadj.ne' h
  obtain ⟨qx, hqx⟩ := hreach x hxu hrx
  obtain ⟨qy, hqy⟩ := hreach y hyu hry
  have := hall (qx.append qy.reverse)
  rw [Walk.mem_support_append_iff] at this
  rcases this with h | h
  · exact hqx h
  · exact hqy (by simpa using h)

/-- The first vertex of a longest path is not a cut vertex. -/
theorem Walk.IsPath.not_isCutVertex_of_forall_length_le {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v}
    (hp : p.IsPath)
    (hmax : ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.length) :
    ¬G.IsCutVertex u :=
  hp.not_isCutVertex_of_forall_adj_mem_support fun _ hz ↦
    hp.mem_support_of_forall_length_le_of_adj (hmax _ _) hz

end SimpleGraph

namespace Graph

variable {α : Type*} {β : Type*} {G : Graph α β}

/-- A native multigraph cut vertex is a cut vertex of the underlying simple graph on the actual
vertices. -/
theorem isCutVertex_iff_toSimpleGraph_isCutVertex {v : α} (hv : v ∈ V(G)) :
    G.IsCutVertex v ↔ G.toSimpleGraph.IsCutVertex ⟨v, hv⟩ := by
  rw [Graph.isCutVertex_def, SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  constructor
  · rintro ⟨x, y, hxv, hyv, hxy, hdelete⟩
    refine ⟨⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩, fun h ↦ hxv (congrArg Subtype.val h),
      fun h ↦ hyv (congrArg Subtype.val h), hxy.toSimpleGraph_reachable, fun p ↦ ?_⟩
    by_contra hvp
    refine hdelete (toSimpleGraph_reachable_deleteVerts_iff_exists_walk.mpr ⟨p, fun z hz hzv ↦ ?_⟩)
    exact hvp ((Subtype.ext (Set.mem_singleton_iff.mp hzv) : z = ⟨v, hv⟩) ▸ hz)
  · rintro ⟨x, y, hxv, hyv, hxy, hall⟩
    refine ⟨x, y, fun h ↦ hxv (Subtype.ext h), fun h ↦ hyv (Subtype.ext h),
      toSimpleGraph_reachable_iff.mp hxy, fun hdelete ↦ ?_⟩
    obtain ⟨p, hp⟩ := toSimpleGraph_reachable_deleteVerts_iff_exists_walk.mp hdelete
    exact hp _ (hall p) rfl

end Graph
