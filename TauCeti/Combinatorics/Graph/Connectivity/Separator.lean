/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
public import TauCeti.Combinatorics.Graph.Delete

/-!
# Separators in multigraphs

A vertex separator avoids two specified terminals and destroys reachability between them after
vertex deletion. An edge separator destroys reachability after edge deletion. Their set-to-set
forms require every vertex of the first terminal set to be separated from every vertex of the
second; a set-to-set vertex separator may contain terminals.

The definitions permit ambient vertices or edges that are not present in the graph. Intersecting a
separator with the actual vertex or edge set does not change the deleted graph, so normalization
preserves separation; for two-terminal vertex separators, the reverse implication requires the
terminals to be actual vertices. This convention makes separators behave directly under passage to
subgraphs while retaining canonical actual separators through the normalization lemmas below.

The API records enlargement of a separator, restriction to subgraphs, and compatibility with
vertex and edge deletion. These facts are intended for deletion-based connectivity and
path--separator duality arguments.

## Main definitions

* `Graph.IsVertexSeparator`: a terminal-avoiding vertex separator between two vertices.
* `Graph.IsEdgeSeparator`: an edge separator between two vertices.
* `Graph.IsVertexSetSeparator`: a vertex separator between two vertex sets.
* `Graph.IsEdgeSetSeparator`: an edge separator between two vertex sets.
-/

public section

open Set

universe u v

namespace Graph

variable {α : Type u} {β : Type v} {G H : Graph α β}
variable {X Y A B A' B' : Set α} {F D : Set β} {s t : α}

/-- A set of vertices separates `s` from `t` if it avoids both terminals and deleting it makes
them unreachable. -/
def IsVertexSeparator (G : Graph α β) (X : Set α) (s t : α) : Prop :=
  s ∉ X ∧ t ∉ X ∧ ¬(G.deleteVerts X).Reachable s t

/-- A set of edges separates `s` from `t` if deleting it makes them unreachable. -/
def IsEdgeSeparator (G : Graph α β) (F : Set β) (s t : α) : Prop :=
  ¬(G.deleteEdges F).Reachable s t

/-- A set of vertices separates `A` from `B` if deleting it leaves no vertex of `B` reachable
from a vertex of `A`. The separator may meet either terminal set. -/
def IsVertexSetSeparator (G : Graph α β) (X A B : Set α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬(G.deleteVerts X).Reachable a b

/-- A set of edges separates `A` from `B` if deleting it leaves no vertex of `B` reachable from
a vertex of `A`. -/
def IsEdgeSetSeparator (G : Graph α β) (F : Set β) (A B : Set α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬(G.deleteEdges F).Reachable a b

theorem isVertexSeparator_def :
    G.IsVertexSeparator X s t ↔ s ∉ X ∧ t ∉ X ∧ ¬(G.deleteVerts X).Reachable s t :=
  Iff.rfl

theorem isEdgeSeparator_def :
    G.IsEdgeSeparator F s t ↔ ¬(G.deleteEdges F).Reachable s t :=
  Iff.rfl

theorem isVertexSetSeparator_def :
    G.IsVertexSetSeparator X A B ↔ ∀ a ∈ A, ∀ b ∈ B, ¬(G.deleteVerts X).Reachable a b :=
  Iff.rfl

theorem isEdgeSetSeparator_def :
    G.IsEdgeSetSeparator F A B ↔ ∀ a ∈ A, ∀ b ∈ B, ¬(G.deleteEdges F).Reachable a b :=
  Iff.rfl

/-- A vertex separator between two points is a set-to-set separator between their singletons,
together with the requirement that it avoids the points. -/
theorem isVertexSeparator_iff_isVertexSetSeparator :
    G.IsVertexSeparator X s t ↔ s ∉ X ∧ t ∉ X ∧ G.IsVertexSetSeparator X {s} {t} := by
  simp [IsVertexSeparator, IsVertexSetSeparator]

/-- An edge separator between two points is a set-to-set separator between their singletons. -/
theorem isEdgeSeparator_iff_isEdgeSetSeparator :
    G.IsEdgeSeparator F s t ↔ G.IsEdgeSetSeparator F {s} {t} := by
  simp [IsEdgeSeparator, IsEdgeSetSeparator]

/-- A vertex set separates two terminal sets exactly when every walk from an actual vertex of the
first set to the second set meets the separator. -/
theorem isVertexSetSeparator_iff_forall_walk :
    G.IsVertexSetSeparator X A B ↔ ∀ a ∈ A, ∀ b ∈ B, a ∈ V(G) →
      ∀ p : G.Walk a b, ∃ z ∈ p.support, z ∈ X := by
  rw [isVertexSetSeparator_def]
  constructor
  · intro h a ha b hb haG p
    by_contra hp
    push Not at hp
    exact h a ha b hb (reachable_deleteVerts_iff_exists_walk.mpr ⟨p, haG, hp⟩)
  · intro h a ha b hb hab
    obtain ⟨p, haG, hp⟩ := reachable_deleteVerts_iff_exists_walk.mp hab
    obtain ⟨z, hz, hzX⟩ := h a ha b hb haG p
    exact hp z hz hzX

/-- An edge set separates two terminal sets exactly when every walk from an actual vertex of the
first set to the second set uses a separating edge. -/
theorem isEdgeSetSeparator_iff_forall_walk :
    G.IsEdgeSetSeparator F A B ↔ ∀ a ∈ A, ∀ b ∈ B, a ∈ V(G) →
      ∀ p : G.Walk a b, ∃ e ∈ p.edges, e ∈ F := by
  rw [isEdgeSetSeparator_def]
  constructor
  · intro h a ha b hb haG p
    by_contra hp
    push Not at hp
    exact h a ha b hb (reachable_deleteEdges_iff_exists_walk.mpr ⟨haG, p, hp⟩)
  · intro h a ha b hb hab
    obtain ⟨haG, p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp hab
    obtain ⟨e, he, heF⟩ := h a ha b hb haG p
    exact hp e he heF

/-- A vertex set separates two terminals exactly when it avoids both and every walk from an
actual first terminal to the second meets the separator. -/
theorem isVertexSeparator_iff_forall_walk :
    G.IsVertexSeparator X s t ↔ s ∉ X ∧ t ∉ X ∧
      (s ∈ V(G) → ∀ p : G.Walk s t, ∃ z ∈ p.support, z ∈ X) := by
  simp [isVertexSeparator_iff_isVertexSetSeparator, isVertexSetSeparator_iff_forall_walk]

/-- An edge set separates two terminals exactly when every walk between actual terminals uses a
separating edge. -/
theorem isEdgeSeparator_iff_forall_walk :
    G.IsEdgeSeparator F s t ↔ s ∈ V(G) → ∀ p : G.Walk s t, ∃ e ∈ p.edges, e ∈ F := by
  simp [isEdgeSeparator_iff_isEdgeSetSeparator, isEdgeSetSeparator_iff_forall_walk]

/-- An edge cut separates its two sides. -/
theorem isEdgeSetSeparator_edgeCut (G : Graph α β) (S : Set α) :
    G.IsEdgeSetSeparator (G.edgeCut S) S Sᶜ :=
  fun _ hx _ hy ↦ G.not_reachable_deleteEdges_edgeCut hx hy

namespace IsVertexSetSeparator

theorem not_reachable (h : G.IsVertexSetSeparator X A B) (ha : a ∈ A) (hb : b ∈ B) :
    ¬(G.deleteVerts X).Reachable a b :=
  h a ha b hb

/-- Enlarging a vertex set-to-set separator still separates. -/
theorem mono (h : G.IsVertexSetSeparator X A B) (hXY : X ⊆ Y) :
    G.IsVertexSetSeparator Y A B :=
  fun _ ha _ hb hab ↦ h.not_reachable ha hb (hab.mono (G.deleteVerts_anti_right hXY))

/-- Restricting either terminal set preserves separation. -/
theorem anti (h : G.IsVertexSetSeparator X A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    G.IsVertexSetSeparator X A' B' :=
  fun a ha b hb ↦ h a (hA ha) b (hB hb)

/-- Set-to-set vertex separation is symmetric in the terminal sets. -/
theorem symm (h : G.IsVertexSetSeparator X A B) : G.IsVertexSetSeparator X B A :=
  fun _ hb _ ha hba ↦ h.not_reachable ha hb hba.symm

/-- Every actual vertex in both terminal sets belongs to a vertex separator. -/
theorem inter_subset (h : G.IsVertexSetSeparator X A B) : A ∩ B ∩ V(G) ⊆ X := by
  rintro v ⟨⟨hvA, hvB⟩, hvG⟩
  by_contra hvX
  exact h.not_reachable hvA hvB (Reachable.refl (by simp [hvG, hvX]))

/-- A set-to-set separator in a graph is also one in any subgraph. -/
theorem of_le (h : G.IsVertexSetSeparator X A B) (hHG : H ≤ G) :
    H.IsVertexSetSeparator X A B :=
  fun _ ha _ hb hab ↦ h.not_reachable ha hb (hab.mono (deleteVerts_mono_left hHG X))

/-- Deleting additional vertices preserves set-to-set vertex separation. -/
theorem deleteVerts (h : G.IsVertexSetSeparator X A B) (Y : Set α) :
    (G.deleteVerts Y).IsVertexSetSeparator X A B :=
  h.of_le deleteVerts_le

/-- Deleting edges preserves set-to-set vertex separation. -/
theorem deleteEdges (h : G.IsVertexSetSeparator X A B) (D : Set β) :
    (G.deleteEdges D).IsVertexSetSeparator X A B :=
  h.of_le deleteEdges_le

end IsVertexSetSeparator

namespace IsEdgeSetSeparator

theorem not_reachable (h : G.IsEdgeSetSeparator F A B) (ha : a ∈ A) (hb : b ∈ B) :
    ¬(G.deleteEdges F).Reachable a b :=
  h a ha b hb

/-- Enlarging an edge set-to-set separator still separates. -/
theorem mono (h : G.IsEdgeSetSeparator F A B) (hFD : F ⊆ D) :
    G.IsEdgeSetSeparator D A B :=
  fun _ ha _ hb hab ↦ h.not_reachable ha hb (hab.mono (G.deleteEdges_anti_right hFD))

/-- Restricting either terminal set preserves separation. -/
theorem anti (h : G.IsEdgeSetSeparator F A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    G.IsEdgeSetSeparator F A' B' :=
  fun a ha b hb ↦ h a (hA ha) b (hB hb)

/-- Set-to-set edge separation is symmetric in the terminal sets. -/
theorem symm (h : G.IsEdgeSetSeparator F A B) : G.IsEdgeSetSeparator F B A :=
  fun _ hb _ ha hba ↦ h.not_reachable ha hb hba.symm

/-- No actual vertex belongs to both terminal sets separated by edges. -/
theorem inter_vertexSet_eq_empty (h : G.IsEdgeSetSeparator F A B) : A ∩ B ∩ V(G) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro v ⟨⟨hvA, hvB⟩, hvG⟩
  exact h.not_reachable hvA hvB (Reachable.refl (by simpa using hvG))

/-- A set-to-set separator in a graph is also one in any subgraph. -/
theorem of_le (h : G.IsEdgeSetSeparator F A B) (hHG : H ≤ G) :
    H.IsEdgeSetSeparator F A B :=
  fun _ ha _ hb hab ↦ h.not_reachable ha hb (hab.mono (deleteEdges_mono_left hHG F))

/-- Deleting vertices preserves set-to-set edge separation. -/
theorem deleteVerts (h : G.IsEdgeSetSeparator F A B) (Y : Set α) :
    (G.deleteVerts Y).IsEdgeSetSeparator F A B :=
  h.of_le deleteVerts_le

/-- Deleting additional edges preserves set-to-set edge separation. -/
theorem deleteEdges (h : G.IsEdgeSetSeparator F A B) (D : Set β) :
    (G.deleteEdges D).IsEdgeSetSeparator F A B :=
  h.of_le deleteEdges_le

/-- An edge separator between two sets of actual vertices of a graph with finitely many actual
vertices contains the edge cut of a finite set of actual vertices that contains the first terminal
set and avoids the second: the vertices reachable from the first set after the deletion. -/
theorem exists_finset_edgeCut_subset [Finite V(G)] {A B : Set V(G)}
    (h : G.IsEdgeSetSeparator F (Subtype.val '' A) (Subtype.val '' B)) :
    ∃ R : Finset V(G), A ⊆ R ∧ Disjoint (R : Set V(G)) B ∧
      G.edgeCut (Subtype.val '' (R : Set V(G))) ⊆ F := by
  classical
  let _ := Fintype.ofFinite V(G)
  let R : Finset V(G) := {v | ∃ a ∈ A, (G.deleteEdges F).Reachable a v}
  refine ⟨R, fun a ha ↦ ?_, disjoint_left.2 fun b hb hbB ↦ ?_, ?_⟩
  · simp only [R, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
    exact ⟨a, ha, Reachable.refl (by simp)⟩
  · obtain ⟨a, ha, hab⟩ := (Finset.mem_filter.1 hb).2
    exact h a ⟨a, ha, rfl⟩ b ⟨b, hbB, rfl⟩ hab
  -- `R` is closed under reachability after the deletion, so every edge leaving it is deleted.
  refine sdiff_eq_empty.mp ?_
  rw [← edgeCut_deleteEdges]
  refine edgeCut_eq_empty_iff_forall_reachable.mpr fun x y hxy ⟨x', hx', hxx'⟩ ↦ ?_
  obtain ⟨a, ha, hax⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hx')).2
  exact ⟨⟨y, hxy.right_mem⟩,
    Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ha, hax.trans (hxx' ▸ hxy)⟩), rfl⟩

end IsEdgeSetSeparator

namespace IsVertexSeparator

theorem left_notMem (h : G.IsVertexSeparator X s t) : s ∉ X :=
  h.1

theorem right_notMem (h : G.IsVertexSeparator X s t) : t ∉ X :=
  h.2.1

theorem not_reachable (h : G.IsVertexSeparator X s t) :
    ¬(G.deleteVerts X).Reachable s t :=
  h.2.2

/-- Actual terminals separated by vertices are distinct. -/
theorem ne (h : G.IsVertexSeparator X s t) (hs : s ∈ V(G)) : s ≠ t := by
  rintro rfl
  exact h.not_reachable (Reachable.refl (by simp [hs, h.left_notMem]))

/-- Vertex separation is symmetric in the terminals. -/
theorem symm (h : G.IsVertexSeparator X s t) : G.IsVertexSeparator X t s := by
  rw [isVertexSeparator_iff_isVertexSetSeparator] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Enlarging a vertex separator still separates, provided the larger set avoids the terminals. -/
theorem mono (h : G.IsVertexSeparator X s t) (hXY : X ⊆ Y) (hsY : s ∉ Y) (htY : t ∉ Y) :
    G.IsVertexSeparator Y s t := by
  rw [isVertexSeparator_iff_isVertexSetSeparator] at h ⊢
  exact ⟨hsY, htY, h.2.2.mono hXY⟩

/-- A separator in a graph is also a separator in any subgraph. -/
theorem of_le (h : G.IsVertexSeparator X s t) (hHG : H ≤ G) :
    H.IsVertexSeparator X s t := by
  rw [isVertexSeparator_iff_isVertexSetSeparator] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.of_le hHG⟩

/-- Deleting additional vertices preserves vertex separation. -/
theorem deleteVerts (h : G.IsVertexSeparator X s t) (Y : Set α) :
    (G.deleteVerts Y).IsVertexSeparator X s t :=
  h.of_le deleteVerts_le

/-- Deleting edges preserves vertex separation. -/
theorem deleteEdges (h : G.IsVertexSeparator X s t) (D : Set β) :
    (G.deleteEdges D).IsVertexSeparator X s t :=
  h.of_le deleteEdges_le

end IsVertexSeparator

namespace IsEdgeSeparator

theorem not_reachable (h : G.IsEdgeSeparator F s t) :
    ¬(G.deleteEdges F).Reachable s t :=
  h

/-- An edge separator from an actual first terminal contains an edge cut separating the
terminals. -/
theorem exists_edgeCut_subset (h : G.IsEdgeSeparator F s t) (hs : s ∈ V(G)) :
    ∃ S : Set α, s ∈ S ∧ t ∉ S ∧ G.edgeCut S ⊆ F := by
  refine ⟨{v | (G.deleteEdges F).Reachable s v}, ?_, h.not_reachable,
    G.edgeCut_setOf_reachable_deleteEdges_subset F s⟩
  exact Reachable.refl (by simpa using hs)

/-- Actual terminals separated by edges are distinct. -/
theorem ne (h : G.IsEdgeSeparator F s t) (hs : s ∈ V(G)) : s ≠ t := by
  rintro rfl
  exact h.not_reachable (Reachable.refl (by simpa using hs))

/-- Edge separation is symmetric in the terminals. -/
theorem symm (h : G.IsEdgeSeparator F s t) : G.IsEdgeSeparator F t s :=
  isEdgeSeparator_iff_isEdgeSetSeparator.mpr
    (isEdgeSeparator_iff_isEdgeSetSeparator.mp h).symm

/-- Enlarging an edge separator still separates. -/
theorem mono (h : G.IsEdgeSeparator F s t) (hFD : F ⊆ D) : G.IsEdgeSeparator D s t :=
  isEdgeSeparator_iff_isEdgeSetSeparator.mpr
    ((isEdgeSeparator_iff_isEdgeSetSeparator.mp h).mono hFD)

/-- A separator in a graph is also a separator in any subgraph. -/
theorem of_le (h : G.IsEdgeSeparator F s t) (hHG : H ≤ G) : H.IsEdgeSeparator F s t :=
  isEdgeSeparator_iff_isEdgeSetSeparator.mpr
    ((isEdgeSeparator_iff_isEdgeSetSeparator.mp h).of_le hHG)

/-- Deleting vertices preserves edge separation. -/
theorem deleteVerts (h : G.IsEdgeSeparator F s t) (Y : Set α) :
    (G.deleteVerts Y).IsEdgeSeparator F s t :=
  h.of_le deleteVerts_le

/-- Deleting additional edges preserves edge separation. -/
theorem deleteEdges (h : G.IsEdgeSeparator F s t) (D : Set β) :
    (G.deleteEdges D).IsEdgeSeparator F s t :=
  h.of_le deleteEdges_le

end IsEdgeSeparator

/-! ### Normalization to actual vertices and edges -/

/-- A vertex separator between actual terminals can be restricted to the actual vertex set. -/
@[simp]
theorem isVertexSeparator_inter_vertexSet_iff (hs : s ∈ V(G)) (ht : t ∈ V(G)) :
    G.IsVertexSeparator (V(G) ∩ X) s t ↔ G.IsVertexSeparator X s t := by
  simp only [isVertexSeparator_def, deleteVerts_inter_vertexSet]
  constructor
  · rintro ⟨hsX, htX, h⟩
    exact ⟨fun hX ↦ hsX ⟨hs, hX⟩, fun hX ↦ htX ⟨ht, hX⟩, h⟩
  · rintro ⟨hsX, htX, h⟩
    exact ⟨fun hX ↦ hsX hX.2, fun hX ↦ htX hX.2, h⟩

/-- An edge separator can be restricted to the actual edge set. -/
@[simp]
theorem isEdgeSeparator_inter_edgeSet_iff :
    G.IsEdgeSeparator (E(G) ∩ F) s t ↔ G.IsEdgeSeparator F s t := by
  simp only [isEdgeSeparator_def, deleteEdges_inter_edgeSet]

/-- A vertex set-to-set separator can be restricted to the actual vertex set. -/
@[simp]
theorem isVertexSetSeparator_inter_vertexSet_iff :
    G.IsVertexSetSeparator (V(G) ∩ X) A B ↔ G.IsVertexSetSeparator X A B := by
  simp only [isVertexSetSeparator_def, deleteVerts_inter_vertexSet]

/-- An edge set-to-set separator can be restricted to the actual edge set. -/
@[simp]
theorem isEdgeSetSeparator_inter_edgeSet_iff :
    G.IsEdgeSetSeparator (E(G) ∩ F) A B ↔ G.IsEdgeSetSeparator F A B := by
  simp only [isEdgeSetSeparator_def, deleteEdges_inter_edgeSet]

namespace IsVertexSeparator

/-- Intersect a separator with the actual vertices of a subgraph. -/
theorem inter_vertexSet_of_le (h : G.IsVertexSeparator X s t) (hHG : H ≤ G) :
    H.IsVertexSeparator (V(H) ∩ X) s t := by
  have h' := h.of_le hHG
  refine ⟨fun hsX ↦ h'.left_notMem hsX.2, fun htX ↦ h'.right_notMem htX.2, ?_⟩
  simpa only [deleteVerts_inter_vertexSet] using h'.not_reachable

end IsVertexSeparator

namespace IsEdgeSeparator

/-- Intersect a separator with the actual edges of a subgraph. -/
theorem inter_edgeSet_of_le (h : G.IsEdgeSeparator F s t) (hHG : H ≤ G) :
    H.IsEdgeSeparator (E(H) ∩ F) s t :=
  isEdgeSeparator_inter_edgeSet_iff.mpr (h.of_le hHG)

end IsEdgeSeparator

namespace IsVertexSetSeparator

/-- Intersect a set-to-set separator with the actual vertices of a subgraph. -/
theorem inter_vertexSet_of_le (h : G.IsVertexSetSeparator X A B) (hHG : H ≤ G) :
    H.IsVertexSetSeparator (V(H) ∩ X) A B :=
  isVertexSetSeparator_inter_vertexSet_iff.mpr (h.of_le hHG)

end IsVertexSetSeparator

namespace IsEdgeSetSeparator

/-- Intersect a set-to-set separator with the actual edges of a subgraph. -/
theorem inter_edgeSet_of_le (h : G.IsEdgeSetSeparator F A B) (hHG : H ≤ G) :
    H.IsEdgeSetSeparator (E(H) ∩ F) A B :=
  isEdgeSetSeparator_inter_edgeSet_iff.mpr (h.of_le hHG)

end IsEdgeSetSeparator

/-! ### Compatibility with deletion -/

/-- For terminals outside the previously deleted set, separating after prior vertex deletion is
equivalent to separating by the union. -/
@[simp]
theorem isVertexSeparator_deleteVerts_iff (hs : s ∉ Y) (ht : t ∉ Y) :
    (G.deleteVerts Y).IsVertexSeparator X s t ↔ G.IsVertexSeparator (Y ∪ X) s t := by
  simp [IsVertexSeparator, hs, ht]

/-- Separating after prior edge deletion is equivalent to deleting the union at once. -/
@[simp]
theorem isEdgeSeparator_deleteEdges_iff :
    (G.deleteEdges D).IsEdgeSeparator F s t ↔ G.IsEdgeSeparator (D ∪ F) s t := by
  simp [IsEdgeSeparator]

/-- Set-to-set vertex separation after prior deletion is separation by the union. -/
@[simp]
theorem isVertexSetSeparator_deleteVerts_iff :
    (G.deleteVerts Y).IsVertexSetSeparator X A B ↔
      G.IsVertexSetSeparator (Y ∪ X) A B := by
  simp [IsVertexSetSeparator]

/-- Set-to-set edge separation after prior deletion is separation by the union. -/
@[simp]
theorem isEdgeSetSeparator_deleteEdges_iff :
    (G.deleteEdges D).IsEdgeSetSeparator F A B ↔ G.IsEdgeSetSeparator (D ∪ F) A B := by
  simp [IsEdgeSetSeparator]

end Graph
