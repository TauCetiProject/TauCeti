/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
public import TauCeti.Combinatorics.Graph.Delete

/-!
# Separators in multigraphs

A vertex separator avoids two specified terminals and destroys reachability between them after
vertex deletion. An edge separator destroys reachability after edge deletion. Their set-to-set
forms require every vertex of the first terminal set to be separated from every vertex of the
second; a set-to-set vertex separator may contain terminals.

The definitions permit ambient vertices or edges that are not present in the graph. Intersecting a
separator with the actual vertex or edge set does not change the deleted graph, once the terminals
are actual vertices. This convention makes separators behave directly under passage to subgraphs
while retaining canonical actual separators through the normalization lemmas below.

The API records enlargement of a separator, restriction to subgraphs, and compatibility with
vertex and edge deletion. These facts are the common separator interface used by deletion-based
connectivity and path--separator duality.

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

@[simp]
theorem isVertexSeparator_def :
    G.IsVertexSeparator X s t ↔ s ∉ X ∧ t ∉ X ∧ ¬(G.deleteVerts X).Reachable s t :=
  Iff.rfl

@[simp]
theorem isEdgeSeparator_def :
    G.IsEdgeSeparator F s t ↔ ¬(G.deleteEdges F).Reachable s t :=
  Iff.rfl

@[simp]
theorem isVertexSetSeparator_def :
    G.IsVertexSetSeparator X A B ↔ ∀ a ∈ A, ∀ b ∈ B, ¬(G.deleteVerts X).Reachable a b :=
  Iff.rfl

@[simp]
theorem isEdgeSetSeparator_def :
    G.IsEdgeSetSeparator F A B ↔ ∀ a ∈ A, ∀ b ∈ B, ¬(G.deleteEdges F).Reachable a b :=
  Iff.rfl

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
theorem symm (h : G.IsVertexSeparator X s t) : G.IsVertexSeparator X t s :=
  ⟨h.right_notMem, h.left_notMem, fun hts ↦ h.not_reachable hts.symm⟩

/-- Enlarging a vertex separator still separates, provided the larger set avoids the terminals. -/
theorem mono (h : G.IsVertexSeparator X s t) (hXY : X ⊆ Y) (hsY : s ∉ Y) (htY : t ∉ Y) :
    G.IsVertexSeparator Y s t := by
  refine ⟨hsY, htY, fun hst ↦ h.not_reachable ?_⟩
  obtain ⟨p, hs, hp⟩ := reachable_deleteVerts_iff_exists_walk.mp hst
  exact reachable_deleteVerts_iff_exists_walk.mpr
    ⟨p, hs, fun z hz hzX ↦ hp z hz (hXY hzX)⟩

/-- A separator in a graph is also a separator in any subgraph. -/
theorem of_le (h : G.IsVertexSeparator X s t) (hHG : H ≤ G) :
    H.IsVertexSeparator X s t := by
  refine ⟨h.left_notMem, h.right_notMem, fun hst ↦ h.not_reachable ?_⟩
  obtain ⟨p, hs, hp⟩ := reachable_deleteVerts_iff_exists_walk.mp hst
  exact reachable_deleteVerts_iff_exists_walk.mpr
    ⟨p.mapLe hHG, hHG.vertexSet_mono hs, by simpa using hp⟩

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

/-- Actual terminals separated by edges are distinct. -/
theorem ne (h : G.IsEdgeSeparator F s t) (hs : s ∈ V(G)) : s ≠ t := by
  rintro rfl
  exact h (Reachable.refl (by simpa using hs))

/-- Edge separation is symmetric in the terminals. -/
theorem symm (h : G.IsEdgeSeparator F s t) : G.IsEdgeSeparator F t s :=
  fun hts ↦ h hts.symm

/-- Enlarging an edge separator still separates. -/
theorem mono (h : G.IsEdgeSeparator F s t) (hFD : F ⊆ D) : G.IsEdgeSeparator D s t := by
  intro hst
  obtain ⟨hs, p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp hst
  exact h (reachable_deleteEdges_iff_exists_walk.mpr
    ⟨hs, p, fun e he heF ↦ hp e he (hFD heF)⟩)

/-- A separator in a graph is also a separator in any subgraph. -/
theorem of_le (h : G.IsEdgeSeparator F s t) (hHG : H ≤ G) : H.IsEdgeSeparator F s t := by
  intro hst
  obtain ⟨hs, p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp hst
  exact h (reachable_deleteEdges_iff_exists_walk.mpr
    ⟨hHG.vertexSet_mono hs, p.mapLe hHG, by simpa using hp⟩)

/-- Deleting vertices preserves edge separation. -/
theorem deleteVerts (h : G.IsEdgeSeparator F s t) (Y : Set α) :
    (G.deleteVerts Y).IsEdgeSeparator F s t :=
  h.of_le deleteVerts_le

/-- Deleting additional edges preserves edge separation. -/
theorem deleteEdges (h : G.IsEdgeSeparator F s t) (D : Set β) :
    (G.deleteEdges D).IsEdgeSeparator F s t :=
  h.of_le deleteEdges_le

end IsEdgeSeparator

/-- A vertex separator between two points is a set-to-set separator between their singletons,
together with the requirement that it avoids the points. -/
theorem isVertexSeparator_iff_isVertexSetSeparator :
    G.IsVertexSeparator X s t ↔ s ∉ X ∧ t ∉ X ∧ G.IsVertexSetSeparator X {s} {t} := by
  simp [IsVertexSeparator, IsVertexSetSeparator]

/-- An edge separator between two points is a set-to-set separator between their singletons. -/
theorem isEdgeSeparator_iff_isEdgeSetSeparator :
    G.IsEdgeSeparator F s t ↔ G.IsEdgeSetSeparator F {s} {t} := by
  simp [IsEdgeSeparator, IsEdgeSetSeparator]

namespace IsVertexSetSeparator

/-- Enlarging a vertex set-to-set separator still separates. -/
theorem mono (h : G.IsVertexSetSeparator X A B) (hXY : X ⊆ Y) :
    G.IsVertexSetSeparator Y A B := by
  intro a ha b hb hab
  obtain ⟨p, haG, hp⟩ := reachable_deleteVerts_iff_exists_walk.mp hab
  exact h a ha b hb (reachable_deleteVerts_iff_exists_walk.mpr
    ⟨p, haG, fun z hz hzX ↦ hp z hz (hXY hzX)⟩)

/-- Restricting either terminal set preserves separation. -/
theorem antitone (h : G.IsVertexSetSeparator X A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    G.IsVertexSetSeparator X A' B' :=
  fun a ha b hb ↦ h a (hA ha) b (hB hb)

/-- Set-to-set vertex separation is symmetric in the terminal sets. -/
theorem symm (h : G.IsVertexSetSeparator X A B) : G.IsVertexSetSeparator X B A :=
  fun b hb a ha hba ↦ h a ha b hb hba.symm

/-- Every actual vertex in both terminal sets belongs to a vertex separator. -/
theorem inter_subset (h : G.IsVertexSetSeparator X A B) (hA : A ⊆ V(G)) : A ∩ B ⊆ X := by
  rintro v ⟨hvA, hvB⟩
  by_contra hvX
  exact h v hvA v hvB (Reachable.refl (by simp [hA hvA, hvX]))

/-- A set-to-set separator in a graph is also one in any subgraph. -/
theorem of_le (h : G.IsVertexSetSeparator X A B) (hHG : H ≤ G) :
    H.IsVertexSetSeparator X A B := by
  intro a ha b hb hab
  obtain ⟨p, haH, hp⟩ := reachable_deleteVerts_iff_exists_walk.mp hab
  exact h a ha b hb (reachable_deleteVerts_iff_exists_walk.mpr
    ⟨p.mapLe hHG, hHG.vertexSet_mono haH, by simpa using hp⟩)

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

/-- Enlarging an edge set-to-set separator still separates. -/
theorem mono (h : G.IsEdgeSetSeparator F A B) (hFD : F ⊆ D) :
    G.IsEdgeSetSeparator D A B := by
  intro a ha b hb hab
  obtain ⟨haG, p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp hab
  exact h a ha b hb (reachable_deleteEdges_iff_exists_walk.mpr
    ⟨haG, p, fun e he heF ↦ hp e he (hFD heF)⟩)

/-- Restricting either terminal set preserves separation. -/
theorem antitone (h : G.IsEdgeSetSeparator F A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    G.IsEdgeSetSeparator F A' B' :=
  fun a ha b hb ↦ h a (hA ha) b (hB hb)

/-- Set-to-set edge separation is symmetric in the terminal sets. -/
theorem symm (h : G.IsEdgeSetSeparator F A B) : G.IsEdgeSetSeparator F B A :=
  fun b hb a ha hba ↦ h a ha b hb hba.symm

/-- Two sets of actual vertices separated by edges are disjoint. -/
theorem disjoint (h : G.IsEdgeSetSeparator F A B) (hA : A ⊆ V(G)) : Disjoint A B := by
  rw [Set.disjoint_left]
  intro v hvA hvB
  exact h v hvA v hvB (Reachable.refl (by simpa using hA hvA))

/-- A set-to-set separator in a graph is also one in any subgraph. -/
theorem of_le (h : G.IsEdgeSetSeparator F A B) (hHG : H ≤ G) :
    H.IsEdgeSetSeparator F A B := by
  intro a ha b hb hab
  obtain ⟨haH, p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp hab
  exact h a ha b hb (reachable_deleteEdges_iff_exists_walk.mpr
    ⟨hHG.vertexSet_mono haH, p.mapLe hHG, by simpa using hp⟩)

/-- Deleting vertices preserves set-to-set edge separation. -/
theorem deleteVerts (h : G.IsEdgeSetSeparator F A B) (Y : Set α) :
    (G.deleteVerts Y).IsEdgeSetSeparator F A B :=
  h.of_le deleteVerts_le

/-- Deleting additional edges preserves set-to-set edge separation. -/
theorem deleteEdges (h : G.IsEdgeSetSeparator F A B) (D : Set β) :
    (G.deleteEdges D).IsEdgeSetSeparator F A B :=
  h.of_le deleteEdges_le

end IsEdgeSetSeparator

/-! ### Normalization to actual vertices and edges -/

/-- A vertex separator between actual terminals can be restricted to the actual vertex set. -/
theorem isVertexSeparator_inter_vertexSet_iff (hs : s ∈ V(G)) (ht : t ∈ V(G)) :
    G.IsVertexSeparator (X ∩ V(G)) s t ↔ G.IsVertexSeparator X s t := by
  simp only [isVertexSeparator_def, deleteVerts_inter_vertexSet]
  constructor
  · rintro ⟨hsX, htX, h⟩
    exact ⟨fun hX ↦ hsX ⟨hX, hs⟩, fun hX ↦ htX ⟨hX, ht⟩, h⟩
  · rintro ⟨hsX, htX, h⟩
    exact ⟨fun hX ↦ hsX hX.1, fun hX ↦ htX hX.1, h⟩

/-- An edge separator can be restricted to the actual edge set. -/
theorem isEdgeSeparator_inter_edgeSet_iff :
    G.IsEdgeSeparator (F ∩ E(G)) s t ↔ G.IsEdgeSeparator F s t := by
  simp only [isEdgeSeparator_def, deleteEdges_inter_edgeSet]

/-- A vertex set-to-set separator can be restricted to the actual vertex set. -/
theorem isVertexSetSeparator_inter_vertexSet_iff :
    G.IsVertexSetSeparator (X ∩ V(G)) A B ↔ G.IsVertexSetSeparator X A B := by
  simp only [isVertexSetSeparator_def, deleteVerts_inter_vertexSet]

/-- An edge set-to-set separator can be restricted to the actual edge set. -/
theorem isEdgeSetSeparator_inter_edgeSet_iff :
    G.IsEdgeSetSeparator (F ∩ E(G)) A B ↔ G.IsEdgeSetSeparator F A B := by
  simp only [isEdgeSetSeparator_def, deleteEdges_inter_edgeSet]

namespace IsVertexSeparator

/-- Restrict a separator to the actual vertices of a subgraph containing the terminals. -/
theorem restrict (h : G.IsVertexSeparator X s t) (hHG : H ≤ G)
    (hs : s ∈ V(H)) (ht : t ∈ V(H)) : H.IsVertexSeparator (X ∩ V(H)) s t :=
  (isVertexSeparator_inter_vertexSet_iff hs ht).mpr (h.of_le hHG)

end IsVertexSeparator

namespace IsEdgeSeparator

/-- Restrict a separator to the actual edges of a subgraph. -/
theorem restrict (h : G.IsEdgeSeparator F s t) (hHG : H ≤ G) :
    H.IsEdgeSeparator (F ∩ E(H)) s t :=
  isEdgeSeparator_inter_edgeSet_iff.mpr (h.of_le hHG)

end IsEdgeSeparator

namespace IsVertexSetSeparator

/-- Restrict a set-to-set separator to the actual vertices of a subgraph. -/
theorem restrict (h : G.IsVertexSetSeparator X A B) (hHG : H ≤ G) :
    H.IsVertexSetSeparator (X ∩ V(H)) A B :=
  isVertexSetSeparator_inter_vertexSet_iff.mpr (h.of_le hHG)

end IsVertexSetSeparator

namespace IsEdgeSetSeparator

/-- Restrict a set-to-set separator to the actual edges of a subgraph. -/
theorem restrict (h : G.IsEdgeSetSeparator F A B) (hHG : H ≤ G) :
    H.IsEdgeSetSeparator (F ∩ E(H)) A B :=
  isEdgeSetSeparator_inter_edgeSet_iff.mpr (h.of_le hHG)

end IsEdgeSetSeparator

/-! ### Compatibility with deletion -/

/-- Separating after prior vertex deletion is equivalent to deleting the union at once. -/
theorem isVertexSeparator_deleteVerts_iff (hs : s ∉ Y) (ht : t ∉ Y) :
    (G.deleteVerts Y).IsVertexSeparator X s t ↔ G.IsVertexSeparator (Y ∪ X) s t := by
  simp [IsVertexSeparator, hs, ht]

/-- Separating after prior edge deletion is equivalent to deleting the union at once. -/
theorem isEdgeSeparator_deleteEdges_iff :
    (G.deleteEdges D).IsEdgeSeparator F s t ↔ G.IsEdgeSeparator (D ∪ F) s t := by
  simp [IsEdgeSeparator]

/-- Set-to-set vertex separation after prior deletion is separation by the union. -/
theorem isVertexSetSeparator_deleteVerts_iff :
    (G.deleteVerts Y).IsVertexSetSeparator X A B ↔
      G.IsVertexSetSeparator (Y ∪ X) A B := by
  simp [IsVertexSetSeparator]

/-- Set-to-set edge separation after prior deletion is separation by the union. -/
theorem isEdgeSetSeparator_deleteEdges_iff :
    (G.deleteEdges D).IsEdgeSetSeparator F A B ↔ G.IsEdgeSetSeparator (D ∪ F) A B := by
  simp [IsEdgeSetSeparator]

end Graph
