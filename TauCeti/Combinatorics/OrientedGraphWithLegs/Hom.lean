/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.TendstoCofinite
public import TauCeti.Combinatorics.OrientedGraphWithLegs.Defs

/-!
# Morphisms of oriented graphs with legs

A morphism `f : G.Hom G'` of oriented graphs with legs maps vertices to vertices and edges to
edges so that the optional origin and end of every edge are carried to those of its image
(`Hom.map_src?`, `Hom.map_tgt?`). Equivalently, it sends relatively compact edges to relatively
compact edges compatibly with origins and ends (`Hom.src_compactEdge`, `Hom.tgt_compactEdge`), and
legs to legs with the same kind of recorded endpoint (`Hom.legEndpoint_leg`). These are the
morphisms along which the cohomology of graphs with legs is functorial.

A morphism is proper (`Hom.IsProper`) when every vertex and every edge has finitely many
preimages. Compactly supported cochains pull back only along proper morphisms: the line with
vertices `ℤ` maps onto the graph with one vertex and one loop, and the pullback of the cochain
supported at the vertex is the constant function `1` on `ℤ`.

See Colmez, Dospinescu and Nizioł, *Cohomologie des courbes analytiques p-adiques*, §1.2.
-/

public section

namespace TauCeti.OrientedGraphWithLegs

universe u₁ v₁ u₂ v₂ u₃ v₃

/-- A morphism of oriented graphs with legs: maps on vertices and on edges carrying the optional
origin and end of each edge to the optional origin and end of its image. Relatively compact edges
go to relatively compact edges and legs to legs (`Hom.mem_compactEdges_iff`). -/
@[ext]
structure Hom (G : OrientedGraphWithLegs.{u₁, v₁}) (G' : OrientedGraphWithLegs.{u₂, v₂}) where
  /-- The map on vertices. -/
  vertex : G.Vertex → G'.Vertex
  /-- The map on edges. -/
  edge : G.Edge → G'.Edge
  /-- The origin of the image of an edge is the image of its origin. -/
  map_src? (e : G.Edge) : G'.src? (edge e) = (G.src? e).map vertex
  /-- The end of the image of an edge is the image of its end. -/
  map_tgt? (e : G.Edge) : G'.tgt? (edge e) = (G.tgt? e).map vertex

attribute [simp] Hom.map_src? Hom.map_tgt?

namespace Hom

variable {G : OrientedGraphWithLegs.{u₁, v₁}} {G' : OrientedGraphWithLegs.{u₂, v₂}}
  {G'' : OrientedGraphWithLegs.{u₃, v₃}}

/-- The identity morphism of an oriented graph with legs. -/
@[expose, simps]
def id (G : OrientedGraphWithLegs.{u₁, v₁}) : G.Hom G where
  vertex v := v
  edge e := e
  map_src? e := by simp
  map_tgt? e := by simp

/-- The composite of two morphisms of oriented graphs with legs. -/
@[expose, simps]
def comp (g : G'.Hom G'') (f : G.Hom G') : G.Hom G'' where
  vertex := g.vertex ∘ f.vertex
  edge := g.edge ∘ f.edge
  map_src? e := by simp
  map_tgt? e := by simp

@[simp]
theorem id_comp (f : G.Hom G') : (Hom.id G').comp f = f := by
  rfl

@[simp]
theorem comp_id (f : G.Hom G') : f.comp (Hom.id G) = f := by
  rfl

theorem comp_assoc {G''' : OrientedGraphWithLegs} (h : G''.Hom G''') (g : G'.Hom G'')
    (f : G.Hom G') : (h.comp g).comp f = h.comp (g.comp f) := by
  rfl

variable (f : G.Hom G')

/-- A morphism sends an edge to a relatively compact edge exactly when the edge is relatively
compact; in other words, it sends legs to legs. -/
@[simp]
theorem mem_compactEdges_iff {e : G.Edge} : f.edge e ∈ G'.compactEdges ↔ e ∈ G.compactEdges := by
  simp [mem_compactEdges_iff_isSome]

/-- The map on relatively compact edges induced by a morphism. -/
@[expose]
def compactEdge (e : G.compactEdges) : G'.compactEdges :=
  ⟨f.edge e, f.mem_compactEdges_iff.mpr e.property⟩

@[simp]
theorem coe_compactEdge (e : G.compactEdges) : (f.compactEdge e : G'.Edge) = f.edge e := by
  rfl

/-- A morphism carries the origin of a relatively compact edge to the origin of its image. -/
@[simp]
theorem src_compactEdge (e : G.compactEdges) : G'.src (f.compactEdge e) = f.vertex (G.src e) := by
  have h := f.map_src? e
  rw [G'.src?_of_mem (f.mem_compactEdges_iff.mpr e.property), G.src?_of_mem e.property,
    Option.map_some, Option.some_inj] at h
  exact h

/-- A morphism carries the end of a relatively compact edge to the end of its image. -/
@[simp]
theorem tgt_compactEdge (e : G.compactEdges) : G'.tgt (f.compactEdge e) = f.vertex (G.tgt e) := by
  have h := f.map_tgt? e
  rw [G'.tgt?_of_mem (f.mem_compactEdges_iff.mpr e.property), G.tgt?_of_mem e.property,
    Option.map_some, Option.some_inj] at h
  exact h

/-- The map on legs induced by a morphism. -/
@[expose]
def leg (e : (↑G.compactEdgesᶜ : Type v₁)) : (↑G'.compactEdgesᶜ : Type v₂) :=
  ⟨f.edge e, fun h ↦ e.property (f.mem_compactEdges_iff.mp h)⟩

@[simp]
theorem coe_leg (e : (↑G.compactEdgesᶜ : Type v₁)) : (f.leg e : G'.Edge) = f.edge e := by
  rfl

/-- A morphism carries the recorded endpoint of a leg to that of its image, and an origin to an
origin and an end to an end. -/
@[simp]
theorem legEndpoint_leg (e : (↑G.compactEdgesᶜ : Type v₁)) :
    G'.legEndpoint (f.leg e) = (G.legEndpoint e).map f.vertex f.vertex := by
  have hs := f.map_src? e
  have ht := f.map_tgt? e
  rw [← coe_leg, src?_leg, src?_leg] at hs
  rw [← coe_leg, tgt?_leg, tgt?_leg] at ht
  cases h : G'.legEndpoint (f.leg e) <;> cases h' : G.legEndpoint e <;> simp_all

@[simp]
theorem id_compactEdge (e : G.compactEdges) : (Hom.id G).compactEdge e = e := by
  rfl

@[simp]
theorem comp_compactEdge (g : G'.Hom G'') (e : G.compactEdges) :
    (g.comp f).compactEdge e = g.compactEdge (f.compactEdge e) := by
  rfl

@[simp]
theorem id_leg (e : (↑G.compactEdgesᶜ : Type v₁)) : (Hom.id G).leg e = e := by
  rfl

@[simp]
theorem comp_leg (g : G'.Hom G'') (e : (↑G.compactEdgesᶜ : Type v₁)) :
    (g.comp f).leg e = g.leg (f.leg e) := by
  rfl

/-- A morphism of oriented graphs with legs is proper when every vertex and every edge has
finitely many preimages. Compactly supported cochains pull back along proper morphisms. -/
class IsProper : Prop where
  /-- Every vertex has finitely many preimages. -/
  tendstoCofinite_vertex : Filter.TendstoCofinite f.vertex
  /-- Every edge has finitely many preimages. -/
  tendstoCofinite_edge : Filter.TendstoCofinite f.edge

attribute [instance] IsProper.tendstoCofinite_vertex IsProper.tendstoCofinite_edge

/-- A morphism is proper exactly when its fibres over vertices and over edges are finite. -/
theorem isProper_iff : f.IsProper ↔
    (∀ v, (f.vertex ⁻¹' {v}).Finite) ∧ ∀ e, (f.edge ⁻¹' {e}).Finite := by
  simp only [← Filter.tendstoCofinite_iff_finite_preimage_singleton]
  exact ⟨fun h ↦ ⟨h.tendstoCofinite_vertex, h.tendstoCofinite_edge⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A morphism that is injective on vertices and on edges is proper. -/
theorem IsProper.of_injective (hv : Function.Injective f.vertex)
    (he : Function.Injective f.edge) : f.IsProper :=
  ⟨Filter.tendstoCofinite_of_injective hv, Filter.tendstoCofinite_of_injective he⟩

/-- Every morphism out of a graph with finitely many vertices and edges is proper. -/
instance [Finite G.Vertex] [Finite G.Edge] : f.IsProper :=
  ⟨inferInstance, inferInstance⟩

instance : (Hom.id G).IsProper :=
  ⟨Filter.TendstoCofinite.id, Filter.TendstoCofinite.id⟩

instance (g : G'.Hom G'') [f.IsProper] [g.IsProper] : (g.comp f).IsProper :=
  ⟨Filter.TendstoCofinite.comp f.vertex g.vertex, Filter.TendstoCofinite.comp f.edge g.edge⟩

end Hom

end TauCeti.OrientedGraphWithLegs
