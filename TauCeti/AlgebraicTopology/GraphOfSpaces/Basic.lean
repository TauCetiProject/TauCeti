/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Basic
public import TauCeti.Topology.Homeomorph.Cast
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Graphs of spaces

A graph of spaces attaches a topological space to each vertex and each geometric edge of a
Serre graph, with a continuous map from the edge space to the terminal vertex for each dart.
The source map is obtained from the reversed dart. In particular, both directions of an edge
use the same edge space even for a loop.

We define maps over a fixed graph, the pullback along a morphism of graphs, in particular the
restriction to a reversal-closed set of darts, and the graphs of spaces used to form geometric
realizations, double mapping cylinders and mapping tori.

The indexing follows `TauCeti.GraphOfGroups` in
`TauCeti.GroupTheory.GraphOfGroups.Basic` (the dependent boundary-map construction is adapted
to continuous maps from Tau Ceti revision `012350b5bfd4ca782f9615a05268d708bc6d45c1`).
For graphs of spaces see Leary–Stancu, *Realising fusion systems*,
arXiv:math/0701892v1, §6.1.
-/

public section

namespace TauCeti

universe u v w x u' v' w' x' w'' x''

/-- A graph of spaces over a Serre graph. A dart and its reverse share one edge space, and each
dart has a continuous attaching map into the space of its terminal vertex. -/
structure GraphOfSpaces (Γ : SerreGraph.{u, v}) where
  /-- The space at a vertex. -/
  vertexSpace : Γ.V → Type w
  /-- The topologies of the vertex spaces. -/
  [instTopVertexSpace : ∀ a, TopologicalSpace (vertexSpace a)]
  /-- The space at a geometric edge. -/
  edgeSpace : Γ.GeomEdge → Type x
  /-- The topologies of the edge spaces. -/
  [instTopEdgeSpace : ∀ y, TopologicalSpace (edgeSpace y)]
  /-- The attaching map to the terminal vertex of a dart. -/
  ω : ∀ e : Γ.E, C(edgeSpace (Γ.toGeomEdge e), vertexSpace (Γ.tgt e))

namespace GraphOfSpaces

attribute [instance] instTopVertexSpace instTopEdgeSpace

variable {Γ : SerreGraph.{u, v}} (X : GraphOfSpaces.{u, v, w, x} Γ)

/-- The identification of the edge space of a dart with that of its reverse. -/
def edgeCast (e : Γ.E) :
    X.edgeSpace (Γ.toGeomEdge e) ≃ₜ X.edgeSpace (Γ.toGeomEdge (Γ.rev e)) :=
  Homeomorph.cast X.edgeSpace (Γ.toGeomEdge_rev e).symm

theorem edgeCast_apply (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e)) :
    X.edgeCast e p = cast (congrArg X.edgeSpace (Γ.toGeomEdge_rev e).symm) p :=
  Homeomorph.cast_apply ..

/-- The attaching map into the source vertex, obtained from the terminal map of the reverse. -/
def α (e : Γ.E) : C(X.edgeSpace (Γ.toGeomEdge e), X.vertexSpace (Γ.src e)) :=
  (Homeomorph.cast X.vertexSpace (Γ.tgt_rev e)).toContinuousMap.comp
    ((X.ω (Γ.rev e)).comp (X.edgeCast e).toContinuousMap)

theorem α_apply (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e)) :
    X.α e p = cast (congrArg X.vertexSpace (Γ.tgt_rev e)) (X.ω (Γ.rev e) (X.edgeCast e p)) :=
  Homeomorph.cast_apply ..

/-- The terminal attaching map of the reverse agrees with the source attaching map,
transported to the reverse dart's terminal vertex. -/
theorem ω_rev_edgeCast (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e)) :
    X.ω (Γ.rev e) (X.edgeCast e p) =
      cast (congrArg X.vertexSpace (Γ.tgt_rev e).symm) (X.α e p) := by
  rw [X.α_apply, cast_cast, cast_eq]

/-- The source attaching map of a reversed dart is the terminal attaching map of the dart,
with the edge spaces identified by reversal. -/
@[simp] theorem α_rev_edgeCast (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e)) :
    X.α (Γ.rev e) (X.edgeCast e p) = X.ω e p := by
  simp only [α_apply, edgeCast_apply, cast_cast]
  have := Γ.rev_rev e
  refine eq_of_heq ((cast_heq _ _).trans ?_)
  congr! (transparency := .default)
  exact cast_heq _ _

variable {X} {Y : GraphOfSpaces.{u, v, w', x'} Γ} {Z : GraphOfSpaces.{u, v, w'', x''} Γ}

/-- A morphism over a fixed Serre graph, with continuous vertex and edge maps commuting with
the attaching maps. -/
@[ext] structure Hom (X : GraphOfSpaces.{u, v, w, x} Γ)
    (Y : GraphOfSpaces.{u, v, w', x'} Γ) where
  /-- The continuous maps on the vertex spaces. -/
  vertexMap : ∀ a, C(X.vertexSpace a, Y.vertexSpace a)
  /-- The continuous maps on the geometric edge spaces. -/
  edgeMap : ∀ y, C(X.edgeSpace y, Y.edgeSpace y)
  /-- The maps commute with the terminal attaching maps. -/
  map_ω (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e)) :
    vertexMap (Γ.tgt e) (X.ω e p) = Y.ω e (edgeMap (Γ.toGeomEdge e) p)

namespace Hom

/-- A morphism commutes with the identification of the edge space under reversal. -/
theorem map_edgeCast (f : Hom X Y) (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e)) :
    f.edgeMap _ (X.edgeCast e p) = Y.edgeCast e (f.edgeMap _ p) := by
  simp only [edgeCast_apply, eq_cast_iff_heq]
  have := Γ.toGeomEdge_rev e
  congr!
  exact cast_heq _ _

/-- A morphism also commutes with the source attaching maps. -/
theorem map_α (f : Hom X Y) (e : Γ.E) (p : X.edgeSpace (Γ.toGeomEdge e)) :
    f.vertexMap (Γ.src e) (X.α e p) = Y.α e (f.edgeMap (Γ.toGeomEdge e) p) := by
  rw [X.α_apply, Y.α_apply, ← f.map_edgeCast, ← f.map_ω]
  apply eq_cast_iff_heq.mpr
  have := (Γ.tgt_rev e).symm
  congr!
  exact cast_heq _ _

/-- The identity morphism of a graph of spaces. -/
def id (X : GraphOfSpaces.{u, v, w, x} Γ) : Hom X X where
  vertexMap a := ContinuousMap.id (X.vertexSpace a)
  edgeMap y := ContinuousMap.id (X.edgeSpace y)
  map_ω _ _ := rfl

@[simp] theorem id_vertexMap (a : Γ.V) : (id X).vertexMap a = ContinuousMap.id _ := (rfl)

@[simp] theorem id_edgeMap (y : Γ.GeomEdge) : (id X).edgeMap y = ContinuousMap.id _ := (rfl)

/-- Composition of morphisms over the same graph. -/
def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  vertexMap a := (g.vertexMap a).comp (f.vertexMap a)
  edgeMap y := (g.edgeMap y).comp (f.edgeMap y)
  map_ω e p := by simp only [ContinuousMap.comp_apply, f.map_ω, g.map_ω]

@[simp] theorem comp_vertexMap (g : Hom Y Z) (f : Hom X Y) (a : Γ.V) :
    (g.comp f).vertexMap a = (g.vertexMap a).comp (f.vertexMap a) := (rfl)

@[simp] theorem comp_edgeMap (g : Hom Y Z) (f : Hom X Y) (y : Γ.GeomEdge) :
    (g.comp f).edgeMap y = (g.edgeMap y).comp (f.edgeMap y) := (rfl)

@[simp] theorem id_comp (f : Hom X Y) : (id Y).comp f = f := by ext <;> simp

@[simp] theorem comp_id (f : Hom X Y) : f.comp (id X) = f := by ext <;> simp

theorem comp_assoc {W : GraphOfSpaces Γ} (h : Hom Z W) (g : Hom Y Z) (f : Hom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext <;> simp [ContinuousMap.comp_assoc]

end Hom

variable (X)

section Comap

variable {Δ : SerreGraph.{u', v'}} (φ : Δ.Hom Γ)

/-- The pullback of a graph of spaces along a morphism of Serre graphs: the space at a vertex or
geometric edge is the space at its image. An edge space is indexed by its image in the original
graph. -/
@[expose, instance_reducible] def comap : GraphOfSpaces.{u', v', w, x} Δ where
  vertexSpace a := X.vertexSpace (φ.mapV a)
  edgeSpace y := X.edgeSpace
    (SerreGraph.GeomEdge.lift Δ (fun e => Γ.toGeomEdge (φ.mapE e))
      (fun e => φ.map_rev e ▸ Γ.toGeomEdge_rev (φ.mapE e)) y)
  ω e := (Homeomorph.cast X.vertexSpace (φ.map_tgt Δ e)).toContinuousMap.comp
    ((X.ω (φ.mapE e)).comp (Homeomorph.cast X.edgeSpace
      (SerreGraph.GeomEdge.lift_toGeomEdge _ _ _ e)).toContinuousMap)

/-- The edge space of a dart in a pullback is the edge space of the image dart. -/
def comapEdgeHomeomorph (e : Δ.E) :
    (X.comap φ).edgeSpace (Δ.toGeomEdge e) ≃ₜ X.edgeSpace (Γ.toGeomEdge (φ.mapE e)) :=
  Homeomorph.cast X.edgeSpace (SerreGraph.GeomEdge.lift_toGeomEdge _ _ _ e)

theorem comapEdgeHomeomorph_apply (e : Δ.E) (p : (X.comap φ).edgeSpace (Δ.toGeomEdge e)) :
    X.comapEdgeHomeomorph φ e p =
      cast (congrArg X.edgeSpace (SerreGraph.GeomEdge.lift_toGeomEdge _ _ _ e)) p :=
  Homeomorph.cast_apply ..

/-- The terminal attaching map of a pullback is that of the image dart. -/
theorem comap_ω_apply (e : Δ.E) (p : (X.comap φ).edgeSpace (Δ.toGeomEdge e)) :
    (X.comap φ).ω e p = cast (congrArg X.vertexSpace (φ.map_tgt Δ e))
      (X.ω (φ.mapE e) (X.comapEdgeHomeomorph φ e p)) :=
  Homeomorph.cast_apply ..

/-- The identification of the edge spaces of a dart and its image commutes with reversal. -/
theorem comapEdgeHomeomorph_edgeCast (e : Δ.E) (p : (X.comap φ).edgeSpace (Δ.toGeomEdge e)) :
    X.comapEdgeHomeomorph φ (Δ.rev e) ((X.comap φ).edgeCast e p) =
      cast (congrArg (fun d => X.edgeSpace (Γ.toGeomEdge d)) (φ.map_rev e).symm)
        (X.edgeCast (φ.mapE e) (X.comapEdgeHomeomorph φ e p)) := by
  simp only [comapEdgeHomeomorph_apply, edgeCast_apply, cast_cast]

/-- The source attaching map of a pullback is that of the image dart. -/
theorem comap_α_apply (e : Δ.E) (p : (X.comap φ).edgeSpace (Δ.toGeomEdge e)) :
    (X.comap φ).α e p = cast (congrArg X.vertexSpace (φ.map_src e))
      (X.α (φ.mapE e) (X.comapEdgeHomeomorph φ e p)) := by
  have hω {d f : Γ.E} (h : d = f) (q : X.edgeSpace (Γ.toGeomEdge d)) :
      X.ω f (cast (congrArg (fun d => X.edgeSpace (Γ.toGeomEdge d)) h) q) =
        cast (congrArg (fun d => X.vertexSpace (Γ.tgt d)) h) (X.ω d q) := by
    subst h
    rfl
  rw [α_apply, comap_ω_apply, comapEdgeHomeomorph_edgeCast, hω (φ.map_rev e).symm, X.α_apply]
  simp only [cast_cast]

end Comap

/-- Restrict to a reversal-closed set of darts, keeping all vertex spaces: the pullback along the
inclusion of the restricted graph. -/
@[expose, instance_reducible] def restrict (S : Set Γ.E) (hS : ∀ e ∈ S, Γ.rev e ∈ S) :
    GraphOfSpaces.{u, v, w, x} (Γ.restrict S hS) :=
  X.comap (Γ.restrictInclusion S hS)

@[simp] theorem restrict_ω_apply (S : Set Γ.E) (hS : ∀ e ∈ S, Γ.rev e ∈ S)
    (e : (Γ.restrict S hS).E)
    (p : (X.restrict S hS).edgeSpace ((Γ.restrict S hS).toGeomEdge e)) :
    (X.restrict S hS).ω e p =
      X.ω e.val (X.comapEdgeHomeomorph (Γ.restrictInclusion S hS) e p) :=
  (X.comap_ω_apply _ e p).trans (cast_eq _ _)

@[simp] theorem restrict_α_apply (S : Set Γ.E) (hS : ∀ e ∈ S, Γ.rev e ∈ S)
    (e : (Γ.restrict S hS).E)
    (p : (X.restrict S hS).edgeSpace ((Γ.restrict S hS).toGeomEdge e)) :
    (X.restrict S hS).α e p =
      X.α e.val (X.comapEdgeHomeomorph (Γ.restrictInclusion S hS) e p) :=
  (X.comap_α_apply _ e p).trans (cast_eq _ _)

/-- The graph with a one-point space at every vertex and geometric edge. -/
@[expose, instance_reducible] def points (Γ : SerreGraph.{u, v}) :
    GraphOfSpaces.{u, v, 0, 0} Γ where
  vertexSpace _ := PUnit
  edgeSpace _ := PUnit
  ω _ := ContinuousMap.id PUnit

/-- Collapse all vertex and edge spaces to points over the same graph. -/
def collapse : Hom X (points Γ) where
  vertexMap _ := ContinuousMap.const _ PUnit.unit
  edgeMap _ := ContinuousMap.const _ PUnit.unit
  map_ω _ _ := rfl

@[simp] theorem collapse_vertexMap (a : Γ.V) :
    X.collapse.vertexMap a = ContinuousMap.const _ PUnit.unit := (rfl)

@[simp] theorem collapse_edgeMap (y : Γ.GeomEdge) :
    X.collapse.edgeMap y = ContinuousMap.const _ PUnit.unit := (rfl)

section OneEdge

variable {A B : Type w} {C₀ : Type x}
  [instA : TopologicalSpace A] [instB : TopologicalSpace B] [TopologicalSpace C₀]

/-- The segment whose vertex spaces at `false` and `true` are `A` and `B`, with attaching
maps `f` and `g` to those vertices. Its total space is the double mapping cylinder. -/
@[expose, instance_reducible] def segment (f : C(C₀, A)) (g : C(C₀, B)) :
    GraphOfSpaces.{0, 0, w, x} SerreGraph.segment where
  vertexSpace b := cond b B A
  instTopVertexSpace b := Bool.rec (motive := fun b => TopologicalSpace (cond b B A)) instA instB b
  edgeSpace _ := C₀
  ω
    | false => g
    | true => f

variable (f : C(C₀, A)) (g : C(C₀, B))

@[simp] theorem segment_ω_false : (segment f g).ω false = g := (rfl)

@[simp] theorem segment_ω_true : (segment f g).ω true = f := (rfl)

/-- Reversing a segment dart acts trivially on the common edge space. -/
@[simp] theorem segment_edgeCast_apply (e : SerreGraph.segment.E) (p : C₀) :
    (segment f g).edgeCast e p = p := by
  rw [edgeCast_apply, cast_eq]

@[simp] theorem segment_α_false : (segment f g).α false = f := by
  ext p
  erw [α_apply, cast_eq, segment_edgeCast_apply]
  exact DFunLike.congr_fun (segment_ω_true f g) p

@[simp] theorem segment_α_true : (segment f g).α true = g := by
  ext p
  erw [α_apply, cast_eq, segment_edgeCast_apply]
  exact DFunLike.congr_fun (segment_ω_false f g) p

/-- The one-loop graph whose positive dart `((), true)` attaches by `f` at zero and `g` at one. -/
@[expose, instance_reducible] def loop (f g : C(C₀, A)) :
    GraphOfSpaces.{0, 0, w, x} (SerreGraph.rose Unit) where
  vertexSpace _ := A
  edgeSpace _ := C₀
  ω
    | (_, true) => g
    | (_, false) => f

variable (g' : C(C₀, A))

@[simp] theorem loop_ω_true : (loop f g').ω ((), true) = g' := (rfl)

@[simp] theorem loop_ω_false : (loop f g').ω ((), false) = f := (rfl)

/-- Reversing a loop dart acts trivially on the common edge space. -/
@[simp] theorem loop_edgeCast_apply (e : (SerreGraph.rose Unit).E) (p : C₀) :
    (loop f g').edgeCast e p = p := by
  rw [edgeCast_apply, cast_eq]

@[simp] theorem loop_α_true : (loop f g').α ((), true) = f := by
  ext p
  erw [α_apply, cast_eq, loop_edgeCast_apply]
  exact DFunLike.congr_fun (loop_ω_false f g') p

@[simp] theorem loop_α_false : (loop f g').α ((), false) = g' := by
  ext p
  erw [α_apply, cast_eq, loop_edgeCast_apply]
  exact DFunLike.congr_fun (loop_ω_true f g') p

end OneEdge

end GraphOfSpaces

end TauCeti
