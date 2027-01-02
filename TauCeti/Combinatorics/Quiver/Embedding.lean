/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Covering
import Mathlib.Data.Sigma.Basic

/-!
# Embeddings of quivers

A `TauCeti.QuiverEmbedding` models a subquiver, which need not be full, by a prefunctor injective
on vertices and on each set of arrows. Its vertex fibers have at most one point; this lets
constructions such as extension by zero index their values over a vertex without choosing a
preimage.

`TauCeti.QuiverEmbedding.ofHomEquiv` fixes the vertices and relabels the arrows by a family of
equivalences, even when the two arrow types live in different universes.
-/

public section

namespace TauCeti

universe v w v' w'

/-- A prefunctor injective on vertices and on arrows between each pair of vertices. Its image is a
subquiver that need not be full. -/
structure QuiverEmbedding (Q' : Type v') [Quiver.{w'} Q'] (Q : Type v) [Quiver.{w} Q] extends
    Prefunctor Q' Q where
  /-- The embedding is injective on vertices. -/
  obj_injective : Function.Injective obj
  /-- The embedding is injective on the arrows between each pair of vertices. -/
  map_injective {a b : Q'} : Function.Injective (map : (a ⟶ b) → (obj a ⟶ obj b))

namespace QuiverEmbedding

variable {Q' : Type v'} [Quiver.{w'} Q'] {Q : Type v} [Quiver.{w} Q] (φ : QuiverEmbedding Q' Q)

/-- Two quiver embeddings are equal when their vertex and arrow maps agree. -/
@[ext (iff := false)]
theorem ext {ψ : QuiverEmbedding Q' Q} (h_obj : ∀ u, φ.obj u = ψ.obj u)
    (h_map : ∀ (u u' : Q') (a : u ⟶ u'),
      φ.map a = Eq.recOn (h_obj u').symm (Eq.recOn (h_obj u).symm (ψ.map a))) : φ = ψ := by
  cases φ
  cases ψ
  congr
  exact Prefunctor.ext h_obj h_map

/-- An embedding is injective on outgoing arrows, including their targets. -/
theorem star_injective (i : Q') : Function.Injective (φ.toPrefunctor.star i) := by
  have h : φ.toPrefunctor.star i = Sigma.map (β₁ := fun j : Q' => i ⟶ j)
      (β₂ := fun j : Q => φ.obj i ⟶ j) φ.obj (fun _ => φ.map) := by rfl
  rw [h]
  exact φ.obj_injective.sigma_map fun _ => φ.map_injective

/-- An embedding is injective on incoming arrows, including their sources. -/
theorem costar_injective (i : Q') : Function.Injective (φ.toPrefunctor.costar i) := by
  have h : φ.toPrefunctor.costar i = Sigma.map (β₁ := fun j : Q' => j ⟶ i)
      (β₂ := fun j : Q => j ⟶ φ.obj i) φ.obj (fun _ => φ.map) := by rfl
  rw [h]
  exact φ.obj_injective.sigma_map fun _ => φ.map_injective

/-- The vertices of `Q'` over a vertex `v` of `Q`. There is at most one, since `φ` is injective
on vertices. -/
abbrev Fiber (v : Q) : Type v' := {u : Q' // φ.obj u = v}

/-- Each vertex fiber of an embedding contains at most one point. -/
instance (v : Q) : Subsingleton (φ.Fiber v) :=
  ⟨fun a b ↦ Subtype.ext (φ.obj_injective (a.property.trans b.property.symm))⟩

/-- Equivalences of the arrow types for each ordered pair of vertices give a quiver embedding
that fixes every vertex. The two quivers may have arrows in different universes. -/
@[expose, simps obj map]
def ofHomEquiv {V : Type v} {q : Quiver.{w} V} {q' : Quiver.{w'} V}
    (e : ∀ a b : V, q.Hom a b ≃ q'.Hom a b) : @QuiverEmbedding V q V q' :=
  @QuiverEmbedding.mk V q V q' (@Prefunctor.mk V q V q' (fun a ↦ a) fun {a b} ↦ e a b)
    Function.injective_id fun {a b} ↦ (e a b).injective

end QuiverEmbedding

end TauCeti
