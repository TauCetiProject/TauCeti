/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ordered embeddings of ordered graphs

An *ordered graph* is a simple graph on an ordered vertex type. This file defines the embeddings
between ordered graphs, `SimpleGraph.OrdEmb A B`: the maps that are strictly increasing and are
embeddings of `A` onto an induced subgraph of `B`. They are the embeddings for which finite
linearly ordered graphs form a Ramsey class.

A finite graph with a map from its vertices to a linear order can be reindexed by some `Fin m` so
that the map becomes monotone (`SimpleGraph.exists_iso_fin_monotone_comp`).

## Main definitions

* `SimpleGraph.OrdEmb A B`: the ordered embeddings of `A` in `B`.
* `SimpleGraph.OrdEmb.refl`, `SimpleGraph.OrdEmb.comp`: identity and composition.
* `SimpleGraph.OrdEmb.toOrderEmbedding`: the underlying order embedding, for a linearly ordered
  source.
-/

public section

namespace SimpleGraph

variable {U V W X : Type*} [Preorder U] [Preorder V] [Preorder W] [Preorder X]
  {A : SimpleGraph U} {B : SimpleGraph V} {C : SimpleGraph W} {D : SimpleGraph X}

/-- The *ordered embeddings* of a graph `A` in a graph `B`, both on ordered vertex types: the
strictly increasing embeddings of `A` onto an induced subgraph of `B`. -/
structure OrdEmb (A : SimpleGraph U) (B : SimpleGraph V) where
  /-- The underlying embedding onto an induced subgraph. -/
  toEmbedding : A ↪g B
  /-- An ordered embedding is strictly increasing. Use `SimpleGraph.OrdEmb.strictMono`. -/
  strictMono' : StrictMono toEmbedding

namespace OrdEmb

instance : FunLike (OrdEmb A B) U V where
  coe f := f.toEmbedding
  coe_injective := by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    congr
    exact DFunLike.coe_injective h

@[simp]
theorem coe_toEmbedding (f : OrdEmb A B) : ⇑f.toEmbedding = f := (rfl)

@[simp]
theorem coe_mk (f : A ↪g B) (hf : StrictMono f) : ⇑(⟨f, hf⟩ : OrdEmb A B) = f := (rfl)

@[ext]
theorem ext {f g : OrdEmb A B} (h : ∀ v, f v = g v) : f = g := DFunLike.ext f g h

/-- An ordered embedding is strictly increasing. -/
theorem strictMono (f : OrdEmb A B) : StrictMono f := f.strictMono'

/-- An ordered embedding is injective. -/
theorem injective (f : OrdEmb A B) : Function.Injective f := f.toEmbedding.injective

/-- An ordered embedding preserves and reflects adjacency. -/
@[simp]
theorem map_adj_iff (f : OrdEmb A B) {v w : U} : B.Adj (f v) (f w) ↔ A.Adj v w :=
  f.toEmbedding.map_adj_iff

/-- Pulling `B` back along an ordered embedding of `A` gives `A`. -/
@[simp]
theorem comap_eq (f : OrdEmb A B) : B.comap f = A := f.toEmbedding.comap_eq

variable (A) in
/-- The identity as an ordered embedding. -/
protected def refl : OrdEmb A A := ⟨Embedding.refl, strictMono_id⟩

@[simp]
theorem refl_apply (v : U) : OrdEmb.refl A v = v := (rfl)

/-- The composite of two ordered embeddings. -/
def comp (g : OrdEmb B C) (f : OrdEmb A B) : OrdEmb A C :=
  ⟨g.toEmbedding.comp f.toEmbedding, g.strictMono.comp f.strictMono⟩

@[simp]
theorem coe_comp (g : OrdEmb B C) (f : OrdEmb A B) : ⇑(g.comp f) = g ∘ f := (rfl)

@[simp]
theorem toEmbedding_comp (g : OrdEmb B C) (f : OrdEmb A B) :
    (g.comp f).toEmbedding = g.toEmbedding.comp f.toEmbedding := (rfl)

@[simp]
theorem toEmbedding_refl : (OrdEmb.refl A).toEmbedding = Embedding.refl := (rfl)

theorem comp_apply (g : OrdEmb B C) (f : OrdEmb A B) (v : U) : g.comp f v = g (f v) := (rfl)

@[simp]
theorem comp_refl (f : OrdEmb A B) : f.comp (.refl A) = f := (rfl)

@[simp]
theorem refl_comp (f : OrdEmb A B) : (OrdEmb.refl B).comp f = f := (rfl)

theorem comp_assoc (h : OrdEmb C D) (g : OrdEmb B C) (f : OrdEmb A B) :
    (h.comp g).comp f = h.comp (g.comp f) := (rfl)

section LinearOrder

variable {U V : Type*} [LinearOrder U] [Preorder V] {A : SimpleGraph U} {B : SimpleGraph V}

/-- The order embedding of the vertices underlying an ordered embedding of a graph on a linearly
ordered vertex type. -/
def toOrderEmbedding (f : OrdEmb A B) : U ↪o V := .ofStrictMono f f.strictMono

@[simp]
theorem coe_toOrderEmbedding (f : OrdEmb A B) : ⇑f.toOrderEmbedding = f := (rfl)

/-- An ordered embedding of a graph on a linearly ordered vertex type preserves and
reflects `<`. -/
@[simp]
theorem lt_iff_lt (f : OrdEmb A B) {v w : U} : f v < f w ↔ v < w := f.strictMono.lt_iff_lt

/-- An ordered embedding of a graph on a linearly ordered vertex type preserves and
reflects `≤`. -/
@[simp]
theorem le_iff_le (f : OrdEmb A B) {v w : U} : f v ≤ f w ↔ v ≤ w := f.strictMono.le_iff_le

end LinearOrder

end OrdEmb

/-- A finite graph with a map `π` from its vertices to a linear order is isomorphic to a graph on
some `Fin m`, along an isomorphism that makes `π` monotone. -/
theorem exists_iso_fin_monotone_comp {U P : Type*} [Finite U] [LinearOrder P]
    (G : SimpleGraph U) (π : U → P) :
    ∃ (m : ℕ) (C : SimpleGraph (Fin m)) (ψ : C ≃g G), Monotone (π ∘ ψ) := by
  have := Fintype.ofFinite U
  let e := (G.overFinIso rfl).symm
  exact ⟨_, _, (Iso.comap (Tuple.sort (π ∘ e)) _).trans e, Tuple.monotone_sort (π ∘ e)⟩

end SimpleGraph
