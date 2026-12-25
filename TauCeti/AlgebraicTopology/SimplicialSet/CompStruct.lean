/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Vertex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Edges and composition triangles: functoriality, vertices, extensionality and restriction

A composition triangle `SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂` in a simplicial set `X` is a
`2`-simplex of `X` with edges `e₀₁ : x₀ ⟶ x₁`, `e₁₂ : x₁ ⟶ x₂` and `e₀₂ : x₀ ⟶ x₂`. This file
supplements Mathlib's API for edges and composition triangles: maps of simplicial sets act
functorially on edges, and the three vertices of the `2`-simplex underlying a composition triangle
are `x₀`, `x₁` and `x₂`. A composition triangle together with its first and long edges is
determined by its `2`-simplex. Identity edges and inverse structures restrict to subcomplexes when
the required simplices belong to them. Edges and composition triangles of a product `X ⊗ Y` are
formed componentwise.

## Main results

* `SSet.Edge.map_id_hom`, `SSet.Edge.map_comp`: the image of an edge under an identity and under a
  composite.
* `SSet.Edge.map_map_edge_of_comp_eq`: when `f ≫ g = h`, the image of an edge under `f` and then
  `g` has the same `1`-simplex as its image under `h`.
* `SSet.Edge.exists_map_edge_eq_of_isPullback`: in a pullback square, an edge of one side and an
  edge of the other with the same image in the base lift to an edge of the pullback.
* `SSet.Edge.exists_map_eq_of_isPullback`: the version with both endpoints given.
* `SSet.Edge.exists_map_eq_of_forall_app_eq`: a `1`-simplex is an edge between given vertices if its
  images under maps that are jointly injective on vertices are.
* `SSet.Edge.CompStruct.map_const_zero_simplex`: the vertex `0` of a composition triangle from
  `x₀` is `x₀`.
* `SSet.Edge.CompStruct.map_const_one_simplex`: the vertex `1` is `x₁`.
* `SSet.Edge.CompStruct.map_const_two_simplex`: the vertex `2` is `x₂`.
* `SSet.Edge.CompStruct.sigma_ext`: two composition triangles with the same last edge are equal,
  together with their first and long edges, when their `2`-simplices are.
* `SSet.Edge.InvStruct.toSubcomplex`: an inverse structure restricts when both inverse triangles
  lie in the subcomplex.
* `SSet.Edge.tensor`, `SSet.Edge.CompStruct.tensor`: the external products of edges and of
  composition triangles, valued in `X ⊗ Y`. They mirror Mathlib's `SSet.Truncated.Edge.tensor`
  and `SSet.Truncated.Edge.CompStruct.tensor` for `2`-truncated simplicial sets.
-/

public section

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace SSet.Edge

variable {X Y Z : SSet.{u}} {x y : X _⦋0⦌}

/-- The identity map of simplicial sets fixes every edge. -/
@[simp]
lemma map_id_hom (e : Edge x y) : e.map (𝟙 X) = e :=
  Edge.ext (by rw [map_edge, NatTrans.id_app, ConcreteCategory.id_apply])

/-- The image of an edge under a composite is its iterated image. -/
lemma map_comp (e : Edge x y) (f : X ⟶ Y) (g : Y ⟶ Z) : e.map (f ≫ g) = (e.map f).map g :=
  Edge.ext (by simp only [map_edge, NatTrans.comp_app, ConcreteCategory.comp_apply])

/-- When `f ≫ g = h`, the image of an edge under `f` and then `g` has the same `1`-simplex as its
image under `h`. -/
lemma map_map_edge_of_comp_eq (e : Edge x y) {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (hfg : f ≫ g = h) : ((e.map f).map g).edge = (e.map h).edge := by
  subst hfg
  rw [map_comp]

/-- In a pullback square with sides `t : X' ⟶ X`, `p' : X' ⟶ S'`, `p : X ⟶ S` and `b : S' ⟶ S`,
an edge `g` of `X` and an edge `e` of `S'` with the same image in `S`, starting at the images of a
vertex `x'` of `X'`, are the images of an edge of `X'` starting at `x'`. -/
lemma exists_map_edge_eq_of_isPullback {X X' S S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'}
    {p : X ⟶ S} {b : S' ⟶ S} (sq : IsPullback t p' p b) {x' : X' _⦋0⦌} {y : X _⦋0⦌}
    {s : S' _⦋0⦌} (g : Edge (t.app _ x') y) (e : Edge (p'.app _ x') s)
    (h : p.app _ g.edge = b.app _ e.edge) :
    ∃ (y' : X' _⦋0⦌) (f : Edge x' y'), (f.map t).edge = g.edge ∧ (f.map p').edge = e.edge := by
  let φ : Δ[1] ⟶ X' := sq.lift (yonedaEquiv.symm g.edge) (yonedaEquiv.symm e.edge)
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h])
  have hsrc : X'.δ 1 (yonedaEquiv φ) = x' := by
    apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, stdSimplex.δ_comp_yonedaEquiv_symm, g.src_eq,
        yonedaEquiv_symm_comp]
    · rw [Category.assoc, sq.lift_snd, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
        yonedaEquiv_symm_comp]
  refine ⟨_, Edge.mk (yonedaEquiv φ) hsrc rfl, ?_, ?_⟩
  · simp only [Edge.map_edge, Edge.mk_edge]
    rw [← yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  · simp only [Edge.map_edge, Edge.mk_edge]
    rw [← yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]

/-- If the maps `b i` are jointly injective on vertices, then a `1`-simplex whose images are given
edges between the images of `x` and `y` is an edge from `x` to `y`. -/
lemma exists_map_eq_of_forall_app_eq {ι : Type*} {B : SSet.{u}} {B' : ι → SSet.{u}}
    {b : ∀ i, B ⟶ B' i}
    (hb : ∀ v v' : B _⦋0⦌, (∀ i, (b i).app _ v = (b i).app _ v') → v = v') {x y : B _⦋0⦌}
    (e : ∀ i, Edge ((b i).app _ x) ((b i).app _ y))
    (h : ∃ s : B _⦋1⦌, ∀ i, (b i).app _ s = (e i).edge) :
    ∃ e' : Edge x y, ∀ i, e'.map (b i) = e i := by
  obtain ⟨s, hs⟩ := h
  exact ⟨.mk s (hb _ _ fun i ↦ by rw [δ_naturality_apply, hs, (e i).src_eq])
    (hb _ _ fun i ↦ by rw [δ_naturality_apply, hs, (e i).tgt_eq]), fun i ↦ Edge.ext (hs i)⟩

/-- Edges of a pullback between given vertices are given by pairs of edges with the same image. -/
lemma exists_map_eq_of_isPullback {B B₁ B₂ B₀ : SSet.{u}} {b₁ : B ⟶ B₁} {b₂ : B ⟶ B₂}
    {q₁ : B₁ ⟶ B₀} {q₂ : B₂ ⟶ B₀} (sq : IsPullback b₁ b₂ q₁ q₂) {x y : B _⦋0⦌}
    (e₁ : Edge (b₁.app _ x) (b₁.app _ y)) (e₂ : Edge (b₂.app _ x) (b₂.app _ y))
    (h : q₁.app _ e₁.edge = q₂.app _ e₂.edge) :
    ∃ e : Edge x y, e.map b₁ = e₁ ∧ e.map b₂ = e₂ := by
  obtain ⟨y', e, he₁, he₂⟩ := exists_map_edge_eq_of_isPullback sq e₁ e₂ h
  obtain rfl : y' = y := Limits.Types.ext_of_isPullback (sq.app _)
    (by rw [← (e.map b₁).tgt_eq, he₁, e₁.tgt_eq]) (by rw [← (e.map b₂).tgt_eq, he₂, e₂.tgt_eq])
  exact ⟨e, Edge.ext he₁, Edge.ext he₂⟩

end SSet.Edge

namespace SSet.Edge.CompStruct

variable {X : SSet.{u}} {x₀ x₁ x₂ : X _⦋0⦌} {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂}
  {e₀₂ : Edge x₀ x₂}

/-- The vertex `0` of a composition triangle from `x₀` is `x₀`. -/
@[simp]
lemma map_const_zero_simplex (c : CompStruct e₀₁ e₁₂ e₀₂) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op c.simplex = x₀ := by
  have h := map_const_map (SimplexCategory.δ 2).op c.simplex 0
  rw [← SimplicialObject.δ_def, c.d₂, ← SimplexCategory.δ_one_eq_const,
    ← SimplicialObject.δ_def, e₀₁.src_eq] at h
  exact h.symm

/-- The vertex `1` of a composition triangle through `x₁` is `x₁`. -/
@[simp]
lemma map_const_one_simplex (c : CompStruct e₀₁ e₁₂ e₀₂) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op c.simplex = x₁ := by
  have h := map_const_map (SimplexCategory.δ 2).op c.simplex 1
  rw [← SimplicialObject.δ_def, c.d₂, ← SimplexCategory.δ_zero_eq_const,
    ← SimplicialObject.δ_def, e₀₁.tgt_eq] at h
  exact h.symm

/-- The vertex `2` of a composition triangle to `x₂` is `x₂`. -/
@[simp]
lemma map_const_two_simplex (c : CompStruct e₀₁ e₁₂ e₀₂) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op c.simplex = x₂ := by
  have h := map_const_map (SimplexCategory.δ 0).op c.simplex 1
  rw [← SimplicialObject.δ_def, c.d₀, ← SimplexCategory.δ_zero_eq_const,
    ← SimplicialObject.δ_def, e₁₂.tgt_eq] at h
  exact h.symm

/-- Two composition triangles with last edge `e₁₂` are equal, together with their first and long
edges, when their `2`-simplices are. -/
lemma sigma_ext {e₀₁' : Edge x₀ x₁} {e₀₂' : Edge x₀ x₂} {c : CompStruct e₀₁ e₁₂ e₀₂}
    {c' : CompStruct e₀₁' e₁₂ e₀₂'} (e : c.simplex = c'.simplex) :
    (⟨e₀₁, e₀₂, c⟩ : Σ (f : Edge x₀ x₁) (h : Edge x₀ x₂), CompStruct f e₁₂ h) =
      ⟨e₀₁', e₀₂', c'⟩ := by
  obtain rfl : e₀₁ = e₀₁' := Edge.ext (by rw [← c.d₂, ← c'.d₂, e])
  obtain rfl : e₀₂ = e₀₂' := Edge.ext (by rw [← c.d₁, ← c'.d₁, e])
  obtain rfl : c = c' := ext e
  rfl

end SSet.Edge.CompStruct

namespace SSet.Edge

variable {X : SSet.{u}} {x₀ x₁ : X _⦋0⦌}

/-- Restricting an identity edge gives the identity of the restricted vertex. -/
lemma toSubcomplex_id_edge (A : X.Subcomplex) (x : (A : SSet) _⦋0⦌)
    (h : (id x.val).edge ∈ A.obj _) :
    ((id x.val).toSubcomplex A h).edge = (id x).edge := by
  apply Subtype.ext
  simp only [toSubcomplex_edge, id_edge]
  exact (σ_naturality_apply A.ι 0 x).symm

/-- Including an edge of a subcomplex and restricting it again recovers its simplex. -/
lemma toSubcomplex_map_ι_edge (A : X.Subcomplex) {a b : (A : SSet) _⦋0⦌}
    (e : Edge a b) (h : (e.map A.ι).edge ∈ A.obj _) :
    ((e.map A.ι).toSubcomplex A h).edge = e.edge := by
  rw [Edge.toSubcomplex_edge]
  exact Subtype.ext (Edge.map_edge e A.ι)

/-- An inverse structure restricts to a subcomplex when both inverse triangles belong to it. -/
def InvStruct.toSubcomplex {e : Edge x₀ x₁} (I : e.InvStruct) (A : X.Subcomplex)
    (he : e.edge ∈ A.obj _)
    (hη : I.homInvId.simplex ∈ A.obj _) (hε : I.invHomId.simplex ∈ A.obj _) :
    (e.toSubcomplex A he).InvStruct where
  -- The restricted endpoints agree because subtype membership proofs are irrelevant.
  inv := I.inv.toSubcomplex A (by rw [← I.homInvId.d₀]; exact A.map _ hη)
  homInvId := (I.homInvId.toSubcomplex A hη).ofEq (by simp only [Edge.toSubcomplex_edge])
    (by simp only [Edge.toSubcomplex_edge])
    (toSubcomplex_id_edge A ⟨x₀, by rw [← e.src_eq]; exact A.map _ he⟩ _)
  invHomId := (I.invHomId.toSubcomplex A hε).ofEq (by simp only [Edge.toSubcomplex_edge])
    (by simp only [Edge.toSubcomplex_edge])
    (toSubcomplex_id_edge A ⟨x₁, by rw [← e.tgt_eq]; exact A.map _ he⟩ _)

end SSet.Edge

namespace SSet.Edge

variable {X Y : SSet.{u}}

/-- The external product of edges: the edge of `X ⊗ Y` whose components are `e` and `e'`. This is
the simplicial-set form of Mathlib's `SSet.Truncated.Edge.tensor`. -/
@[expose]
def tensor {x₀ x₁ : X _⦋0⦌} (e : Edge x₀ x₁) {y₀ y₁ : Y _⦋0⦌} (e' : Edge y₀ y₁) :
    Edge (X := X ⊗ Y) (x₀, y₀) (x₁, y₁) :=
  Edge.mk (X := X ⊗ Y) (e.edge, e'.edge) (Prod.ext e.src_eq e'.src_eq)
    (Prod.ext e.tgt_eq e'.tgt_eq)

/-- The `1`-simplex of `e.tensor e'` is the pair of the `1`-simplices of `e` and `e'`. -/
@[simp]
lemma tensor_edge {x₀ x₁ : X _⦋0⦌} (e : Edge x₀ x₁) {y₀ y₁ : Y _⦋0⦌} (e' : Edge y₀ y₁) :
    (e.tensor e').edge = ((e.edge, e'.edge) : (X ⊗ Y) _⦋1⦌) :=
  rfl

/-- The external product of composition triangles: the composition triangle of `X ⊗ Y` whose
components are `hx` and `hy`. This is the simplicial-set form of Mathlib's
`SSet.Truncated.Edge.CompStruct.tensor`. -/
@[expose]
def CompStruct.tensor
    {x₀ x₁ x₂ : X _⦋0⦌} {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₀₂ : Edge x₀ x₂}
    (hx : CompStruct e₀₁ e₁₂ e₀₂)
    {y₀ y₁ y₂ : Y _⦋0⦌} {e'₀₁ : Edge y₀ y₁} {e'₁₂ : Edge y₁ y₂} {e'₀₂ : Edge y₀ y₂}
    (hy : CompStruct e'₀₁ e'₁₂ e'₀₂) :
    CompStruct (e₀₁.tensor e'₀₁) (e₁₂.tensor e'₁₂) (e₀₂.tensor e'₀₂) :=
  CompStruct.mk (X := X ⊗ Y) (hx.simplex, hy.simplex) (Prod.ext hx.d₂ hy.d₂)
    (Prod.ext hx.d₀ hy.d₀) (Prod.ext hx.d₁ hy.d₁)

/-- The `2`-simplex of `hx.tensor hy` is the pair of the `2`-simplices of `hx` and `hy`. -/
@[simp]
lemma CompStruct.tensor_simplex
    {x₀ x₁ x₂ : X _⦋0⦌} {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₀₂ : Edge x₀ x₂}
    (hx : CompStruct e₀₁ e₁₂ e₀₂)
    {y₀ y₁ y₂ : Y _⦋0⦌} {e'₀₁ : Edge y₀ y₁} {e'₁₂ : Edge y₁ y₂} {e'₀₂ : Edge y₀ y₂}
    (hy : CompStruct e'₀₁ e'₁₂ e'₀₂) :
    (hx.tensor hy).simplex = ((hx.simplex, hy.simplex) : (X ⊗ Y) _⦋2⦌) :=
  rfl

end SSet.Edge
