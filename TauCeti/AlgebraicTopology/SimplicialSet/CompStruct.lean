/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.Vertex

/-!
# Edges and composition triangles: functoriality, vertices, extensionality and restriction

A composition triangle `SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂` in a simplicial set `X` is a
`2`-simplex of `X` with edges `e₀₁ : x₀ ⟶ x₁`, `e₁₂ : x₁ ⟶ x₂` and `e₀₂ : x₀ ⟶ x₂`. This file
supplements Mathlib's API for edges and composition triangles: maps of simplicial sets act
functorially on edges, and the three vertices of the `2`-simplex underlying a composition triangle
are `x₀`, `x₁` and `x₂`. A composition triangle together with its first and long edges is
determined by its `2`-simplex. Identity edges and inverse structures restrict to subcomplexes when
the required simplices belong to them. Edges and composition triangles of a product `X ⊗ Y` are
formed componentwise. Three edges forming a triangle glue to a map `∂Δ[2] ⟶ X`, and composition
triangles are its extensions to `Δ[2]`.

## Main results

* `SSet.Edge.map_id_hom`, `SSet.Edge.map_comp`: the image of an edge under an identity and under a
  composite.
* `SSet.Edge.map_map_edge_of_comp_eq`: when `f ≫ g = h`, the image of an edge under `f` and then
  `g` has the same `1`-simplex as its image under `h`.
* `SSet.Edge.exists_map_edge_eq_of_isPullback`: in a pullback square, an edge of one side and an
  edge of the other with the same image in the base lift to an edge of the pullback.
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
* `SSet.Edge.boundaryTriangle`: the map `∂Δ[2] ⟶ X` given by a triangle of edges.
* `SSet.Edge.nonempty_compStruct_iff_exists_extension`: a composition triangle is an extension of
  this map to `Δ[2]`.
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

namespace SSet.Edge

variable {X Y : SSet.{u}} {x₀ x₁ x₂ : X _⦋0⦌} (e₀₁ : Edge x₀ x₁) (e₁₂ : Edge x₁ x₂)
  (e₀₂ : Edge x₀ x₂)

/-- The edges of a triangle are compatible faces of `∂Δ[2]`. -/
private lemma isCompatible_triangle : boundary.IsCompatible
    (fun j ↦ yonedaEquiv.symm ((![e₁₂.edge, e₀₂.edge, e₀₁.edge] : Fin 3 → X _⦋1⦌) j)) := by
  rw [boundary.isCompatible_iff]
  intro j k hjk
  apply yonedaEquiv.injective
  simp only [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
  fin_cases j <;> fin_cases k <;> simp at hjk
  · exact e₁₂.tgt_eq.trans e₀₂.tgt_eq.symm
  · exact e₁₂.src_eq.trans e₀₁.tgt_eq.symm
  · exact e₀₂.src_eq.trans e₀₁.src_eq.symm

/-- The map `∂Δ[2] ⟶ X` given by the edges `e₀₁ : x₀ ⟶ x₁`, `e₁₂ : x₁ ⟶ x₂` and `e₀₂ : x₀ ⟶ x₂` of
a triangle. -/
noncomputable def boundaryTriangle : (∂Δ[2] : SSet) ⟶ X :=
  (isCompatible_triangle e₀₁ e₁₂ e₀₂).desc

/-- The face of `SSet.Edge.boundaryTriangle` opposite to the vertex `0` is `e₁₂`. -/
@[reassoc (attr := simp)]
lemma ι_zero_comp_boundaryTriangle :
    boundary.ι 0 ≫ boundaryTriangle e₀₁ e₁₂ e₀₂ = yonedaEquiv.symm e₁₂.edge :=
  (isCompatible_triangle e₀₁ e₁₂ e₀₂).ι_desc 0

/-- The face of `SSet.Edge.boundaryTriangle` opposite to the vertex `1` is `e₀₂`. -/
@[reassoc (attr := simp)]
lemma ι_one_comp_boundaryTriangle :
    boundary.ι 1 ≫ boundaryTriangle e₀₁ e₁₂ e₀₂ = yonedaEquiv.symm e₀₂.edge :=
  (isCompatible_triangle e₀₁ e₁₂ e₀₂).ι_desc 1

/-- The face of `SSet.Edge.boundaryTriangle` opposite to the vertex `2` is `e₀₁`. -/
@[reassoc (attr := simp)]
lemma ι_two_comp_boundaryTriangle :
    boundary.ι 2 ≫ boundaryTriangle e₀₁ e₁₂ e₀₂ = yonedaEquiv.symm e₀₁.edge :=
  (isCompatible_triangle e₀₁ e₁₂ e₀₂).ι_desc 2

/-- The vertices of `SSet.Edge.boundaryTriangle` are `x₀`, `x₁` and `x₂`. -/
lemma boundaryTriangle_app_vertex (i : Fin 3) :
    (boundaryTriangle e₀₁ e₁₂ e₀₂).app _ (boundary.vertex 1 i) = ![x₀, x₁, x₂] i := by
  have h (l : Fin 3) (p : Fin 2) :
      (boundaryTriangle e₀₁ e₁₂ e₀₂).app _ (boundary.vertex 1 (l.succAbove p)) =
        X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ p).op
          (yonedaEquiv (boundary.ι l ≫ boundaryTriangle e₀₁ e₁₂ e₀₂)) := by
    rw [← boundary.map_const_yonedaEquiv_ι, NatTrans.naturality_apply, ← yonedaEquiv_comp]
  fin_cases i
  · refine (h 1 0).trans ?_
    rw [ι_one_comp_boundaryTriangle, Equiv.apply_symm_apply, ← SimplexCategory.δ_one_eq_const]
    exact e₀₂.src_eq
  · refine (h 0 0).trans ?_
    rw [ι_zero_comp_boundaryTriangle, Equiv.apply_symm_apply, ← SimplexCategory.δ_one_eq_const]
    exact e₁₂.src_eq
  · refine (h 0 1).trans ?_
    rw [ι_zero_comp_boundaryTriangle, Equiv.apply_symm_apply, ← SimplexCategory.δ_zero_eq_const]
    exact e₁₂.tgt_eq

/-- The image of a triangle of edges under a map `q` is the triangle of the image edges. -/
lemma boundaryTriangle_comp (q : X ⟶ Y) : boundaryTriangle e₀₁ e₁₂ e₀₂ ≫ q =
    boundaryTriangle (e₀₁.map q) (e₁₂.map q) (e₀₂.map q) := by
  refine boundary.hom_ext fun j ↦ ?_
  fin_cases j <;> simp [yonedaEquiv_symm_comp]

variable {e₀₁ e₁₂ e₀₂} in
/-- A triangle of edges is filled by a composition triangle exactly when the map
`∂Δ[2] ⟶ X` it defines extends to `Δ[2]`. -/
lemma nonempty_compStruct_iff_exists_extension : Nonempty (CompStruct e₀₁ e₁₂ e₀₂) ↔
    ∃ σ : Δ[2] ⟶ X, ∂Δ[2].ι ≫ σ = boundaryTriangle e₀₁ e₁₂ e₀₂ := by
  refine ⟨fun ⟨c⟩ ↦ ⟨yonedaEquiv.symm c.simplex, ?_⟩, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · refine ((boundary.eq_ι_comp_iff _ _).2 fun j ↦ ?_).symm
    fin_cases j <;> simp
  · have h := (boundary.eq_ι_comp_iff _ _).1 hσ.symm
    exact ⟨.mk (yonedaEquiv σ) (by simpa using (h 2).symm) (by simpa using (h 0).symm)
      (by simpa using (h 1).symm)⟩

end SSet.Edge
