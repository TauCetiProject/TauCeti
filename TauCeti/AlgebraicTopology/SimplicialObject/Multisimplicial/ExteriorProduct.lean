/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.Multisimplicial.Diagonal
public import TauCeti.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Direction edges of exterior products

For a family `F` of simplicial objects indexed by `I`, its exterior product is
`Functor.pi F ⋙ Limits.Pi.functor I`. It sends a tuple of degrees `a` to the product
of the objects `(F i).obj (a i)`. Conditions on maps out of its diagonal often specify
the images of edges in a given direction. In the square `Δ[1] × Δ[1]`, for example,
these edges run parallel to a side or are degenerate.

In a category with `I`-indexed products, `multisimplicialDiagonalPiIso` identifies the
diagonal with the product of the factors. For a map to a constant degree tuple,
`map_comp_piObjIso_inv_comp_π` computes each projection. With decidable equality on `I`,
`map_directionEdgeMap_comp_piObjIso_inv_comp_π_self` keeps the edge in direction `i` and
`map_directionEdgeMap_comp_piObjIso_inv_comp_π_of_ne` gives a degeneracy at each `j ≠ i`.
For simplicial sets, `π_app_piObjIso_inv_map_directionEdgeMap_self` and
`π_app_piObjIso_inv_map_directionEdgeMap_of_ne` give these formulas on elements.

## References

* Y. Liu and W. Zheng, *Enhanced six operations and base change theorem for higher
  Artin stacks*, arXiv:1211.5948v4, Proposition 2.2.4 and Remark 2.2.5 for the
  direction conditions on edges and squares.
* `CategoryTheory.Limits.piObjIso_hom_naturality` for the comparison of products.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace CategoryTheory.SimplicialObject

universe u v w

variable {I : Type u} {C : Type v} [Category.{w} C] [HasProductsOfShape I C]

/-- The diagonal of the exterior product of a family of simplicial objects is
isomorphic to their product when the target admits products of this shape. -/
noncomputable def multisimplicialDiagonalPiIso (F : I → SimplicialObject C) :
    (multisimplicialDiagonal I C).obj (Functor.pi F ⋙ Limits.Pi.functor I) ≅ ∏ᶜ F := by
  refine Iso.symm (NatIso.ofComponents (piObjIso F) ?_)
  intro m n f
  rw [multisimplicialDiagonal_obj_map]
  -- The exterior product takes a constant tuple of maps to their product.
  exact piObjIso_hom_naturality F f

/-- In degree `n` the comparison assembles a tuple into a simplex of the product. -/
@[simp]
lemma multisimplicialDiagonalPiIso_hom_app (F : I → SimplicialObject C)
    (n : SimplexCategoryᵒᵖ) :
    (multisimplicialDiagonalPiIso F).hom.app n = (piObjIso F n).inv := by
  rw [multisimplicialDiagonalPiIso, Iso.symm_hom, ← Iso.app_inv]
  -- The component law needs the diagonal on a constant tuple to unfold to a pointwise
  -- product. This equality is not visible at the transparency used by rw.
  erw [NatIso.ofComponents.app]

/-- In degree `n` the inverse comparison evaluates a simplex in each factor. -/
@[simp]
lemma multisimplicialDiagonalPiIso_inv_app (F : I → SimplicialObject C)
    (n : SimplexCategoryᵒᵖ) :
    (multisimplicialDiagonalPiIso F).inv.app n = (piObjIso F n).hom := by
  rw [multisimplicialDiagonalPiIso, Iso.symm_inv, ← Iso.app_hom]
  -- The component law needs the diagonal on a constant tuple to unfold to a pointwise
  -- product. This equality is not visible at the transparency used by rw.
  erw [NatIso.ofComponents.app]

/-- Projecting the assembled simplex to factor `j` recovers the corresponding coordinate. -/
@[reassoc (attr := simp↓)]
lemma multisimplicialDiagonalPiIso_hom_app_comp_π (F : I → SimplicialObject C)
    (n : SimplexCategoryᵒᵖ) (j : I) :
    (multisimplicialDiagonalPiIso F).hom.app n ≫ (Limits.Pi.π F j).app n =
      Limits.Pi.π (fun k ↦ (F k).obj n) j := by
  rw [multisimplicialDiagonalPiIso_hom_app]
  -- The diagonal evaluated at n is the product over the constant degree tuple.
  exact piObjIso_inv_comp_π F n j

/-- Coordinate `j` of the inverse comparison is the degree-`n` product projection. -/
@[reassoc (attr := simp↓)]
lemma multisimplicialDiagonalPiIso_inv_app_comp_π (F : I → SimplicialObject C)
    (n : SimplexCategoryᵒᵖ) (j : I) :
    (multisimplicialDiagonalPiIso F).inv.app n ≫ Limits.Pi.π (fun k ↦ (F k).obj n) j =
      (Limits.Pi.π F j).app n := by
  rw [multisimplicialDiagonalPiIso_inv_app]
  -- The diagonal evaluated at n is the product over the constant degree tuple.
  exact piObjIso_hom_comp_π F n j

/-- For any map to a constant degree tuple, projection after the diagonal comparison
applies the corresponding component map in the selected factor. -/
-- Use this for explicit rewrites. The direction-specific simp lemmas simplify further.
@[reassoc]
lemma map_comp_piObjIso_inv_comp_π (F : I → SimplicialObject C)
    {a : I → SimplexCategoryᵒᵖ} {n : SimplexCategoryᵒᵖ} (φ : a ⟶ fun _ ↦ n) (j : I) :
    (Functor.pi F ⋙ Limits.Pi.functor I).map φ ≫
        (piObjIso F n).inv ≫ (Limits.Pi.π F j).app n =
      Limits.Pi.π (fun k ↦ (F k).obj (a k)) j ≫ (F j).map (φ j) := by
  rw [piObjIso_inv_comp_π]
  -- The exterior product acts by the product of the component maps.
  exact Limits.Pi.map_π (fun k ↦ (F k).map (φ k)) j

variable [DecidableEq I]

/-- In the active direction the projection keeps the chosen edge, up to the
identification of its degree with one. -/
@[reassoc (attr := simp↓)]
lemma map_directionEdgeMap_comp_piObjIso_inv_comp_π_self (F : I → SimplicialObject C) (i : I) :
    (Functor.pi F ⋙ Limits.Pi.functor I).map (directionEdgeMap i) ≫
        (piObjIso F (op ⦋1⦌)).inv ≫ (Limits.Pi.π F i).app (op ⦋1⦌) =
      Limits.Pi.π (fun k ↦ (F k).obj (directionDegree i k)) i ≫
        eqToHom (congrArg (F i).obj (directionDegree_self i)) := by
  rw [map_comp_piObjIso_inv_comp_π, directionEdgeMap_self, eqToHom_map]

/-- In a direction `j ≠ i` the projection is the degenerate edge at the chosen vertex,
after identifying its degree with zero. -/
@[reassoc (attr := simp↓)]
lemma map_directionEdgeMap_comp_piObjIso_inv_comp_π_of_ne (F : I → SimplicialObject C)
    {i j : I} (h : j ≠ i) :
    (Functor.pi F ⋙ Limits.Pi.functor I).map (directionEdgeMap i) ≫
        (piObjIso F (op ⦋1⦌)).inv ≫ (Limits.Pi.π F j).app (op ⦋1⦌) =
      Limits.Pi.π (fun k ↦ (F k).obj (directionDegree i k)) j ≫
        eqToHom (congrArg (F j).obj (directionDegree_of_ne h)) ≫ (F j).σ 0 := by
  rw [map_comp_piObjIso_inv_comp_π, directionEdgeMap_of_ne h]
  simp only [Functor.map_comp, eqToHom_map, σ_def]

variable [HasProductsOfShape I (Type v)]

/-- In a family of simplicial sets, the active projection of a direction edge at `i`
is the selected edge, transported to degree one. -/
@[simp↓]
lemma π_app_piObjIso_inv_map_directionEdgeMap_self (F : I → SSet.{v}) (i : I)
    (x : ∏ᶜ fun k ↦ (F k).obj (directionDegree i k)) :
    (Limits.Pi.π F i).app (op ⦋1⦌) ((piObjIso F (op ⦋1⦌)).inv
        ((Functor.pi F ⋙ Limits.Pi.functor I).map (directionEdgeMap i) x)) =
      eqToHom (congrArg (F i).obj (directionDegree_self i))
        (Limits.Pi.π (fun k ↦ (F k).obj (directionDegree i k)) i x) := by
  simpa only [types_comp_apply] using
    types_congr_hom (map_directionEdgeMap_comp_piObjIso_inv_comp_π_self F i) x

/-- In a family of simplicial sets, projection of a direction edge at `i` to a
factor `j ≠ i` gives the degeneracy of the selected vertex. -/
@[simp↓]
lemma π_app_piObjIso_inv_map_directionEdgeMap_of_ne (F : I → SSet.{v}) {i j : I}
    (h : j ≠ i) (x : ∏ᶜ fun k ↦ (F k).obj (directionDegree i k)) :
    (Limits.Pi.π F j).app (op ⦋1⦌) ((piObjIso F (op ⦋1⦌)).inv
        ((Functor.pi F ⋙ Limits.Pi.functor I).map (directionEdgeMap i) x)) =
      (F j).σ 0 (eqToHom (congrArg (F j).obj (directionDegree_of_ne h))
        (Limits.Pi.π (fun k ↦ (F k).obj (directionDegree i k)) j x)) := by
  simpa only [types_comp_apply] using
    types_congr_hom (map_directionEdgeMap_comp_piObjIso_inv_comp_π_of_ne F h) x

end CategoryTheory.SimplicialObject
