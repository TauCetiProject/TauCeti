/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.Multisimplicial.Diagonal
public import TauCeti.CategoryTheory.Limits.FunctorCategory.Shapes.Products

/-!
# Direction edges of exterior products

For a family `F` of simplicial objects indexed by `I`, its exterior product is
Mathlib's `CategoryTheory.Limits.pointwiseProduct F`. It sends a tuple of degrees `a` to the product
of the objects `(F i).obj (a i)`. Conditions on maps out of its diagonal often specify
the images of edges in a given direction. In the square `Δ[1] × Δ[1]`, for example,
these edges run parallel to a side or are degenerate.

In a category with `I`-indexed products, `TauCeti.diagonalPiIso F` identifies
`(multisimplicialDiagonal I C).obj (pointwiseProduct F)` with the product of the factors.
For a map to a constant degree tuple,
`TauCeti.map_comp_piObjIso_inv_comp_π` computes each projection. With decidable equality on `I`,
`map_directionEdgeMap_comp_piObjIso_inv_comp_π_self` keeps the edge in direction `i` and
`map_directionEdgeMap_comp_piObjIso_inv_comp_π_of_ne` gives a degeneracy at each `j ≠ i`.
In a concrete category, the corresponding `_apply` lemmas give the two formulas on
elements, including the case of simplicial sets.

## References

* Y. Liu and W. Zheng, *Enhanced six operations and base change theorem for higher
  Artin stacks*, arXiv:1211.5948v4, Proposition 2.2.4 and Remark 2.2.5 for the
  direction conditions on edges and squares.
* `TauCeti.diagonalPiIso` and `CategoryTheory.Limits.piObjIso_hom_naturality` for the
  comparison of products.
-/

public section

open CategoryTheory Limits Opposite
open CategoryTheory.SimplicialObject
open scoped Simplicial

namespace TauCeti.Multisimplicial

universe u v w

variable {I : Type u} {C : Type v} [Category.{w} C] [HasProductsOfShape I C]

variable [DecidableEq I]

/-- In the active direction the projection keeps the chosen edge, up to the
identification of its degree with one. -/
@[reassoc (attr := simp↓), elementwise nosimp]
lemma map_directionEdgeMap_comp_piObjIso_inv_comp_π_self (F : I → SimplicialObject C) (i : I) :
    (pointwiseProduct F).map (directionEdgeMap i) ≫
        (piObjIso F (op ⦋1⦌)).inv ≫ (Limits.Pi.π F i).app (op ⦋1⦌) =
      Limits.Pi.π (fun k ↦ (F k).obj (directionDegree i k)) i ≫
        eqToHom (congrArg (F i).obj (directionDegree_self i)) := by
  rw [map_comp_piObjIso_inv_comp_π, directionEdgeMap_self, eqToHom_map]

/-- In a direction `j ≠ i` the projection is the degenerate edge at the chosen vertex,
after identifying its degree with zero. -/
@[reassoc (attr := simp↓), elementwise nosimp]
lemma map_directionEdgeMap_comp_piObjIso_inv_comp_π_of_ne (F : I → SimplicialObject C)
    {i j : I} (h : j ≠ i) :
    (pointwiseProduct F).map (directionEdgeMap i) ≫
        (piObjIso F (op ⦋1⦌)).inv ≫ (Limits.Pi.π F j).app (op ⦋1⦌) =
      Limits.Pi.π (fun k ↦ (F k).obj (directionDegree i k)) j ≫
        eqToHom (congrArg (F j).obj (directionDegree_of_ne h)) ≫ (F j).σ 0 := by
  rw [map_comp_piObjIso_inv_comp_π, directionEdgeMap_of_ne h]
  simp only [Functor.map_comp, eqToHom_map, σ_def]

attribute [simp↓] map_directionEdgeMap_comp_piObjIso_inv_comp_π_self_apply
  map_directionEdgeMap_comp_piObjIso_inv_comp_π_of_ne_apply

end TauCeti.Multisimplicial
