/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.Multisimplicial.Diagonal
public import TauCeti.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Direction edges of exterior products

For a family of simplicial objects in a category with products indexed by the directions,
`multisimplicialDiagonal_pi_map` compares the diagonal of the exterior product with the
product of the factors under `piObjIso`. With decidable equality on directions,
`directionEdgeMap_comp_piObjIso_inv_π` computes the projection of a direction edge.
The variants `directionEdgeMap_comp_piObjIso_inv_π_self` and
`directionEdgeMap_comp_piObjIso_inv_π_of_ne` give transport in the active direction
and transport followed by a degeneracy elsewhere. For two copies of `Δ[1]`,
`directionEdgeMap_stdSimplex_one` identifies the two projections for a chosen edge and
a chosen vertex.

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

/-- Under the evaluation isomorphism, the product of a family of simplicial objects
acts on a simplex map by the diagonal of the exterior product. -/
@[reassoc]
lemma multisimplicialDiagonal_pi_map (F : I → SimplicialObject C)
    {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    (∏ᶜ F).map f ≫ (piObjIso F n).hom =
      (piObjIso F m).hom ≫
        ((multisimplicialDiagonal I C).obj (Functor.pi F ⋙ Limits.Pi.functor I)).map f := by
  rw [multisimplicialDiagonal_obj_map]
  -- The composite applies each factor to the constant tuple of maps and takes their product.
  exact piObjIso_hom_naturality F f

variable [DecidableEq I]

/-- Projecting the diagonal edge in direction `i` to factor `j` applies that factor
to the `j`-component of the direction map. -/
-- Keep the component formula for explicit rewriting so simp can use the two cases below.
@[reassoc]
lemma directionEdgeMap_comp_piObjIso_inv_π (F : I → SimplicialObject C) (i j : I) :
    (Functor.pi F ⋙ Limits.Pi.functor I).map (directionEdgeMap i) ≫
        (piObjIso F (op ⦋1⦌)).inv ≫ (Limits.Pi.π F j).app (op ⦋1⦌) =
      Limits.Pi.π (fun k ↦ (F k).obj (directionDegree i k)) j ≫
        (F j).map (directionEdgeMap i j) := by
  rw [piObjIso_inv_comp_π]
  -- The exterior product acts by the product of the component maps.
  exact Limits.Pi.map_π (fun k ↦ (F k).map (directionEdgeMap i k)) j

/-- In the active direction the projection keeps the chosen edge, up to the
identification of its degree with one. -/
@[reassoc (attr := simp↓)]
lemma directionEdgeMap_comp_piObjIso_inv_π_self (F : I → SimplicialObject C) (i : I) :
    (Functor.pi F ⋙ Limits.Pi.functor I).map (directionEdgeMap i) ≫
        (piObjIso F (op ⦋1⦌)).inv ≫ (Limits.Pi.π F i).app (op ⦋1⦌) =
      Limits.Pi.π (fun k ↦ (F k).obj (directionDegree i k)) i ≫
        eqToHom (congrArg (F i).obj (directionDegree_self i)) := by
  rw [directionEdgeMap_comp_piObjIso_inv_π, directionEdgeMap_self, eqToHom_map]

/-- In a direction `j ≠ i` the projection is the degenerate edge at the chosen vertex,
after identifying its degree with zero. -/
@[reassoc (attr := simp↓)]
lemma directionEdgeMap_comp_piObjIso_inv_π_of_ne (F : I → SimplicialObject C)
    {i j : I} (h : j ≠ i) :
    (Functor.pi F ⋙ Limits.Pi.functor I).map (directionEdgeMap i) ≫
        (piObjIso F (op ⦋1⦌)).inv ≫ (Limits.Pi.π F j).app (op ⦋1⦌) =
      Limits.Pi.π (fun k ↦ (F k).obj (directionDegree i k)) j ≫
        eqToHom (congrArg (F j).obj (directionDegree_of_ne h)) ≫ (F j).σ 0 := by
  rw [directionEdgeMap_comp_piObjIso_inv_π, directionEdgeMap_of_ne h]
  simp only [Functor.map_comp, eqToHom_map, σ_def]

/-- For two copies of `Δ[1]`, a direction edge projects to the chosen simplex in its
own factor and to the degeneracy of the chosen vertex in the other factor. -/
lemma directionEdgeMap_stdSimplex_one {i j : Fin 2} (h : j ≠ i)
    (x : ∏ᶜ fun k ↦ (Δ[1] : SSet.{v}).obj (directionDegree i k)) :
    let F : Fin 2 → SSet.{v} := fun _ ↦ Δ[1]
    let y := ((Functor.pi F ⋙ Limits.Pi.functor (Fin 2)).map (directionEdgeMap i) ≫
      (piObjIso F (op ⦋1⦌)).inv) x
    (Limits.Pi.π F i).app (op ⦋1⦌) y =
      eqToHom (congrArg (Δ[1] : SSet.{v}).obj (directionDegree_self i))
        (Limits.Pi.π (fun k ↦ (F k).obj (directionDegree i k)) i x) ∧
    (Limits.Pi.π F j).app (op ⦋1⦌) y =
      (Δ[1] : SSet.{v}).σ 0 (eqToHom (congrArg (Δ[1] : SSet.{v}).obj
        (directionDegree_of_ne h))
        (Limits.Pi.π (fun k ↦ (F k).obj (directionDegree i k)) j x)) := by
  let F : Fin 2 → SSet.{v} := fun _ ↦ Δ[1]
  dsimp only
  constructor
  · simpa only [types_comp_apply] using
      types_congr_hom (directionEdgeMap_comp_piObjIso_inv_π_self F i) x
  · simpa only [types_comp_apply] using
      types_congr_hom (directionEdgeMap_comp_piObjIso_inv_π_of_ne F h) x

end CategoryTheory.SimplicialObject

