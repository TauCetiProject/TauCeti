/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Square

/-!
# The components of a homotopy of squares

A homotopy between squares `σ σ' : Δ[1] ⊗ Δ[1] ⟶ C` has four components, one at each of the points
`(a, b)` of `Δ[1] ⊗ Δ[1]`. This file defines them as edges between the vertices
`SSet.square.vertex` and shows that their classes in the homotopy category commute with the four
sides of the squares.

## Main definitions

* `SSet.square.point`: the point `(a, b)` of `Δ[1] ⊗ Δ[1]`.
* `SSet.Homotopy.vertexComponent`: the component of a homotopy of squares at `(a, b)`.

## Main results

* `SSet.Homotopy.homMk_edgeFst_comp_homMk_vertexComponent` and
  `SSet.Homotopy.homMk_edgeSnd_comp_homMk_vertexComponent`: the components commute with the sides
  of the squares.

## References

* J. Lurie, *Higher Topos Theory*, §4.4.2, for squares in a quasicategory.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}} {σ σ' : Δ[1] ⊗ Δ[1] ⟶ C}

namespace square

/-- The point `(a, b)` of the square `Δ[1] ⊗ Δ[1]`. -/
noncomputable def point (a b : Fin 2) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b)

/-- The point `(a, b)` is the pair of the vertices `a` and `b` of `Δ[1]`. -/
lemma point_def (a b : Fin 2) : point.{u} a b =
    ((stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b) :
      (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :=
  (rfl)

/-- The face of `Δ[1]` opposite to the vertex `a.rev` is the vertex `a`. -/
lemma yonedaEquiv_δ_rev (a : Fin 2) :
    yonedaEquiv (stdSimplex.δ.{u} a.rev) = stdSimplex.obj₀Equiv.symm a := by
  ext i
  fin_cases i
  fin_cases a <;> rfl

/-- The vertex `(a, b)` of a square is its value at the point `(a, b)`. -/
lemma app_point (τ : Δ[1] ⊗ Δ[1] ⟶ C) (a b : Fin 2) :
    τ.app _ (point a b) = vertex τ a b := by
  rw [vertex_def, yonedaEquiv_comp]
  exact congrArg (τ.app _) (Prod.ext (yonedaEquiv_δ_rev a).symm (yonedaEquiv_δ_rev b).symm)

/-- The point `(a, b)` is the pair of the faces of `Δ[1]` opposite to the other vertices. -/
lemma yonedaEquiv_lift_δ_rev (a b : Fin 2) :
    yonedaEquiv (lift (stdSimplex.δ.{u} a.rev) (stdSimplex.δ b.rev)) = point a b := by
  have h := (vertex_def (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u})) a b).symm.trans (app_point (𝟙 _) a b).symm
  rwa [Category.comp_id, NatTrans.id_app, ConcreteCategory.id_apply] at h

/-- The point `(a, b)` lies on the side of the square with second coordinate `b`. -/
lemma lift_id_const_app_vertex (a b : Fin 2) :
    (lift (𝟙 Δ[1]) (const (stdSimplex.const.{u} 1 b _))).app _ (stdSimplex.obj₀Equiv.symm a) =
      point a b :=
  Prod.ext rfl (stdSimplex.ext _ _ fun j ↦ stdSimplex.const_app_apply b
    (stdSimplex.obj₀Equiv.{u}.symm a) j)

/-- The point `(a, b)` lies on the side of the square with first coordinate `a`. -/
lemma lift_const_id_app_vertex (a b : Fin 2) :
    (lift (const (stdSimplex.const.{u} 1 a _)) (𝟙 Δ[1])).app _ (stdSimplex.obj₀Equiv.symm b) =
      point a b :=
  Prod.ext (stdSimplex.ext _ _ fun j ↦ stdSimplex.const_app_apply a
    (stdSimplex.obj₀Equiv.{u}.symm b) j) rfl

end square

open square

namespace Homotopy

/-- The component of a homotopy of squares at the vertex `(a, b)`. -/
noncomputable def vertexComponent (H : Homotopy σ σ') (a b : Fin 2) :
    C.Edge (vertex σ a b) (vertex σ' a b) :=
  (H.component (point a b)).ofEq (app_point σ a b) (app_point σ' a b)

/-- The component at `(a, b)` is the component at the corresponding point of `Δ[1] ⊗ Δ[1]`. -/
@[simp]
lemma vertexComponent_edge (H : Homotopy σ σ') (a b : Fin 2) :
    (H.vertexComponent a b).edge = (H.component (point a b)).edge :=
  (rfl)

/-- The class of a homotopy of squares determines the class of its component at `(a, b)`. -/
lemma homMk_vertexComponent_eq_iff (H H' : Homotopy σ σ') (a b : Fin 2) :
    homMk (H.vertexComponent a b) = homMk (H'.vertexComponent a b) ↔
      homMk (H.component (point a b)) = homMk (H'.component (point a b)) :=
  homMk_eq_homMk_iff_of_edge_eq rfl rfl

/-- The components of a homotopy of squares commute with the edges `(0, b) ⟶ (1, b)`. -/
@[reassoc]
lemma homMk_edgeFst_comp_homMk_vertexComponent (H : Homotopy σ σ') (b : Fin 2) :
    homMk (edgeFst σ b) ≫ homMk (H.vertexComponent 1 b) =
      homMk (H.vertexComponent 0 b) ≫ homMk (edgeFst σ' b) := by
  let e : (Δ[1] ⊗ Δ[1] : SSet.{u}).Edge (point 0 b) (point 1 b) :=
    (edgeFst (𝟙 _) b).ofEq (app_point (𝟙 _) 0 b).symm (app_point (𝟙 _) 1 b).symm
  have he (τ : Δ[1] ⊗ Δ[1] ⟶ C) : (e.map τ).edge = (edgeFst τ b).edge := by
    rw [Edge.map_edge, edgeFst_edge, yonedaEquiv_comp]
    refine congrArg (τ.app _) ((edgeFst_edge (𝟙 _) b).trans ?_)
    rw [Category.comp_id]
  exact (homMk_comp_homMk_eq_iff_of_edge_eq (he σ) rfl rfl (he σ')).1
    (H.homMk_map_comp_homMk_component e)

/-- The components of a homotopy of squares commute with the edges `(a, 0) ⟶ (a, 1)`. -/
@[reassoc]
lemma homMk_edgeSnd_comp_homMk_vertexComponent (H : Homotopy σ σ') (a : Fin 2) :
    homMk (edgeSnd σ a) ≫ homMk (H.vertexComponent a 1) =
      homMk (H.vertexComponent a 0) ≫ homMk (edgeSnd σ' a) := by
  let e : (Δ[1] ⊗ Δ[1] : SSet.{u}).Edge (point a 0) (point a 1) :=
    (edgeSnd (𝟙 _) a).ofEq (app_point (𝟙 _) a 0).symm (app_point (𝟙 _) a 1).symm
  have he (τ : Δ[1] ⊗ Δ[1] ⟶ C) : (e.map τ).edge = (edgeSnd τ a).edge := by
    rw [Edge.map_edge, edgeSnd_edge, yonedaEquiv_comp]
    refine congrArg (τ.app _) ((edgeSnd_edge (𝟙 _) a).trans ?_)
    rw [Category.comp_id]
  exact (homMk_comp_homMk_eq_iff_of_edge_eq (he σ) rfl rfl (he σ')).1
    (H.homMk_map_comp_homMk_component e)

end Homotopy

end SSet
