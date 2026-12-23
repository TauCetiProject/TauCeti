/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits

/-!
# Pairs of vertices as maps out of `∂Δ[1]`

The simplicial set `∂Δ[1]` is the disjoint union of its two faces, which are points. So a map
`p : ∂Δ[1] ⟶ X` is a pair of vertices of `X`: its values at the vertices
`yonedaEquiv (boundary.ι i)` of `∂Δ[1]`. This file relates the values of `p` to its restrictions to
the two faces (`SSet.boundary.yonedaEquiv_symm_app_yonedaEquiv_ι`), and computes them for the map
`SSet.boundary.descOne x y` given by two vertices `x` and `y`
(`SSet.boundary.descOne_app_yonedaEquiv_ι_one`, `SSet.boundary.descOne_app_yonedaEquiv_ι_zero`).
This is used for cones over pairs of vertices, that is, for binary products and coproducts in
quasicategories.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

namespace boundary

variable {X : SSet.{u}}

/-- A map sends the pair of vertices `x`, `y` to the pair of their images. -/
@[reassoc]
lemma descOne_comp (x y : X _⦋0⦌) {Y : SSet.{u}} (f : X ⟶ Y) :
    descOne x y ≫ f = descOne (f.app _ x) (f.app _ y) :=
  boundary.hom_ext fun i ↦ by
    rw [ι_descOne_assoc, ι_descOne]
    fin_cases i <;> simp

/-- The point of `X` classified by the value of `p : ∂Δ[1] ⟶ X` at a vertex of `∂Δ[1]` is the
restriction of `p` to the corresponding face. -/
lemma yonedaEquiv_symm_app_yonedaEquiv_ι (p : (∂Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) :
    yonedaEquiv.symm (p.app _ (yonedaEquiv (ι i))) = ι i ≫ p := by
  rw [← yonedaEquiv_symm_comp, Equiv.symm_apply_apply]

-- Normalize the subfunctor simplex type in the implicit arguments, for `simp` matching.
/-- `SSet.boundary.descOne x y` sends the vertex `0` of `∂Δ[1]`, the face opposite to `1`,
to `x`. -/
@[simp]
lemma descOne_app_yonedaEquiv_ι_one (x y : X _⦋0⦌) :
    dsimp% only [Subfunctor.toFunctor_obj] (descOne x y).app _ (yonedaEquiv (ι 1)) = x :=
  (yonedaEquiv_comp _ _).symm.trans (by rw [ι_one_comp_descOne, Equiv.apply_symm_apply])

-- Normalize the subfunctor simplex type in the implicit arguments, for `simp` matching.
/-- `SSet.boundary.descOne x y` sends the vertex `1` of `∂Δ[1]`, the face opposite to `0`,
to `y`. -/
@[simp]
lemma descOne_app_yonedaEquiv_ι_zero (x y : X _⦋0⦌) :
    dsimp% only [Subfunctor.toFunctor_obj] (descOne x y).app _ (yonedaEquiv (ι 0)) = y :=
  (yonedaEquiv_comp _ _).symm.trans (by rw [ι_zero_comp_descOne, Equiv.apply_symm_apply])

end boundary

end SSet
