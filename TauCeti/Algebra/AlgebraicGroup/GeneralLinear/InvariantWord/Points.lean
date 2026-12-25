/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Basic
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Matrices of the points of `GL_d ⋊ Q`

Let `Q` act trivially on `GL_d` over a commutative ring `k`. This file computes the matrix of the
normal coordinate of a point of `GL_d ⋊ Q` after a change of the value algebra, and after a
conjugation by a point of `GL_d`.

## Main results

* `TauCeti.GeneralLinear.pointsMulEquiv_points_map_left`: naturality in the value algebra.
* `TauCeti.GeneralLinear.pointsMulEquiv_conj_inl_left`: conjugation by a point of `GL_d`.
-/

public section

open CategoryTheory TauCeti.HopfAlgebra TauCeti.InvariantWordAlgebra WithConv

universe u v a

namespace TauCeti.GeneralLinear

variable {k : Type u} [CommRing k] {Q : Type v} [Group Q] {d : ℕ}
  {hφ : ∀ ⦃R S : CommAlgCat.{a} k⦄ (f : R ⟶ S) (q : Q)
    (n : (pointsFunctor (H := coordinateHopfAlgebra k d)).obj R),
    (pointsFunctor (H := coordinateHopfAlgebra k d)).map f ((1 : Q →* MulAut _) q n) =
      (1 : Q →* MulAut _) q ((pointsFunctor (H := coordinateHopfAlgebra k d)).map f n)}

/-- The matrix of the normal coordinate is natural in the value algebra. -/
theorem pointsMulEquiv_points_map_left {R S : CommAlgCat.{a} k} (f : R ⟶ S)
    (y : (points (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) hφ).obj R) :
    pointsMulEquiv d
        (((points (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) hφ).map f y).left) =
      Matrix.GeneralLinearGroup.map (f.hom : R →+* S) (pointsMulEquiv d y.left) :=
  -- A term, because `rw` cannot see that the objects of `points` are semidirect products.
  (congrArg (pointsMulEquiv d) (points_map_left _ _ _ f y)).trans
    (pointsMulEquiv_pointsFunctor_map d f y.left)

/-- Conjugation by a point of the normal factor conjugates the matrix of the normal coordinate. -/
theorem pointsMulEquiv_conj_inl_left {R : CommAlgCat.{a} k}
    (g : (pointsFunctor (H := coordinateHopfAlgebra k d)).obj R)
    (y : (points (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _)) hφ).obj R) :
    pointsMulEquiv d (MulAut.conj (SemidirectProduct.inl g) y).left =
      pointsMulEquiv d g * pointsMulEquiv d y.left * (pointsMulEquiv d g)⁻¹ := by
  -- `refine`, because `y` belongs to the semidirect product only after unfolding the `GrpCat`
  -- carrier of `points`.
  refine (congrArg (pointsMulEquiv d) (SemidirectProduct.conj_inl_left_of_one g y)).trans ?_
  exact (map_mul (pointsMulEquiv d) _ _).trans
    (congrArg₂ (· * ·) (map_mul _ _ _) (map_inv _ _))

end TauCeti.GeneralLinear
