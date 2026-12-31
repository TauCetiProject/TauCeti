/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.LinearAlgebra.Basis.MatrixLinearEquiv

/-!
# The points of `GLₙ` through a basis of a module

Let `V` be a module over a commutative ring `R` with a basis `b` of `n` elements. A point of the
matrix group scheme `GLₙ` over a commutative `R`-algebra `A` is an invertible matrix over `A`, and
acts on `A ⊗[R] V` through the basis `b.baseChange A`. This identifies the points of `GLₙ` over `A`
with the `A`-linear automorphisms of `A ⊗[R] V`, naturally in `A`.

## Main declarations

* `TauCeti.GeneralLinear.pointsMulEquivOfBasis`: the points of `GLₙ` as automorphisms of
  `A ⊗[R] V`, through a basis of `V`.
* `TauCeti.GeneralLinear.pointsMulEquivOfBasis_mapValue_rTensor`: naturality in the value algebra.

The general linear group scheme of a finite projective module is constructed from this action in
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ProjectiveModule.Basic`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 2, for `GL_V` as the functor of automorphisms of
  the scalar extensions of `V`.
-/

public section

open TensorProduct

namespace TauCeti.GeneralLinear

universe u v w

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
  {n : ℕ} (b : Module.Basis (Fin n) R V)

/-- **The points of `GLₙ` act on `A ⊗[R] V` through a basis of `V`**: a point is sent to the
automorphism with its matrix in the basis `b.baseChange A`. -/
noncomputable def pointsMulEquivOfBasis (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) (CommAlgCat.of R A) ≃*
      ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) :=
  (pointsMulEquiv n).trans (b.baseChange A).matrixLinearEquiv

variable {A : Type w} [CommRing A] [Algebra R A]

/-- The automorphism attached to a point of `GLₙ` is the action of its matrix through the basis
`b.baseChange A`. -/
theorem pointsMulEquivOfBasis_apply
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) (CommAlgCat.of R A)) :
    pointsMulEquivOfBasis b A p = (b.baseChange A).matrixLinearEquiv (pointsMulEquiv n p) :=
  (rfl)

/-- **The action through a basis is natural in the value algebra**: the map
`A ⊗[R] V → B ⊗[R] V` induced by `φ : A →ₐ[R] B` intertwines a point over `A` with its image over
`B`. -/
theorem pointsMulEquivOfBasis_mapValue_rTensor {B : Type*} [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) (CommAlgCat.of R A))
    (x : A ⊗[R] V) :
    pointsMulEquivOfBasis b B (AlgHom.mapValue (H := coordinateHopfAlgebra R n) φ p)
        (φ.toLinearMap.rTensor V x) =
      φ.toLinearMap.rTensor V (pointsMulEquivOfBasis b A p x) := by
  rw [pointsMulEquivOfBasis_apply, pointsMulEquivOfBasis_apply, pointsMulEquiv_mapValue,
    b.rTensor_matrixLinearEquiv_baseChange]

end TauCeti.GeneralLinear
