/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupWithZero.CoordinateAxes
public import TauCeti.Algebra.MonoidAlgebra.Pointed.Basic
public import TauCeti.RingTheory.CoordinateAxes.Basic

/-!
# The coordinate ring of the coordinate axes as a pointed monoid algebra

Let `k` be a commutative ring and `ι` a type. The coordinate ring
`k[xᵢ : i ∈ ι] / (xᵢ xⱼ : i ≠ j)` of the union of the coordinate axes in affine space
(`TauCeti.AxesAlgebra`) is the pointed monoid algebra of the monoid with zero `Π_ι = {0} ∪ {xᵢⁿ}`
(`TauCeti.CoordinateAxesMonoid`): both have the same universal property.

## Main definitions

* `TauCeti.AxesAlgebra.pointedMonoidAlgebraEquiv`: `k[xᵢ : i ∈ ι] / (xᵢ xⱼ : i ≠ j) ≃ k(Π_ι)`.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3.2.
-/

public section

noncomputable section

namespace TauCeti.AxesAlgebra

open CoordinateAxesMonoid (X)

variable (ι k : Type*) [CommRing k] [DecidableEq ι]

/-- **The coordinate ring of the coordinate axes.** The algebra `k[xᵢ : i ∈ ι] / (xᵢ xⱼ : i ≠ j)`
is the pointed monoid algebra of `Π_ι`. -/
def pointedMonoidAlgebraEquiv :
    AxesAlgebra ι k ≃ₐ[k] PointedMonoidAlgebra k (CoordinateAxesMonoid ι) :=
  AlgEquiv.ofAlgHom
    (lift (fun i ↦ PointedMonoidAlgebra.of k _ (X i)) fun i j h ↦ by
      rw [← map_mul, CoordinateAxesMonoid.X_mul_X_of_ne h, map_zero])
    (PointedMonoidAlgebra.lift k _ _ (CoordinateAxesMonoid.lift coord fun _ _ ↦ coord_mul_coord))
    (PointedMonoidAlgebra.algHom_ext' <| CoordinateAxesMonoid.hom_ext fun i ↦ by simp)
    (algHom_ext fun i ↦ by simp)

variable {ι k}

/-- The isomorphism `pointedMonoidAlgebraEquiv` sends a coordinate function to the corresponding
element of `Π_ι`. -/
@[simp]
theorem pointedMonoidAlgebraEquiv_coord (i : ι) :
    pointedMonoidAlgebraEquiv ι k (coord i) = PointedMonoidAlgebra.of k _ (X i) :=
  lift_coord ..

/-- The inverse of `pointedMonoidAlgebraEquiv` sends the element `xᵢ` of `Π_ι` to the coordinate
function. -/
@[simp]
theorem pointedMonoidAlgebraEquiv_symm_of_X (i : ι) :
    (pointedMonoidAlgebraEquiv ι k).symm (PointedMonoidAlgebra.of k _ (X i)) = coord i := by
  rw [AlgEquiv.symm_apply_eq, pointedMonoidAlgebraEquiv_coord]

end TauCeti.AxesAlgebra
