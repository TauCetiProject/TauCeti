/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints

/-!
# Idempotent coordinates of points of a finite constant group

Evaluating a point on the indicator of each group element gives its component idempotents.
These formulas compute the group operations directly on the idempotents, including when
the coefficient ring has nontrivial idempotents.

## Main results

* `WithConv.mul_apply_delta` computes a product by summing over factorizations.
* `TauCeti.ConstantGroup.antipode_delta` sends an indicator to that of the inverse.
* `AlgHom.mapValue_mul_apply_delta` computes the product after changing coefficients.

## References

* J. S. Milne, *Algebraic Groups* (2017), Section 2.a.
-/

public section

open TauCeti.ConstantGroup

variable {R G A B : Type*} [CommRing R] [CommSemiring A] [Algebra R A]

/-- The coordinate of a product at `g` sums over all factorizations `g = h * (h⁻¹ * g)`. -/
theorem WithConv.mul_apply_delta [Group G] [Fintype G]
    (p q : WithConv (coordinateRing R G →ₐ[R] A)) (g : G) :
    (p * q).ofConv (delta R G g) =
      ∑ h, p.ofConv (delta R G h) * q.ofConv (delta R G (h⁻¹ * g)) := by
  rw [AlgHom.convMul_apply, comul_delta, map_sum]
  simp only [Algebra.TensorProduct.lift_tmul]

/-- The antipode sends the indicator of an element to the indicator of its inverse. -/
@[simp]
theorem TauCeti.ConstantGroup.antipode_delta (R : Type*) [CommRing R] [Group G] [Finite G]
    (g : G) : HopfAlgebra.antipode R (delta R G g) = delta R G g⁻¹ := by
  classical
  apply (functionAlgEquiv R G).injective
  funext h
  simp only [antipode_apply, functionAlgEquiv_delta, Pi.single_apply, inv_eq_iff_eq_inv]

/-- Changing coefficients sends each summand of the convolution to the corresponding
product of the images of the two coordinates. -/
theorem AlgHom.mapValue_mul_apply_delta [CommSemiring B] [Algebra R B] [Group G] [Fintype G]
    (φ : A →ₐ[R] B) (p q : WithConv (coordinateRing R G →ₐ[R] A)) (g : G) :
    (AlgHom.mapValue φ (p * q)).ofConv (delta R G g) =
      ∑ h, φ (p.ofConv (delta R G h)) * φ (q.ofConv (delta R G (h⁻¹ * g))) := by
  rw [map_mul, WithConv.mul_apply_delta]
  simp only [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply]
