/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation

/-!
# The adjoint representation of the group of points

For a commutative Hopf algebra `A` over a commutative ring `R` and a commutative `R`-algebra `B`,
the `B`-points `WithConv (A →ₐ[R] B)` of the affine group `Spec A` act on its `B`-valued Lie
algebra `Derivation R A (TauCeti.Bialgebra.CounitAlgebra R A B)`. `Derivation.adRepresentation`
is this action for points with values in the counit algebra `CounitAlgebra R A B`, a copy of `B`;
here it is read on points with values in `B` itself.

No finiteness or smoothness of `A` is assumed. When the cotangent space at the identity is finite
projective, `Derivation.adjointPointRepresentation` is the same action on the scalar extension of
the Lie algebra over `R`.

## Main declarations

* `Derivation.adjointRepresentation R A B`: the adjoint representation of the `B`-points on the
  `B`-valued Lie algebra.
* `Derivation.adjointRepresentation_eq_trivial_of_isCocomm`: it is trivial for a commutative group.
* `Derivation.mapValue_adjointRepresentation`: it is natural in the coefficient algebra `B`.
-/

public section

open TauCeti WithConv

namespace Derivation

variable (R A B : Type*) [CommRing R] [CommRing A] [HopfAlgebra R A] [CommRing B] [Algebra R B]

/-- The adjoint representation of the group of `B`-points of the affine group `Spec A` on its
`B`-valued Lie algebra. -/
noncomputable def adjointRepresentation :
    Representation B (WithConv (A →ₐ[R] B)) (Derivation R A (Bialgebra.CounitAlgebra R A B)) :=
  (adRepresentation B).comp (pointInCounitAlgebra B)

/-- The adjoint representation is `Derivation.adRepresentation`, read on points with values in the
coefficient algebra. -/
theorem adjointRepresentation_def :
    adjointRepresentation R A B = (adRepresentation B).comp (pointInCounitAlgebra B) :=
  (rfl)

variable {R A B}

@[simp]
theorem adjointRepresentation_apply (g : WithConv (A →ₐ[R] B))
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    adjointRepresentation R A B g d = adDerivation B (pointInCounitAlgebra B g) d := by
  rw [adjointRepresentation_def, MonoidHom.comp_apply, adRepresentation_apply]

/-- The adjoint representation of a commutative affine group is trivial. -/
theorem adjointRepresentation_eq_trivial_of_isCocomm [Coalgebra.IsCocomm R A] :
    adjointRepresentation R A B = Representation.trivial B _ _ := by
  ext g d : 2
  rw [adjointRepresentation_apply, adDerivation_eq_self_of_isCocomm, Representation.trivial_apply]

/-- **The adjoint representation is natural in the coefficient algebra**: extending the values of
a point and of a tangent vector along `φ : B →ₐ[R] C` commutes with the adjoint action. -/
theorem mapValue_adjointRepresentation {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (g : WithConv (A →ₐ[R] B)) (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    mapValue φ (adjointRepresentation R A B g d) =
      adjointRepresentation R A C (AlgHom.mapValue φ g) (mapValue φ d) := by
  rw [adjointRepresentation_apply, adjointRepresentation_apply, mapValue_adDerivation,
    pointInCounitAlgebra_mapValue]

end Derivation
