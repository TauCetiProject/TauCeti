/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
public import TauCeti.RepresentationTheory.OfGL

/-!
# The adjoint representation of the points of `GLₙ`

Under the identifications of the `B`-points of `GLₙ` with invertible matrices and of its
`B`-valued Lie algebra with all `n × n` matrices, the adjoint representation
`Derivation.adjointRepresentation` is the conjugation action `X ↦ g X g⁻¹`.

## Main declarations

* `TauCeti.GeneralLinear.tangentMatrix_adjointRepresentation`: the tangent matrix of `Ad g d` is
  the conjugate by `g` of the tangent matrix of `d`.
* `TauCeti.GeneralLinear.adjointRepresentationEquiv`: the equivalence with
  `TauCeti.adRepresentation`, the adjoint representation on matrices.
-/

public section

open WithConv

namespace TauCeti.GeneralLinear

universe u w

variable {R : Type u} [CommRing R] {B : Type w} [CommRing B] [Algebra R B] (n : ℕ)

/-- Regarding a point as valued in the counit algebra does not change its matrix. -/
@[simp]
theorem counitPointsMulEquiv_pointInCounitAlgebra
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] B)) :
    counitPointsMulEquiv n (Derivation.pointInCounitAlgebra B g) = pointsMulEquiv n g := by
  rw [Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm,
    counitPointsMulEquiv_eq_pointsMulEquiv, ← Bialgebra.CounitAlgebra.pointsMulEquiv_eq_mapValue,
    MulEquiv.apply_symm_apply]

/-- **The adjoint representation of `GLₙ` is conjugation of matrices.** -/
theorem tangentMatrix_adjointRepresentation (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] B))
    (d : Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) :
    tangentMatrix n (Derivation.adjointRepresentation R (coordinateHopfAlgebra R n) B g d) =
      (pointsMulEquiv n g : Matrix (Fin n) (Fin n) B) * tangentMatrix n d *
        ((pointsMulEquiv n g)⁻¹ : Matrix.GeneralLinearGroup (Fin n) B) := by
  rw [Derivation.adjointRepresentation_apply, tangentMatrix_adDerivation,
    counitPointsMulEquiv_pointInCounitAlgebra]

variable (R B) in
/-- The adjoint representation of the points of `GLₙ` is equivalent, by taking tangent matrices,
to the adjoint representation on matrices. -/
noncomputable def adjointRepresentationEquiv :
    (Derivation.adjointRepresentation R (coordinateHopfAlgebra R n) B).Equiv
      (adRepresentation (pointsMulEquiv (R := R) (A := B) n).toMonoidHom) :=
  .mk (tangentLinearEquivMatrix n) fun g ↦ by
    ext1 d
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      tangentLinearEquivMatrix_apply, tangentLinearEquivMatrix_apply,
      tangentMatrix_adjointRepresentation, adRepresentation_apply, MulEquiv.coe_toMonoidHom]

@[simp]
theorem adjointRepresentationEquiv_apply (d : Derivation R (coordinateHopfAlgebra R n)
    (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) :
    adjointRepresentationEquiv R B n d = tangentMatrix n d :=
  tangentLinearEquivMatrix_apply n d

end TauCeti.GeneralLinear
