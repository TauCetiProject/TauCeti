/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Adjoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.Algebra.Lie.OfAssociative

/-!
# The adjoint representation of the points of `SLₙ`

Under the identifications of the `B`-points of `SLₙ` with matrices of determinant one and of its
`B`-valued Lie algebra with the trace-zero matrices, the adjoint representation
`Derivation.adjointRepresentation` is the conjugation action `X ↦ g X g⁻¹`.

## Main declarations

* `TauCeti.SpecialLinear.tangentMatrix_adjointRepresentation_coe`: the tangent matrix of `Ad g d`
  is the conjugate by `g` of the tangent matrix of `d`.
* `TauCeti.SpecialLinear.adjointRepresentationEquiv`: the equivalence with
  `TauCeti.adZeroRepresentation`, the adjoint representation on trace-zero matrices.
-/

public section

open WithConv

namespace TauCeti.SpecialLinear

universe u w

variable {R : Type u} [CommRing R] {B : Type w} [CommRing B] [Algebra R B] (n : ℕ)

/-- Regarding a point as valued in the counit algebra does not change its matrix. -/
@[simp]
theorem counitPointsMulEquiv_pointInCounitAlgebra
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] B)) :
    counitPointsMulEquiv n (Derivation.pointInCounitAlgebra B g) =
      pointsMulEquiv (R := R) (A := B) n g := by
  rw [Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm,
    counitPointsMulEquiv_eq_pointsMulEquiv, MulEquiv.apply_symm_apply]

/-- **The adjoint representation of `SLₙ` is conjugation of trace-zero matrices.** -/
theorem tangentMatrix_adjointRepresentation_coe
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] B))
    (d : Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) :
    (tangentMatrix n (Derivation.adjointRepresentation R (coordinateHopfAlgebra R n) B g d) :
        Matrix (Fin n) (Fin n) B) =
      (pointsMulEquiv (R := R) (A := B) n g : Matrix (Fin n) (Fin n) B) *
        (tangentMatrix n d : Matrix (Fin n) (Fin n) B) *
        ((pointsMulEquiv (R := R) (A := B) n g)⁻¹ : Matrix.SpecialLinearGroup (Fin n) B) := by
  rw [Derivation.adjointRepresentation_apply, tangentMatrix_adDerivation_coe,
    counitPointsMulEquiv_pointInCounitAlgebra]

variable (R B) in
/-- The points of `SLₙ` as invertible matrices. -/
noncomputable def pointsToGL :
    WithConv (coordinateHopfAlgebra R n →ₐ[R] B) →* Matrix.GeneralLinearGroup (Fin n) B :=
  Matrix.SpecialLinearGroup.toGL.comp (pointsMulEquiv (R := R) (A := B) n).toMonoidHom

@[simp]
theorem pointsToGL_apply (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] B)) :
    pointsToGL R B n g = Matrix.SpecialLinearGroup.toGL (pointsMulEquiv (R := R) (A := B) n g) :=
  (rfl)

variable (R B) in
/-- The Lie algebra of `SLₙ`, as the kernel of the trace on matrices. -/
private noncomputable def tangentLinearEquivKerTrace :
    Derivation R (coordinateHopfAlgebra R n)
        (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B) ≃ₗ[B]
      LinearMap.ker (Matrix.traceLinearMap (Fin n) B B) :=
  (tangentLieEquivSl (R := R) (B := B) n).toLinearEquiv.trans
    (LinearEquiv.ofEq _ _ <| by
      ext X
      exact LieAlgebra.SpecialLinear.mem_sl_iff)

private theorem coe_tangentLinearEquivKerTrace (d : Derivation R (coordinateHopfAlgebra R n)
    (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) :
    (tangentLinearEquivKerTrace R B n d : Matrix (Fin n) (Fin n) B) = tangentMatrix n d := by
  rw [tangentLinearEquivKerTrace, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact congrArg Subtype.val (tangentLieEquivSl_apply n d)

variable (R B) in
/-- The adjoint representation of the points of `SLₙ` is equivalent, by taking tangent matrices,
to the adjoint representation on trace-zero matrices. -/
noncomputable def adjointRepresentationEquiv :
    (Derivation.adjointRepresentation R (coordinateHopfAlgebra R n) B).Equiv
      (adZeroRepresentation (pointsToGL R B n)) :=
  .mk (tangentLinearEquivKerTrace R B n) fun g ↦ by
    -- The inverse matrix is written in `SLₙ` on one side and in `GLₙ` on the other.
    ext1 d
    apply Subtype.ext
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      coe_tangentLinearEquivKerTrace, coe_adZeroRepresentation_apply, adRepresentation_apply,
      coe_tangentLinearEquivKerTrace, tangentMatrix_adjointRepresentation_coe, pointsToGL_apply]
    rfl

@[simp]
theorem coe_adjointRepresentationEquiv_apply (d : Derivation R (coordinateHopfAlgebra R n)
    (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) :
    (adjointRepresentationEquiv R B n d : Matrix (Fin n) (Fin n) B) = tangentMatrix n d :=
  coe_tangentLinearEquivKerTrace n d

end TauCeti.SpecialLinear
