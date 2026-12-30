/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.Lie.GeneralLinear.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import TauCeti.LinearAlgebra.Matrix.Block.StrictlyTriangular

/-!
# The tangent Lie algebra of the upper triangular subgroup

The Lie algebra of the upper triangular general linear group is solvable over every
commutative coefficient ring. The tangent-image criterion identifies its image inside the
ambient general-linear Lie algebra with upper triangular matrices, so root-space containment
can be tested in matrix coordinates. The weight-parabolic tangent equivalence also identifies
the subgroup's own Lie algebra with these matrices. This lets solvability pass to the Lie
algebra of a group embedded in the upper triangular group, as in the Lie--Kolchin theorem.

The identification `GeneralLinear.UpperTriangular.tangentLieEquiv` is
`GeneralLinear.weightParabolicTangentLieEquiv` for the standard strictly decreasing weights, and
solvability is `TauCeti.isSolvable_upperTriangular`.
`GeneralLinear.UpperTriangular.tangentLinearEquiv` is the same identification for the underlying
modules. It follows that the cotangent space at the identity is free
(`GeneralLinear.UpperTriangular.free_cotangentSpace`).
-/

public section

namespace TauCeti.GeneralLinear.UpperTriangular

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]

/-- A tangent vector lies in the upper-triangular subgroup exactly when its matrix is
upper triangular, over any coefficient algebra. -/
theorem mem_lieSubalgebra_definingHopfIdeal_iff {n : ℕ}
    (d : Derivation R (GeneralLinear.coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (GeneralLinear.coordinateHopfAlgebra R n) B)) :
    d ∈ HopfIdeal.lieSubalgebra (B := B) (definingHopfIdeal R n) ↔
      tangentMatrix n d ∈ TauCeti.upperTriangular B (Fin n) := by
  rw [definingHopfIdeal, mem_lieSubalgebra_weightParabolicDefiningHopfIdeal_iff,
    TauCeti.mem_upperTriangular_iff]
  simp only [Matrix.BlockTriangular, Function.comp_apply, OrderDual.toDual_lt_toDual,
    weights_lt_weights_iff]

section TangentLieEquiv

variable (n : ℕ)

/-- **The Lie algebra of the upper triangular subgroup** is the Lie algebra of upper triangular
matrices. -/
noncomputable def tangentLieEquiv :
    Derivation R (coordinateHopfAlgebra R n)
        (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B) ≃ₗ⁅B⁆
      TauCeti.upperTriangular B (Fin n) :=
  (weightParabolicTangentLieEquiv (R := R) (B := B) (weights n)).trans <|
    LieEquiv.ofEq _ _ <| Set.ext fun X ↦ by
      rw [SetLike.mem_coe, SetLike.mem_coe, TauCeti.mem_upperTriangular_iff_blockTriangular,
        ← LieSubalgebra.mem_toSubmodule]
      simp only [lieSubalgebraOfSubalgebra, Subalgebra.mem_toSubmodule,
        Matrix.mem_blockTriangularSubalgebra, Matrix.BlockTriangular, Function.comp_apply,
        OrderDual.toDual_lt_toDual, weights_lt_weights_iff, id]

/-- The matrix of a tangent vector of the upper triangular subgroup is its matrix as a tangent
vector of `GL_n`. The rule runs before simplification of the quotient-indexed coefficient
algebra. -/
@[simp↓]
theorem coe_tangentLieEquiv_apply (d : Derivation R (coordinateHopfAlgebra R n)
    (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) :
    (tangentLieEquiv n d : Matrix (Fin n) (Fin n) B) =
      tangentMatrix n (HopfIdeal.quotientLieHom (definingHopfIdeal R n) d) := by
  rw [tangentLieEquiv, LieEquiv.trans_apply, LieEquiv.ofEq_apply,
    weightParabolicTangentLieEquiv_apply_coe]

/-- The tangent vector of the upper triangular subgroup with matrix `X` has matrix `X` as a tangent
vector of `GL_n`. The rule runs before simplification of the quotient-indexed coefficient
algebra. -/
@[simp↓]
theorem tangentMatrix_quotientLieHom_tangentLieEquiv_symm
    (X : TauCeti.upperTriangular B (Fin n)) :
    tangentMatrix n (HopfIdeal.quotientLieHom (definingHopfIdeal R n)
      ((tangentLieEquiv (R := R) n).symm X)) = X := by
  rw [← coe_tangentLieEquiv_apply, LieEquiv.apply_symm_apply]

/-- The coefficient-valued tangent Lie algebra of the upper triangular general linear group
is solvable over every commutative coefficient ring. -/
instance isSolvable_tangentLieAlgebra :
    LieAlgebra.IsSolvable
      (Derivation R (coordinateHopfAlgebra R n)
        (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) :=
  (tangentLieEquiv (R := R) (B := B) n).injective.lieAlgebra_isSolvable (R := B)
    (f := (tangentLieEquiv n).toLieHom)

/-- The Lie algebra of the upper triangular subgroup, as a module, is the submodule underlying
Mathlib's subalgebra of upper triangular matrices. -/
noncomputable def tangentLinearEquiv :
    Derivation R (coordinateHopfAlgebra R n)
        (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B) ≃ₗ[B]
      (Matrix.blockTriangularSubalgebra B B (id : Fin n → Fin n)).toSubmodule :=
  -- The elements of a Lie subalgebra are by definition those of its underlying submodule.
  (tangentLieEquiv n).toLinearEquiv.trans <| LinearEquiv.ofEq _ _ <| Submodule.ext fun X ↦ by
    rw [LieSubalgebra.mem_toSubmodule, TauCeti.mem_upperTriangular_iff_blockTriangular,
      Subalgebra.mem_toSubmodule, Matrix.mem_blockTriangularSubalgebra]

/-- The matrix of a tangent vector of the upper triangular subgroup is its matrix as a tangent
vector of `GL_n`. The rule runs before simplification of the quotient-indexed coefficient
algebra. -/
@[simp↓]
theorem coe_tangentLinearEquiv_apply (d : Derivation R (coordinateHopfAlgebra R n)
    (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) :
    (tangentLinearEquiv n d : Matrix (Fin n) (Fin n) B) =
      tangentMatrix n (HopfIdeal.quotientLieHom (definingHopfIdeal R n) d) := by
  rw [tangentLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LieEquiv.coe_toLinearEquiv]
  -- An element of a Lie subalgebra and the same element of its underlying submodule have
  -- definitionally the same matrix.
  exact coe_tangentLieEquiv_apply n d

/-- The tangent vector of the upper triangular subgroup with matrix `X` has matrix `X` as a tangent
vector of `GL_n`. The rule runs before simplification of the quotient-indexed coefficient
algebra. -/
@[simp↓]
theorem tangentMatrix_quotientLieHom_tangentLinearEquiv_symm
    (X : (Matrix.blockTriangularSubalgebra B B (id : Fin n → Fin n)).toSubmodule) :
    tangentMatrix n (HopfIdeal.quotientLieHom (definingHopfIdeal R n)
      ((tangentLinearEquiv (R := R) n).symm X)) = X := by
  rw [← coe_tangentLinearEquiv_apply, LinearEquiv.apply_symm_apply]

variable (R) in
/-- The cotangent space at the identity of the upper triangular subgroup is free. -/
instance free_cotangentSpace :
    Module.Free R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n)) := by
  -- It is projective, as the group is smooth, and its dual is the module of upper triangular
  -- matrices, which is free.
  let e := (Derivation.cotangentLinearEquiv (R := R) (A := coordinateHopfAlgebra R n)
    (B := R)).trans ((tangentLinearEquiv n).trans (upperTriangularEquivProd (Fin n) R))
  have : Module.Free R (Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n))) :=
    .of_equiv e.symm
  exact .of_equiv (Module.evalEquiv R _).symm

end TangentLieEquiv

end TauCeti.GeneralLinear.UpperTriangular
