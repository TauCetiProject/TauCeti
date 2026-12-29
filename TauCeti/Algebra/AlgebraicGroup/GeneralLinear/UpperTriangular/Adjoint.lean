/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Character
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Character
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.StrictlyTriangular
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Points
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth

/-!
# The adjoint representation of the upper triangular subgroup of `GLₙ`

Let `Bₙ` be the group scheme of invertible upper triangular matrices over a commutative ring `R`.
Its Lie algebra consists of the upper triangular matrices, and a point `b` of `Bₙ` acts on it by
`X ↦ b X b⁻¹`. The determinant of this action is the character
`b ↦ ∏_{i < j} bᵢᵢ / bⱼⱼ = ∏ᵢ bᵢᵢ ^ (n - 1 - 2 i)`, the sum `2ρ` of the positive roots of `GLₙ`.

## Main declarations

* `TauCeti.GeneralLinear.UpperTriangular.adjointRepresentationEquiv`: the adjoint representation of
  the points of `Bₙ` is conjugation of upper triangular matrices.
* `TauCeti.GeneralLinear.UpperTriangular.detChar_adjointRepresentation`: its determinant at a point
  is `TauCeti.borelModulusChar` of the diagonal.
* `TauCeti.GeneralLinear.UpperTriangular.free_cotangentSpace`: the cotangent space of `Bₙ` at the
  identity is free, so that `Bₙ` has an adjoint determinant.
* `TauCeti.GeneralLinear.UpperTriangular.adjointDeterminant_eq_weightGroupLike`: the adjoint
  determinant of `Bₙ` is the character of the vector `(n - 1, n - 3, …, 1 - n)`.
-/

public section

namespace TauCeti.GeneralLinear.UpperTriangular

universe u w

variable {R : Type u} [CommRing R] {B : Type w} [CommRing B] [Algebra R B] (n : ℕ)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The block triangular matrices for the weights that define the upper triangular subgroup are the
upper triangular matrices. -/
private theorem toSubmodule_blockTriangular_weights :
    (lieSubalgebraOfSubalgebra B (Matrix (Fin n) (Fin n) B)
        (Matrix.blockTriangularSubalgebra B B (OrderDual.toDual ∘ weights n))).toSubmodule =
      (Matrix.blockTriangularSubalgebra B B (id : Fin n → Fin n)).toSubmodule := by
  ext X
  simp only [lieSubalgebraOfSubalgebra, Subalgebra.mem_toSubmodule,
    Matrix.mem_blockTriangularSubalgebra, Matrix.BlockTriangular, Function.comp_apply,
    OrderDual.toDual_lt_toDual, weights_lt_weights_iff, id]

/-- The Lie algebra of the upper triangular subgroup is the module of upper triangular matrices. -/
private noncomputable def tangentLinearEquiv :
    Derivation R (coordinateHopfAlgebra R n)
        (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B) ≃ₗ[B]
      (Matrix.blockTriangularSubalgebra B B (id : Fin n → Fin n)).toSubmodule :=
  -- The elements of a Lie subalgebra are by definition those of its underlying submodule.
  (weightParabolicTangentLieEquiv (R := R) (B := B) (weights n)).toLinearEquiv.trans <|
    LinearEquiv.ofEq _ _ (toSubmodule_blockTriangular_weights n)

private theorem coe_tangentLinearEquiv (d : Derivation R (coordinateHopfAlgebra R n)
    (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) :
    (tangentLinearEquiv n d : Matrix (Fin n) (Fin n) B) =
      tangentMatrix n (HopfIdeal.quotientLieHom (definingHopfIdeal R n) d) :=
  weightParabolicTangentLieEquiv_apply_coe (weights n) d

variable (R B) in
/-- **The adjoint representation of the upper triangular subgroup** is conjugation of upper
triangular matrices. -/
noncomputable def adjointRepresentationEquiv :
    (Derivation.adjointRepresentation R (coordinateHopfAlgebra R n) B).Equiv
      ((blockTriangularAd B (id : Fin n → Fin n)).comp
        ((Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id)).comp
          (pointsMulEquiv R n (A := B)).toMonoidHom)) :=
  .mk (tangentLinearEquiv n) fun g ↦ by
    ext1 d
    refine Subtype.ext ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      coe_tangentLinearEquiv, HopfIdeal.quotientLieHom_apply,
      Derivation.derivationComp_adjointRepresentation, tangentMatrix_adjointRepresentation]
    have hg : GeneralLinear.pointsMulEquiv n
        ((Bialgebra.Quotient.mkBialgHom (definingHopfIdeal R n).toIdeal).mapDomain g) =
          (pointsMulEquiv R n (A := B) g : Matrix.GeneralLinearGroup (Fin n) B) := by
      rw [GeneralLinear.pointsMulEquiv_apply, ← pointsMulEquiv_coe,
        CommHopfAlgCat.quotientPointsHom_apply, BialgHom.mapDomain_apply,
        CommHopfAlgCat.hom_mkQuotient]
    rw [hg, MonoidHom.comp_apply, coe_blockTriangularAd_apply, coe_tangentLinearEquiv,
      HopfIdeal.quotientLieHom_apply]
    simp

/-- The matrix of a tangent vector `d` of the upper triangular subgroup is its matrix as a tangent
vector of `GLₙ`. -/
@[simp]
theorem coe_adjointRepresentationEquiv_apply (d : Derivation R (coordinateHopfAlgebra R n)
    (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) :
    (adjointRepresentationEquiv R B n d : Matrix (Fin n) (Fin n) B) =
      tangentMatrix n (HopfIdeal.quotientLieHom (definingHopfIdeal R n) d) :=
  coe_tangentLinearEquiv n d

/-- **The determinant of the adjoint representation of the upper triangular subgroup** at a point
with diagonal entries `bᵢ` is `∏_{i < j} bᵢ / bⱼ`. -/
theorem detChar_adjointRepresentation
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] B)) :
    (Derivation.adjointRepresentation R (coordinateHopfAlgebra R n) B).detChar g =
      borelModulusChar (MonoidHom.id Bˣ)
        (UpperTriangularGroup.diag (pointsMulEquiv R n (A := B) g)) := by
  rw [(adjointRepresentationEquiv R B n).detChar_eq, Representation.detChar_comp,
    ← detChar_blockTriangularAd_id, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]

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

/-- **The adjoint determinant of the upper triangular subgroup of `GLₙ`** is the character
`b ↦ ∏ᵢ bᵢᵢ ^ (n - 1 - 2 i)`, the sum of the positive roots. -/
theorem adjointDeterminant_eq_weightGroupLike :
    Derivation.adjointDeterminant R (coordinateHopfAlgebra R n) =
      weightGroupLike R n fun i ↦ (n : ℤ) - 1 - 2 * i := by
  rw [eq_comm, Derivation.eq_adjointDeterminant_iff, ← Representation.coe_detChar_apply,
    detChar_adjointRepresentation, borelModulusChar_eq_prod_zpow_fin]
  simp only [MonoidHom.id_apply]
  rw [← characterValue_weightGroupLike, GroupLike.val_characterValue, WithConv.ofConv_toConv,
    AlgHom.id_apply]

end TauCeti.GeneralLinear.UpperTriangular
