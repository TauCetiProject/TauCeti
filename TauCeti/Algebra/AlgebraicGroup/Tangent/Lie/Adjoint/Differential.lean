/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent.Map
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Infinitesimal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel

/-!
# Differentiating the adjoint comodule

The differentiated action of the adjoint comodule is the Lie bracket on the dual of the
augmentation cotangent space (`Derivation.differential_adjointComodule`, packaged as `LieAlgebra.ad`
via `TauCeti.differential_adjointComodule_cotangentLinearEquiv`). This connects the dual-number
description of the infinitesimal adjoint action with the differentiated representation used to study
invariant subspaces. Restricting the adjoint comodule to a closed subgroup, the differentiated
action of a tangent vector of the subgroup is the bracket with its image under the differential of
the inclusion (`TauCeti.differential_corestrict_adjointComodule`).
In a finite basis, `Derivation.tangentMatrixLieHom_adjointCoordinateBialgHom` identifies
`GeneralLinear.tangentMatrixLieHom` of the adjoint coordinate morphism with the matrix of
`LieAlgebra.ad`, using `Derivation.tangentMatrix_comp_coordinateBialgHom`.

On the native counit-derivation Lie algebra, transport along `Derivation.cotangentDualLieEquiv`
identifies the differential with `LieAlgebra.ad`
(`TauCeti.differential_transport_adjointComodule_eq_ad`).

The differential of the adjoint representation is injective exactly when the center of the Lie
algebra is zero (`TauCeti.differential_adjointComodule_injective_iff`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.d, 10.18–10.23.
-/

public section

open scoped TensorProduct

namespace Derivation

open TauCeti TensorProduct TrivSqZeroExt WithConv

universe u v

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

attribute [local instance] adjointComodule

/-- The differential of the adjoint comodule is the adjoint action of the tangent Lie algebra,
expressed in the cotangent-dual model. -/
-- Apply before the general differential and adjoint-coaction evaluation rules expand the input.
@[simp↓]
theorem differential_adjointComodule (d : Derivation R H (Bialgebra.CounitAlgebra R H R))
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    Comodule.differential (R := R) (H := H) d x =
      ⁅(cotangentDualLieEquiv (R := R) (H := H)).symm d, x⁆ := by
  -- The proof combines `Derivation.adDerivation_dualNumber_apply` with
  -- `TauCeti.Comodule.snd_endOfPoint_derivationToTrivSqZeroExtEquivLift`.
  let C := Bialgebra.CounitAlgebra R H R
  -- Extract the infinitesimal coefficient after scalar extension, so both descriptions
  -- of the differentiated action can be compared in the cotangent-dual model.
  have hcoeff := algEquivSelf_cotangentLinearEquiv_rTensor_sndHom (R := R) (A := H)
  -- Compute the adjoint action on the constant lift of the input tangent vector.
  have haction := tangentScalarExtensionEquiv_adjointComodule_endOfPoint
    (R := R) (H := H) (CommAlgCat.of R (DualNumber C))
    ((derivationMulEquivTangentKer R H R (.ofAdd d)).val) (1 ⊗ₜ[R] x)
  have hinit : tangentScalarExtensionEquiv (R := R) (A := H) (B := DualNumber C)
      (1 ⊗ₜ[R] x) =
      mapValue ((inlAlgHom R C C).comp
        (Bialgebra.CounitAlgebra.algEquivSelf R H R).symm.toAlgHom)
          (cotangentLinearEquiv (B := R) x) := by
    ext a
    rw [tangentScalarExtensionEquiv_tmul_apply, one_mul, mapValue_apply]
    erw [AlgHom.comp_apply, cotangentLinearEquiv_apply_apply]
    simp only [AlgEquiv.coe_toAlgHom,
      Bialgebra.CounitAlgebra.algEquivSelf_symm_apply]
    rfl
  -- Compare infinitesimal coefficients using the two established dual-number formulas.
  apply (cotangentDualLieEquiv (R := R) (H := H)).injective
  rw [LieHom.map_lie, LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply]
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H R).injective
  rw [cotangentDualLieEquiv_apply,
    ← Comodule.snd_endOfPoint_derivationToTrivSqZeroExtEquivLift, hcoeff]
  rw [hinit] at haction
  have ha := DFunLike.congr_fun haction a
  -- The tangent-point equivalence packages the same dual-number lift.
  simp only [derivationMulEquivTangentKer_apply_ofConv, toAdd_ofAdd] at ha
  rw [ha]
  rw [pointInCounitAlgebra_eq_pointsMulEquiv_symm, adDerivation_dualNumber_apply]
  simp only [snd_add, snd_inl, snd_inr, zero_add, cotangentDualLieEquiv_apply]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- In a basis `b` of the dual cotangent space, the differential of the adjoint
coordinate morphism is the matrix of the bracket action `ad` of the tangent vector `d`
(Milne, *Algebraic Groups*, Theorem 10.23). -/
theorem tangentMatrixLieHom_adjointCoordinateBialgHom {n : ℕ}
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R))
    (b : Module.Basis (Fin n) R (Module.Dual R (Bialgebra.CotangentSpace R H))) :
    GeneralLinear.tangentMatrixLieHom (B := R) (adjointCoordinateBialgHom b) d =
      LinearMap.toMatrix b b
        (LieAlgebra.ad R _ ((cotangentDualLieEquiv (R := R) (H := H)).symm d)) := by
  rw [GeneralLinear.tangentMatrixLieHom_apply, Derivation.adjointCoordinateBialgHom_def,
    tangentMatrix_comp_coordinateBialgHom]
  exact congrArg (LinearMap.toMatrix b b) (LinearMap.ext (differential_adjointComodule d))

end Derivation

namespace TauCeti

universe u v

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

attribute [local instance] Derivation.adjointComodule

/-- The differentiated adjoint representation at `cotangentLinearEquiv x` is `ad x`. -/
@[simp]
theorem differential_adjointComodule_cotangentLinearEquiv
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    Comodule.differential (R := R) (H := H)
        (M := Module.Dual R (Bialgebra.CotangentSpace R H))
        (Derivation.cotangentLinearEquiv (R := R) (A := H) x) =
      LieAlgebra.ad R (Module.Dual R (Bialgebra.CotangentSpace R H)) x := by
  ext y
  rw [Derivation.differential_adjointComodule, ← Derivation.cotangentDualLieEquiv_apply,
    LieEquiv.symm_apply_apply, LieAlgebra.ad_apply]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Let the cotangent space of an affine group at the identity be finite projective. Then the Lie
algebra acts faithfully on itself by the differential of the adjoint representation exactly when its
center is zero. -/
theorem differential_adjointComodule_injective_iff :
    Function.Injective (Comodule.differential (R := R) (H := H)
      (M := Module.Dual R (Bialgebra.CotangentSpace R H))) ↔
      LieAlgebra.center R (Module.Dual R (Bialgebra.CotangentSpace R H)) = ⊥ := by
  have h : Comodule.differential (R := R) (H := H)
      (M := Module.Dual R (Bialgebra.CotangentSpace R H)) ∘
        Derivation.cotangentLinearEquiv (R := R) (A := H) = LieAlgebra.ad R _ :=
    funext differential_adjointComodule_cotangentLinearEquiv
  rw [← LieAlgebra.self_module_ker_eq_center, ← LieAlgebra.ad_ker_eq_self_module_ker,
    LieHom.ker_eq_bot, ← h, EquivLike.injective_comp]

/-- When the augmentation cotangent space is finite projective, the differentiated adjoint
comodule, transported along `Derivation.cotangentDualLieEquiv` to the native counit-derivation
Lie algebra, is `LieAlgebra.ad` (Milne, *Algebraic Groups*, Theorem 10.23). -/
@[simp]
theorem differential_transport_adjointComodule_eq_ad :
    @Comodule.differential R H _ _ _ _ _ _
        (Comodule.Transport (C := H)
          (Derivation.cotangentDualLieEquiv (R := R) (H := H)).toLinearEquiv) =
      LieAlgebra.ad R (Derivation R H (Bialgebra.CounitAlgebra R H R)) := by
  refine DFunLike.ext _ _ fun d ↦ LinearMap.ext fun x ↦ ?_
  let e := Derivation.cotangentDualLieEquiv (R := R) (H := H)
  rw [Comodule.differential_transport, Derivation.differential_adjointComodule]
  simpa only [LinearEquiv.conj_apply_apply, LieAlgebra.ad_apply, LieEquiv.apply_symm_apply]
    using DFunLike.congr_fun (LieAlgebra.conj_ad_apply e (e.symm d)) x

/-- **The restricted adjoint representation differentiates to the bracket.** A tangent vector `d`
of the closed subgroup cut out by `J` acts on `𝔤` by the bracket with its image in `𝔤` under the
differential of the inclusion. -/
theorem differential_corestrict_adjointComodule (J : HopfIdeal R H)
    (d : Derivation R (H ⧸ J.toIdeal) (Bialgebra.CounitAlgebra R (H ⧸ J.toIdeal) R))
    (y : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    letI := Comodule.Corestrict (M := Module.Dual R (Bialgebra.CotangentSpace R H))
      (Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal).toCoalgHom
    Comodule.differential (R := R) (H := H ⧸ J.toIdeal) d y =
      ⁅(Derivation.cotangentDualLieEquiv (R := R) (H := H)).symm (J.quotientLieHom d), y⁆ := by
  rw [Comodule.differential_corestrict, Derivation.differential_adjointComodule,
    HopfIdeal.quotientLieHom_apply]

end TauCeti
