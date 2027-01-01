/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.ScalarExtension
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance

/-!
# The logarithmic derivative of the universal point

Let `G` be an affine group with Hopf algebra `H` over `R`, finite projective cotangent space and Lie
algebra `𝔤`. The identity of `H` is a point `u ∈ G(H)`, the universal point. Its logarithmic
derivative along the left-invariant derivation of `x ∈ 𝔤` is `Ad u (1 ⊗ x)`, and `D ↦ dlog_D u` is
an isomorphism from the module of derivations of `H` onto `H ⊗ 𝔤`: the tangent bundle of a group is
trivial, and it is spanned by the left-invariant vector fields.

## Main definitions

* `Derivation.universalLogDerivEquiv`: the isomorphism `Der_R(H) ≃ₗ[H] H ⊗ 𝔤`, `D ↦ dlog_D u`.

## Main results

* `Derivation.scalarExtensionLogDeriv_leftInvariantDerivation`: `dlog_D u = Ad u (1 ⊗ x)` for the
  left-invariant derivation `D` of `x`.
* `Derivation.scalarExtensionLogDeriv_toConv_leftInvariantDerivation`: more generally,
  `dlog_D φ = Ad φ (1 ⊗ dφ y)` for a homomorphism `φ` from `N` to `G`, regarded as a point of `G`,
  and the left-invariant derivation `D` of `y ∈ Lie N`.
-/

public section

open TauCeti TauCeti.Bialgebra WithConv
open scoped TensorProduct

namespace Derivation

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- Along the left-invariant derivation of a tangent vector `d` at the identity, the logarithmic
derivative of the universal point `u` is `Ad u d`. -/
theorem pointRightLogDeriv_leftInvariantDerivation
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    (leftInvariantDerivation d).pointRightLogDeriv (toConv (AlgHom.id R H)) =
      adDerivation H ((Bialgebra.CounitAlgebra.pointsMulEquiv R H H).symm (toConv (AlgHom.id R H)))
        (mapValue (Algebra.ofId R H) d) := by
  refine toConv_algEquivSelf_comp_injective ?_
  beta_reduce
  rw [toConv_algEquivSelf_comp_pointRightLogDeriv, toConv_algEquivSelf_comp_adDerivation]
  congr 1
  refine ofConv_injective (LinearMap.ext fun a ↦ ?_)
  rw [LinearMap.convMul_apply]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.id_apply,
    Derivation.coeFn_coe]
  rw [leftInvariantDerivation_apply]
  generalize Coalgebra.comul (R := R) a = z
  induction z with
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | tmul b c =>
    simp only [LinearMap.tensorComponent_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      AlgHom.toLinearMap_apply, AlgHom.id_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
      AlgEquiv.toLinearMap_apply]
    rw [mapValue_apply, CounitAlgebra.algEquivSelf_map, Algebra.ofId_apply, Algebra.smul_def,
      mul_comm]

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- **The logarithmic derivative of a homomorphism** `φ` from `N` to `G`, regarded as a point of `G`
with values in the coordinate ring `K` of `N`: along the left-invariant derivation of `y ∈ Lie N`
it is `Ad φ (1 ⊗ dφ y)`. -/
theorem scalarExtensionLogDeriv_toConv_leftInvariantDerivation {K : Type*} [CommRing K]
    [HopfAlgebra R K] (φ : H →ₐc[R] K) (y : Module.Dual R (Bialgebra.CotangentSpace R K)) :
    (leftInvariantDerivation (cotangentLinearEquiv (B := R) y)).scalarExtensionLogDeriv
        (toConv (φ : H →ₐ[R] K)) =
      adjointLieAut R H K (toConv (φ : H →ₐ[R] K)) (1 ⊗ₜ dualCotangentMap φ y) := by
  have hy := mapValue_tangentScalarExtensionEquiv (Algebra.ofId R K)
    ((1 : R) ⊗ₜ[R] dualCotangentMap φ y)
  rw [tangentScalarExtensionEquiv_one_tmul_self, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
    map_one, cotangentLinearEquiv_dualCotangentMap, mapValue_derivationComp] at hy
  have hφ : BialgHom.mapDomain φ (toConv (AlgHom.id R K)) = toConv (φ : H →ₐ[R] K) := by
    rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp]
  apply (tangentScalarExtensionEquiv (R := R) (A := H) (B := K)).injective
  rw [tangentScalarExtensionEquiv_scalarExtensionLogDeriv,
    tangentScalarExtensionEquiv_adjointLieAut, ← hy, ← hφ, ← derivationComp_pointRightLogDeriv,
    pointRightLogDeriv_leftInvariantDerivation, derivationComp_adDerivation, hφ]
  simp only [← pointInCounitAlgebra_eq_pointsMulEquiv_symm, ← pointInCounitAlgebra_comp,
    AlgHom.id_comp]

/-- **The logarithmic derivative of the universal point** `u` along the left-invariant derivation
of `x ∈ 𝔤` is `Ad u (1 ⊗ x)`. -/
theorem scalarExtensionLogDeriv_leftInvariantDerivation (x : 𝔤) :
    (leftInvariantDerivation (cotangentLinearEquiv (B := R) x)).scalarExtensionLogDeriv
        (toConv (AlgHom.id R H)) =
      adjointLieAut R H H (toConv (AlgHom.id R H)) (1 ⊗ₜ x) := by
  simpa using scalarExtensionLogDeriv_toConv_leftInvariantDerivation (BialgHom.id R H) x

/-- A derivation of `H` is determined by the logarithmic derivative of the universal point, and
every element of `H ⊗ 𝔤` is such a logarithmic derivative. -/
theorem scalarExtensionLogDerivLinearMap_id_bijective :
    Function.Bijective
      (scalarExtensionLogDerivLinearMap (R := R) (H := H) (toConv (AlgHom.id R H))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun D hD ↦ ?_, fun y ↦ ?_⟩
  · rw [scalarExtensionLogDerivLinearMap_apply] at hD
    have h := congrArg (tangentScalarExtensionEquiv (R := R) (A := H) (B := H)) hD
    rw [tangentScalarExtensionEquiv_scalarExtensionLogDeriv, map_zero,
      pointRightLogDeriv_eq_zero_iff] at h
    ext a
    exact LinearMap.congr_fun h a
  · obtain ⟨z, rfl⟩ : ∃ z, adjointLieAut R H H (toConv (AlgHom.id R H)) z = y :=
      ⟨_, LieEquiv.apply_symm_apply _ y⟩
    induction z with
    | add z w hz hw =>
      obtain ⟨D, hD⟩ := hz
      obtain ⟨E, hE⟩ := hw
      exact ⟨D + E, by rw [map_add, map_add, hD, hE]⟩
    | tmul b x =>
      refine ⟨b • leftInvariantDerivation (cotangentLinearEquiv (B := R) x), ?_⟩
      rw [LinearMap.map_smul, scalarExtensionLogDerivLinearMap_apply,
        scalarExtensionLogDeriv_leftInvariantDerivation]
      refine ((adjointLieAut R H H _).toLinearEquiv.map_smul b (1 ⊗ₜ x)).symm.trans ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, LieEquiv.coe_toLinearEquiv]

/-- **The left-invariant derivations form a frame**: every derivation of `H` is uniquely a
combination of left-invariant ones with coefficients in `H`. -/
theorem liftBaseChange_leftInvariantDerivation_bijective :
    Function.Bijective ((leftInvariantDerivation.toLinearMap ∘ₗ
      (cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap).liftBaseChange H) := by
  refine (Function.Bijective.of_comp_iff' scalarExtensionLogDerivLinearMap_id_bijective _).mp ?_
  convert (adjointLieAut R H H (toConv (AlgHom.id R H))).bijective using 1
  funext z
  induction z with
  | add z w hz hw => simp_all only [Function.comp_apply, map_add]
  | tmul b x =>
    have hb : b ⊗ₜ[R] x = b • (1 : H) ⊗ₜ[R] x := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [Function.comp_apply, LinearMap.liftBaseChange_tmul, LinearMap.map_smul,
      scalarExtensionLogDerivLinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LieHom.coe_toLinearMap, scalarExtensionLogDeriv_leftInvariantDerivation, hb]
    exact ((adjointLieAut R H H _).toLinearEquiv.map_smul b (1 ⊗ₜ x)).symm

variable (R H) in
/-- **The tangent bundle of a group is trivial**: the isomorphism `D ↦ dlog_D u` from the
derivations of `H` onto `H ⊗ 𝔤`, given by the logarithmic derivative of the universal point `u`. -/
noncomputable def universalLogDerivEquiv : Derivation R H H ≃ₗ[H] H ⊗[R] 𝔤 :=
  LinearEquiv.ofBijective _ scalarExtensionLogDerivLinearMap_id_bijective

@[simp]
theorem universalLogDerivEquiv_apply (D : Derivation R H H) :
    universalLogDerivEquiv R H D = D.scalarExtensionLogDeriv (toConv (AlgHom.id R H)) :=
  scalarExtensionLogDerivLinearMap_apply D _

end Derivation
