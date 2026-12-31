/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Basic

/-!
# Adjoint weights in the convolution algebra

Let `G` be the affine group over a commutative ring `R` with coordinate Hopf algebra `H`, whose
cotangent space at the identity is finite projective, and let `π` be the coordinate morphism of a
homomorphism `D(X) → G` from a diagonalizable group. A tangent vector of `G` is a linear functional
on `H`, so it can be multiplied by linear functionals on `R[X]` in the convolution algebra of `H`.
This file finds the weight of a tangent vector from its commutation relations with them.

## Main results

* `BialgHom.mem_adjointWeightSpace_of_convPrecomp`: if `φ * D = D * (β · φ)` for all linear
  functionals `φ` on `R[X]`, then the tangent vector `D` has weight `β`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, Chapter 7 (the algebra of
  distributions).
-/

public section

open TauCeti WithConv

namespace BialgHom

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] {π : H →ₐc[R] MonoidAlgebra R X}

/-- **Weights of tangent vectors in the convolution algebra.** Regard a tangent vector `D` of `G` as
a linear functional on the coordinate ring. If `φ * D = D * (β · φ)` for all linear functionals `φ`
on `R[X]`, pulled back to the coordinate ring of `G`, then `D` has weight `β`. Here `β · φ` is `φ`
precomposed with multiplication by `β`. -/
theorem mem_adjointWeightSpace_of_convPrecomp (β : X)
    (D : Module.Dual R (Bialgebra.CotangentSpace R H))
    (h : ∀ φ : MonoidAlgebra R X →ₗ[R] R,
      π.toCoalgHom.convPrecomp (toConv φ) * toConv (D ∘ₗ Bialgebra.cotangentMap R H) =
        toConv (D ∘ₗ Bialgebra.cotangentMap R H) * π.toCoalgHom.convPrecomp
          (toConv (φ ∘ₗ LinearMap.mulLeft R (MonoidAlgebra.single β (1 : R))))) :
    D ∈ Derivation.adjointWeightSpace π β := by
  -- The values of the tangent vector `D`, extended to `R[X]`.
  have hE (a : H) : Bialgebra.CounitAlgebra.algEquivSelf R H (MonoidAlgebra R X)
      (Derivation.mapValue (Algebra.ofId R _) (Derivation.cotangentLinearEquiv D) a) =
        algebraMap R _ (D (Bialgebra.cotangentMap R H a)) := by
    rw [Derivation.mapValue_cotangentLinearEquiv,
      Derivation.algEquivSelf_cotangentLinearEquiv_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, Algebra.ofId_apply]
  rw [BialgHom.mem_adjointWeightSpace_iff_adDerivation,
    Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm, ← Derivation.zero_pointGauge,
    Derivation.pointGauge_eq_iff]
  rw [Derivation.coe_zero_linearMap, LinearMap.zero_comp, toConv_zero, eq_comm, sub_eq_zero]
  refine ofConv_injective (LinearMap.ext fun a ↦ ?_)
  let r := Coalgebra.Repr.arbitrary R a
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply, ← r.eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
    Derivation.coeFn_coe, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply,
    BialgHom.coe_toAlgHom, algEquivSelf_derivation_smul_apply]
  simp only [hE, mul_comm (π _) (algebraMap R _ _), mul_comm (MonoidAlgebra.single _ _)
    (algebraMap R _ _), ← Algebra.smul_def, smul_mul_assoc]
  -- Compare the coefficients of every character `m`.
  ext m
  have h := LinearMap.congr_fun (congrArg WithConv.ofConv (h (Comodule.monoidCoeff R X m))) a
  simp only [LinearMap.convMul_apply, ← r.eq, map_sum, TensorProduct.map_tmul,
    LinearMap.mul'_apply, CoalgHom.convPrecomp_apply_ofConv, LinearMap.comp_apply,
    LinearMap.coe_ofClass, BialgHom.coe_toCoalgHom, LinearMap.mulLeft_apply] at h
  simpa only [← Comodule.monoidCoeff_apply, map_sum, map_smul, smul_eq_mul, mul_comm] using h

end BialgHom
