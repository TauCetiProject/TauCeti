/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.ScalarExtension
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Gauge

/-!
# The logarithmic derivative of the points of a cocharacter

Let `G` be an affine group over a commutative semiring `R` with coordinate Hopf algebra `H`, and let
`λ : 𝔾ₘ → G` be a cocharacter. Let `B` be a commutative ring which is an `R`-algebra, with a
derivation `D`. The right logarithmic derivative of the point `λ(u)`, for a unit `u` of `B`, is the
`B`-valued tangent vector

`dlog λ(u) = (D u) u⁻¹ dλ(1)`,

where `dλ(1)` is the image of the unit tangent vector of `𝔾ₘ`. Let `R` and `H` be rings, let `𝔤` be
the Lie algebra of `G`, and suppose that the cotangent space of `G` at the identity is finite
projective. Then `dlog λ(u)` is the element `(D u) u⁻¹ ⊗ dλ(1)` of `B ⊗ 𝔤`, for the tangent vector
`dλ(1) ∈ 𝔤` (`TauCeti.Cocharacter.tangentVector`).

## Main results

* `Derivation.pointRightLogDeriv_pointsHom` and `Derivation.scalarExtensionLogDeriv_pointsHom`: the
  logarithmic derivative of `λ(u)`, as a tangent vector with values in `B` and in `B ⊗ 𝔤`.
-/

public section

noncomputable section

open scoped LaurentPolynomial TensorProduct

namespace Derivation

open TauCeti

section PointRightLogDeriv

variable {R H B : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] [CommRing B]
  [Algebra R B] (D : Derivation R B B) (l : H →ₐc[R] R[T;T⁻¹]) (u : Bˣ)

/-- **The right logarithmic derivative of a point of a cocharacter** is `(D u) u⁻¹` times the image
of the unit tangent vector of `𝔾ₘ`. -/
theorem pointRightLogDeriv_pointsHom :
    D.pointRightLogDeriv (Cocharacter.pointsHom B l u) =
      (D u * (u⁻¹ : Bˣ)) •
        derivationComp l (MultiplicativeGroup.tangentLinearEquiv.symm (1 : B)) := by
  -- The case of `𝔾ₘ` and its identity cocharacter.
  have h : D.pointRightLogDeriv ((MultiplicativeGroup.pointsMulEquiv (R := R) (A := B)).symm u) =
      (D u * (u⁻¹ : Bˣ)) • MultiplicativeGroup.tangentLinearEquiv.symm 1 := by
    apply (MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).injective
    rw [_root_.map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one,
      MultiplicativeGroup.tangentLinearEquiv_pointRightLogDeriv, MulEquiv.apply_symm_apply]
  rw [Cocharacter.pointsHom_apply, ← MultiplicativeGroup.pointsMulEquiv_symm_apply,
    ← derivationComp_pointRightLogDeriv, h]
  -- `derivationComp` is stated to be `R`-linear; its `B`-linearity is checked on values.
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
  simp only [algEquivSelf_derivationComp_apply, algEquivSelf_derivation_smul_apply]

end PointRightLogDeriv

section ScalarExtension

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing B] [Algebra R B]
  (D : Derivation R B B) (l : H →ₐc[R] R[T;T⁻¹]) (u : Bˣ)

/-- **The logarithmic derivative of a point of a cocharacter**: `dlog λ(u) = (D u) u⁻¹ ⊗ dλ(1)`. -/
theorem scalarExtensionLogDeriv_pointsHom [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] :
    D.scalarExtensionLogDeriv (Cocharacter.pointsHom B l u) =
      (D u * (u⁻¹ : Bˣ)) ⊗ₜ Cocharacter.tangentVector l := by
  apply (tangentScalarExtensionEquiv (R := R) (A := H) (B := B)).injective
  rw [tangentScalarExtensionEquiv_scalarExtensionLogDeriv, pointRightLogDeriv_pointsHom,
    tangentScalarExtensionEquiv_tmul, Cocharacter.cotangentLinearEquiv_tangentVector,
    MultiplicativeGroup.mapValue_derivationComp_tangentLinearEquiv_symm_one]

end ScalarExtension

end Derivation
