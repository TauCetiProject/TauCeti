/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Basic

/-!
# The adjoint between normed signed hermitian spaces

Let `K` be a complete normed field with involution `σ`, finite-dimensional over a complete normed
subfield `F` fixed by `σ`, for instance a quadratic extension `E/F` of nonarchimedean local fields,
and let `(W₁, h₁)`, `(W₂, h₂)` be finite-dimensional signed hermitian spaces over `K` carrying
norms. Every `K`-linear map between them is continuous, and the adjoint `X ↦ X^τ` of
`TauCeti.signedHermitianHomAdjoint` is `σ`-semilinear, so it is `F`-linear but not `K`-linear.
This file bundles it as a continuous `F`-linear map
`(W₁ →L[K] W₂) →L[F] (W₂ →L[K] W₁)` (`TauCeti.signedHermitianHomAdjointL`), so that maps built
from the adjoint, such as the signed contraction `X ↦ -X X^τ`, can be differentiated and shown to
be analytic over `F`.

## Main definitions

* `TauCeti.signedHermitianHomAdjointL`: the adjoint `X ↦ X^τ` as a continuous `F`-linear map.
-/

public section

open Module

namespace TauCeti

variable {F K V₁ V₂ : Type*} [NontriviallyNormedField F] [CompleteSpace F]
  [NontriviallyNormedField K] [CompleteSpace K] [NormedAlgebra F K] [FiniteDimensional F K]
  [NormedAddCommGroup V₁] [NormedSpace K V₁] [NormedSpace F V₁] [IsScalarTower F K V₁]
  [NormedAddCommGroup V₂] [NormedSpace K V₂] [NormedSpace F V₂] [IsScalarTower F K V₂]
  [FiniteDimensional K V₁] [FiniteDimensional K V₂]
  {σ : K →+* K} {ε : ℤˣ} (H₁ : SignedHermitianSpace K V₁ σ ε) (H₂ : SignedHermitianSpace K V₂ σ ε)

/-- The adjoint `X ↦ X^τ` between two normed signed hermitian spaces, as a continuous `F`-linear
map, for a subfield `F` of scalars fixed by the involution `σ`. -/
noncomputable def signedHermitianHomAdjointL
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) :
    (V₁ →L[K] V₂) →L[F] (V₂ →L[K] V₁) :=
  haveI : FiniteDimensional F (V₁ →L[K] V₂) := Module.Finite.trans K _
  LinearMap.toContinuousLinearMap
    { toFun X := LinearMap.toContinuousLinearMap (signedHermitianHomAdjoint H₁ H₂ X)
      map_add' X Y := by ext; simp
      map_smul' c X := by
        ext v
        simp [signedHermitianHomAdjoint_smul_of_map_algebraMap H₁ H₂ (hσ c)] }

@[simp]
theorem coe_signedHermitianHomAdjointL_apply
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (X : V₁ →L[K] V₂) :
    (signedHermitianHomAdjointL H₁ H₂ hσ X : V₂ →ₗ[K] V₁) = signedHermitianHomAdjoint H₁ H₂ X :=
  (rfl)

@[simp]
theorem signedHermitianHomAdjointL_apply_apply
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (X : V₁ →L[K] V₂) (w : V₂) :
    signedHermitianHomAdjointL H₁ H₂ hσ X w = signedHermitianHomAdjoint H₁ H₂ X w :=
  (rfl)

/-- The continuous adjoint is involutive: `X^τ^τ = X`. -/
@[simp]
theorem signedHermitianHomAdjointL_signedHermitianHomAdjointL
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (X : V₁ →L[K] V₂) :
    signedHermitianHomAdjointL H₂ H₁ hσ (signedHermitianHomAdjointL H₁ H₂ hσ X) = X :=
  ContinuousLinearMap.coe_injective (by simp)

end TauCeti
