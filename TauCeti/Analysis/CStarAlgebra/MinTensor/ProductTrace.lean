/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Commutative
public import TauCeti.Analysis.CStarAlgebra.MinTensor.ProductState
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Unital
public import TauCeti.Analysis.CStarAlgebra.State.Tracial
import TauCeti.Analysis.CStarAlgebra.MinTensor.Scalar

/-!
# Product functionals and product traces on the minimal tensor product

For positive functionals `τ` of `A` and `γ` of `B`, `TauCeti.MinTensorProduct.productFunctional τ γ`
is the positive functional `τ ⊗ γ` of `A ⊗min B` with `(τ ⊗ γ)(a ⊗ b) = τ a * γ b`. It is
`TauCeti.MinTensorProduct.tensorPositiveFunctional` for `τ` and `γ`, which are completely positive
because `ℂ` is commutative.

Its norm is `‖τ‖ ‖γ‖`, and it factors through the slice maps:
`(τ ⊗ γ)(u) = τ ((id ⊗ γ) u) = γ ((τ ⊗ id) u)`
(`TauCeti.MinTensorProduct.exists_productFunctional_eq_apply_left` and
`TauCeti.MinTensorProduct.exists_productFunctional_eq_apply_right`). The slice formulas bound the
difference of two product functionals with a common factor.

The product of two tracial states is a tracial state
(`PositiveContinuousLinearMap.IsTracialState.productFunctional`): the trace identity holds on
elementary tensors and extends by linearity and continuity in each variable.

## References

* N. P. Brown, *Invariant means and finite representation theory of C⋆-algebras*,
  Mem. Amer. Math. Soc. 184 (2006), no. 865, Proposition 3.5.7.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder TensorProduct

namespace TauCeti.MinTensorProduct

open CStarTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder A]
  [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] [PartialOrder (MinTensorProduct A B)]
  [StarOrderedRing (MinTensorProduct A B)]

/-- The **product functional** `τ ⊗ γ` on `A ⊗min B` of positive functionals `τ` of `A` and `γ`
of `B`, with `(τ ⊗ γ)(a ⊗ b) = τ a * γ b`. -/
def productFunctional (τ : A →P[ℂ] ℂ) (γ : B →P[ℂ] ℂ) : MinTensorProduct A B →P[ℂ] ℂ :=
  tensorPositiveFunctional τ.toPositiveLinearMap.toCompletelyPositiveMapOfCommCodomain
    γ.toPositiveLinearMap.toCompletelyPositiveMapOfCommCodomain

/-- `(τ ⊗ γ)(a ⊗ b) = τ a * γ b`. -/
@[simp]
theorem productFunctional_of_tmul (τ : A →P[ℂ] ℂ) (γ : B →P[ℂ] ℂ) (a : A) (b : B) :
    productFunctional τ γ (of (minCStarTensorNorm A B) (a ⊗ₜ b)) = τ a * γ b := by
  simp [productFunctional]

/-- A positive functional of `A ⊗min B` with value `τ a * γ b` at `a ⊗ b` is `τ ⊗ γ`. -/
theorem eq_productFunctional {τ : A →P[ℂ] ℂ} {γ : B →P[ℂ] ℂ} {Φ : MinTensorProduct A B →P[ℂ] ℂ}
    (h : ∀ a b, Φ (of (minCStarTensorNorm A B) (a ⊗ₜ b)) = τ a * γ b) :
    Φ = productFunctional τ γ :=
  PositiveContinuousLinearMap.toContinuousLinearMap_injective <|
    continuousLinearMap_ext fun a b ↦ by simp [h]

/-- `τ ⊗ γ` is `TauCeti.MinTensorProduct.tensorFunctionalCP` of any completely positive maps with
the values of `τ` and `γ`. -/
theorem productFunctional_apply_eq_tensorFunctionalCP {τ : A →P[ℂ] ℂ} {γ : B →P[ℂ] ℂ}
    {φ : A →CP ℂ} {ψ : B →CP ℂ} (hφ : ∀ a, φ a = τ a) (hψ : ∀ b, ψ b = γ b)
    (u : MinTensorProduct A B) : productFunctional τ γ u = tensorFunctionalCP φ ψ u := by
  have h : (productFunctional τ γ : MinTensorProduct A B →L[ℂ] ℂ) = tensorFunctionalCP φ ψ :=
    continuousLinearMap_ext fun a b ↦ by simp [hφ, hψ]
  exact DFunLike.congr_fun h u

/-- `‖τ ⊗ γ‖ = ‖τ‖ ‖γ‖`. -/
@[simp]
theorem norm_productFunctional (τ : A →P[ℂ] ℂ) (γ : B →P[ℂ] ℂ) :
    ‖(productFunctional τ γ : MinTensorProduct A B →L[ℂ] ℂ)‖ =
      ‖(τ : A →L[ℂ] ℂ)‖ * ‖(γ : B →L[ℂ] ℂ)‖ := by
  rw [productFunctional, toContinuousLinearMap_tensorPositiveFunctional, norm_tensorFunctionalCP]
  congr 2 <;> ext <;> simp

/-- **The slice formula on the left**: `(τ ⊗ γ)(u) = τ ((id ⊗ γ) u)` for a slice
`(id ⊗ γ) u ∈ A` that does not depend on `τ` and has norm at most `‖γ‖ ‖u‖`. -/
theorem exists_productFunctional_eq_apply_left (γ : B →P[ℂ] ℂ) (u : MinTensorProduct A B) :
    ∃ a : A, ‖a‖ ≤ ‖(γ : B →L[ℂ] ℂ)‖ * ‖u‖ ∧
      ∀ τ : A →P[ℂ] ℂ, productFunctional τ γ u = τ a := by
  let ψ : B →CP ℂ := γ.toPositiveLinearMap.toCompletelyPositiveMapOfCommCodomain
  have hψ : ψ.toContinuousLinearMap = (γ : B →L[ℂ] ℂ) := by ext; simp [ψ]
  refine ⟨ridCLM A (lTensorCP A ψ u), ?_, fun τ ↦ ?_⟩
  · rw [norm_ridCLM_apply, ← hψ]
    exact (lTensorCP A ψ).le_of_opNorm_le (norm_lTensorCP_le ψ) u
  · have h : (productFunctional τ γ : MinTensorProduct A B →L[ℂ] ℂ) =
        (τ : A →L[ℂ] ℂ) ∘L ridCLM A ∘L lTensorCP A ψ :=
      continuousLinearMap_ext fun a b ↦ by simp [ψ, mul_comm]
    exact DFunLike.congr_fun h u

/-- **The slice formula on the right**: `(τ ⊗ γ)(u) = γ ((τ ⊗ id) u)` for a slice
`(τ ⊗ id) u ∈ B` that does not depend on `γ` and has norm at most `‖τ‖ ‖u‖`. -/
theorem exists_productFunctional_eq_apply_right (τ : A →P[ℂ] ℂ) (u : MinTensorProduct A B) :
    ∃ b : B, ‖b‖ ≤ ‖(τ : A →L[ℂ] ℂ)‖ * ‖u‖ ∧
      ∀ γ : B →P[ℂ] ℂ, productFunctional τ γ u = γ b := by
  let φ : A →CP ℂ := τ.toPositiveLinearMap.toCompletelyPositiveMapOfCommCodomain
  have hφ : φ.toContinuousLinearMap = (τ : A →L[ℂ] ℂ) := by ext; simp [φ]
  refine ⟨lidCLM B (rTensorCP B φ u), ?_, fun γ ↦ ?_⟩
  · rw [norm_lidCLM_apply, ← hφ]
    exact (rTensorCP B φ).le_of_opNorm_le (norm_rTensorCP_le φ) u
  · have h : (productFunctional τ γ : MinTensorProduct A B →L[ℂ] ℂ) =
        (γ : B →L[ℂ] ℂ) ∘L lidCLM B ∘L rTensorCP B φ :=
      continuousLinearMap_ext fun a b ↦ by simp [φ]
    exact DFunLike.congr_fun h u

/-- If `τ` and `γ` satisfy the trace identity, then so does `τ ⊗ γ`. -/
theorem productFunctional_mul_comm {τ : A →P[ℂ] ℂ} {γ : B →P[ℂ] ℂ}
    (hτ : ∀ a a', τ (a * a') = τ (a' * a)) (hγ : ∀ b b', γ (b * b') = γ (b' * b))
    (u v : MinTensorProduct A B) :
    productFunctional τ γ (u * v) = productFunctional τ γ (v * u) := by
  let Φ : MinTensorProduct A B →L[ℂ] ℂ := productFunctional τ γ
  let m := ContinuousLinearMap.mul ℂ (MinTensorProduct A B)
  -- first for an elementary tensor `v`, then for all `v`
  have h (a : A) (b : B) : Φ ∘L m.flip (of _ (a ⊗ₜ b)) = Φ ∘L m (of _ (a ⊗ₜ b)) :=
    continuousLinearMap_ext fun a' b' ↦ by
      simp [Φ, m, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, hτ a', hγ b']
  have h' : Φ ∘L m u = Φ ∘L m.flip u :=
    continuousLinearMap_ext fun a b ↦ by simpa [m] using DFunLike.congr_fun (h a b) u
  simpa [Φ, m] using DFunLike.congr_fun h' v

section Unital

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] [PartialOrder A]
  [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] [PartialOrder (MinTensorProduct A B)]
  [StarOrderedRing (MinTensorProduct A B)]

/-- `(τ ⊗ γ)(a ⊗ 1) = τ a` when `γ 1 = 1`. -/
theorem productFunctional_comp_includeLeft (τ : A →P[ℂ] ℂ) {γ : B →P[ℂ] ℂ} (hγ : γ 1 = 1) :
    (productFunctional τ γ).comp (.ofClass (includeLeft (minCStarTensorNorm A B))) = τ := by
  ext a
  simp [hγ]

/-- `(τ ⊗ γ)(1 ⊗ b) = γ b` when `τ 1 = 1`. -/
theorem productFunctional_comp_includeRight {τ : A →P[ℂ] ℂ} (hτ : τ 1 = 1) (γ : B →P[ℂ] ℂ) :
    (productFunctional τ γ).comp (.ofClass (includeRight (minCStarTensorNorm A B))) = γ := by
  ext b
  simp [hτ]

end Unital

end TauCeti.MinTensorProduct

namespace PositiveContinuousLinearMap

open TauCeti TauCeti.MinTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder A]
  [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] [PartialOrder (MinTensorProduct A B)]
  [StarOrderedRing (MinTensorProduct A B)]

/-- **Product traces**: the product of tracial states of `A` and `B` is a tracial state of
`A ⊗min B`. -/
theorem IsTracialState.productFunctional {τ : A →P[ℂ] ℂ} {γ : B →P[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hγ : γ.IsTracialState) : (productFunctional τ γ).IsTracialState :=
  isTracialState_iff.2 ⟨by rw [norm_productFunctional, hτ.norm_eq_one, hγ.norm_eq_one, one_mul],
    productFunctional_mul_comm hτ.map_mul_comm hγ.map_mul_comm⟩

end PositiveContinuousLinearMap
