/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Commutative
public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Basic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Functional
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Matrix
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Scalar
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Unital
public import TauCeti.Analysis.CStarAlgebra.PositiveLinearFunctional.Gram
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.CStarAlgebra.State.Tracial
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Product states and product functionals on the minimal tensor product

The Gram matrix `[φ (aᵢ⋆ aⱼ)]` of a positive functional is positive semidefinite
(`TauCeti.posSemidef_map_star_mul`). For `z = Σ aᵢ ⊗ bᵢ` in the algebraic tensor
product, `(φ ⊗ ψ)(z⋆ z) = Σᵢⱼ φ (aᵢ⋆ aⱼ) ψ (bᵢ⋆ bⱼ)` is the sum of the entries of the Hadamard
product of two such Gram matrices, which is positive semidefinite by the Schur product theorem,
so it is nonnegative. By density and continuity the tensor product `φ ⊗ ψ` of completely positive
functionals is positive on `A ⊗min B` (`TauCeti.MinTensorProduct.tensorFunctionalCP_nonneg`,
bundled as `TauCeti.MinTensorProduct.tensorPositiveFunctional`). With
`TauCeti.MinTensorProduct.norm_tensorFunctionalCP` this shows that the tensor product of two
states is a state
(`TauCeti.MinTensorProduct.tensorFunctionalCP_mem_stateSpace`).

## Product functionals and product traces

For positive functionals `τ` of `A` and `γ` of `B`, `TauCeti.MinTensorProduct.productFunctional τ γ`
is the positive functional `τ ⊗ γ` of `A ⊗min B` with `(τ ⊗ γ)(a ⊗ b) = τ a * γ b`. It is
`TauCeti.MinTensorProduct.tensorPositiveFunctional` for `τ` and `γ`, which are completely positive
because `ℂ` is commutative.

Its norm is `‖τ‖ ‖γ‖`, and it factors through the slice maps:
`(τ ⊗ γ)(u) = τ ((id ⊗ γ) u) = γ ((τ ⊗ id) u)`
(`TauCeti.MinTensorProduct.productFunctional_eq_apply_ridCLM_lTensorCP` and
`TauCeti.MinTensorProduct.productFunctional_eq_apply_lidCLM_rTensorCP`), where the slices
`(id ⊗ γ) u ∈ A` and `(τ ⊗ id) u ∈ B` have norm at most `‖γ‖ ‖u‖` and `‖τ‖ ‖u‖`. The slice formulas
give `‖ω ⊗ ω' - τ ⊗ γ‖ ≤ ‖ω - τ‖ ‖ω'‖ + ‖τ‖ ‖ω' - γ‖`
(`TauCeti.MinTensorProduct.norm_productFunctional_sub_productFunctional_le`).

The product of two tracial states is a tracial state
(`PositiveContinuousLinearMap.IsTracialState.productFunctional`): the trace identity holds on
elementary tensors and extends by linearity and continuity in each variable. For matrix algebras,
`tr_m ⊗ tr_n` is `tr_{m × n}` under `M_m ⊗min M_n ≃ M_{m × n}`
(`TauCeti.MinTensorProduct.normalizedTrace_kroneckerEquiv`).

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*, II.9.7.
* N. P. Brown, *Invariant means and finite representation theory of C⋆-algebras*,
  Mem. Amer. Math. Soc. 184 (2006), no. 865, Proposition 3.5.7.
* M. Takesaki, *Theory of Operator Algebras I*, Chapter IV, §4.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix TensorProduct

namespace TauCeti.MinTensorProduct

open CStarTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [PartialOrder A]
  [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- `(φ ⊗ ψ)(z⋆ z) ≥ 0` for `z` in the algebraic tensor product `A ⊗[ℂ] B`, viewed in
`A ⊗min B`. -/
private theorem tensorFunctionalCP_of_star_mul_self_nonneg (φ : A →CP ℂ) (ψ : B →CP ℂ)
    (z : A ⊗[ℂ] B) :
    0 ≤ tensorFunctionalCP φ ψ (of (minCStarTensorNorm A B) (star z * z)) := by
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  have hP := posSemidef_map_star_mul φ fun p : S ↦ p.val.1
  have hQ := posSemidef_map_star_mul ψ fun p : S ↦ p.val.2
  have h := (hP.hadamard hQ).dotProduct_mulVec_nonneg fun _ ↦ 1
  convert h using 1
  rw [← Finset.sum_coe_sort S]
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum, TensorProduct.star_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, map_sum, tensorFunctionalCP_of_tmul, dotProduct,
    Matrix.mulVec, Matrix.hadamard_apply, Matrix.of_apply, Pi.star_apply, star_one, one_mul,
    mul_one]
  exact Finset.sum_comm

/-- **The tensor product of completely positive functionals is positive** on `A ⊗min B`. -/
theorem tensorFunctionalCP_nonneg [PartialOrder (MinTensorProduct A B)]
    [StarOrderedRing (MinTensorProduct A B)] (φ : A →CP ℂ) (ψ : B →CP ℂ)
    {x : MinTensorProduct A B} (hx : 0 ≤ x) : 0 ≤ tensorFunctionalCP φ ψ x := by
  obtain ⟨w, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  clear hx
  induction w using CStarTensorProduct.induction_on with
  | hp =>
    have hc : Continuous fun w : MinTensorProduct A B ↦ star w * w :=
      continuous_star.mul continuous_id
    exact isClosed_le continuous_const ((tensorFunctionalCP φ ψ).continuous.comp hc)
  | ih z => simpa [← map_star, ← map_mul] using tensorFunctionalCP_of_star_mul_self_nonneg φ ψ z

variable [PartialOrder (MinTensorProduct A B)] [StarOrderedRing (MinTensorProduct A B)]

/-- The tensor product `φ ⊗ ψ` of completely positive functionals, as a positive continuous
functional on `A ⊗min B`. -/
def tensorPositiveFunctional (φ : A →CP ℂ) (ψ : B →CP ℂ) : MinTensorProduct A B →P[ℂ] ℂ :=
  .mk₀ (tensorFunctionalCP φ ψ) fun _ ↦ tensorFunctionalCP_nonneg φ ψ

@[simp]
theorem tensorPositiveFunctional_apply (φ : A →CP ℂ) (ψ : B →CP ℂ) (x : MinTensorProduct A B) :
    tensorPositiveFunctional φ ψ x = tensorFunctionalCP φ ψ x :=
  (rfl)

@[simp]
theorem toContinuousLinearMap_tensorPositiveFunctional (φ : A →CP ℂ) (ψ : B →CP ℂ) :
    (tensorPositiveFunctional φ ψ).toContinuousLinearMap = tensorFunctionalCP φ ψ :=
  PositiveContinuousLinearMap.toContinuousLinearMap_mk₀ _ _

/-- **Product states**: the tensor product of two states is a state of `A ⊗min B`. -/
theorem tensorFunctionalCP_mem_stateSpace (φ : A →CP ℂ) (ψ : B →CP ℂ)
    (hφ : ‖φ.toContinuousLinearMap‖ = 1) (hψ : ‖ψ.toContinuousLinearMap‖ = 1) :
    StrongDual.toWeakDual (tensorFunctionalCP φ ψ) ∈ stateSpace (MinTensorProduct A B) :=
  (tensorPositiveFunctional φ ψ).toWeakDual_mem_stateSpace_iff.2 <| by
    rw [toContinuousLinearMap_tensorPositiveFunctional, norm_tensorFunctionalCP, hφ, hψ, mul_one]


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

/-- **The slice formula on the left**: `(τ ⊗ γ)(u) = τ ((id ⊗ γ) u)`, for the slice
`(id ⊗ γ) u ∈ A`. -/
theorem productFunctional_eq_apply_ridCLM_lTensorCP (τ : A →P[ℂ] ℂ) (γ : B →P[ℂ] ℂ)
    (u : MinTensorProduct A B) :
    productFunctional τ γ u =
      τ (ridCLM A (lTensorCP A γ.toPositiveLinearMap.toCompletelyPositiveMapOfCommCodomain u)) := by
  have h : (productFunctional τ γ : MinTensorProduct A B →L[ℂ] ℂ) = (τ : A →L[ℂ] ℂ) ∘L
      ridCLM A ∘L lTensorCP A γ.toPositiveLinearMap.toCompletelyPositiveMapOfCommCodomain :=
    continuousLinearMap_ext fun a b ↦ by simp [mul_comm]
  exact DFunLike.congr_fun h u

/-- **The slice formula on the right**: `(τ ⊗ γ)(u) = γ ((τ ⊗ id) u)`, for the slice
`(τ ⊗ id) u ∈ B`. -/
theorem productFunctional_eq_apply_lidCLM_rTensorCP (τ : A →P[ℂ] ℂ) (γ : B →P[ℂ] ℂ)
    (u : MinTensorProduct A B) :
    productFunctional τ γ u =
      γ (lidCLM B (rTensorCP B τ.toPositiveLinearMap.toCompletelyPositiveMapOfCommCodomain u)) := by
  have h : (productFunctional τ γ : MinTensorProduct A B →L[ℂ] ℂ) = (γ : B →L[ℂ] ℂ) ∘L
      lidCLM B ∘L rTensorCP B τ.toPositiveLinearMap.toCompletelyPositiveMapOfCommCodomain :=
    continuousLinearMap_ext fun a b ↦ by simp
  exact DFunLike.congr_fun h u

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder (MinTensorProduct A B)]
  [StarOrderedRing (MinTensorProduct A B)] in
/-- The slice `(id ⊗ γ) u ∈ A` has norm at most `‖γ‖ ‖u‖`. -/
theorem norm_ridCLM_lTensorCP_apply_le (γ : B →P[ℂ] ℂ) (u : MinTensorProduct A B) :
    ‖ridCLM A (lTensorCP A γ.toPositiveLinearMap.toCompletelyPositiveMapOfCommCodomain u)‖ ≤
      ‖(γ : B →L[ℂ] ℂ)‖ * ‖u‖ := by
  rw [norm_ridCLM_apply]
  refine (lTensorCP A _).le_of_opNorm_le ((norm_lTensorCP_le _).trans_eq ?_) u
  congr 1; ext; simp

omit [PartialOrder B] [StarOrderedRing B] [PartialOrder (MinTensorProduct A B)]
  [StarOrderedRing (MinTensorProduct A B)] in
/-- The slice `(τ ⊗ id) u ∈ B` has norm at most `‖τ‖ ‖u‖`. -/
theorem norm_lidCLM_rTensorCP_apply_le (τ : A →P[ℂ] ℂ) (u : MinTensorProduct A B) :
    ‖lidCLM B (rTensorCP B τ.toPositiveLinearMap.toCompletelyPositiveMapOfCommCodomain u)‖ ≤
      ‖(τ : A →L[ℂ] ℂ)‖ * ‖u‖ := by
  rw [norm_lidCLM_apply]
  refine (rTensorCP B _).le_of_opNorm_le ((norm_rTensorCP_le _).trans_eq ?_) u
  congr 1; ext; simp

/-- **Product functionals depend continuously on their factors**:
`‖ω ⊗ ω' - τ ⊗ γ‖ ≤ ‖ω - τ‖ ‖ω'‖ + ‖τ‖ ‖ω' - γ‖`. -/
theorem norm_productFunctional_sub_productFunctional_le (ω τ : A →P[ℂ] ℂ) (ω' γ : B →P[ℂ] ℂ) :
    ‖(productFunctional ω ω' : MinTensorProduct A B →L[ℂ] ℂ) - productFunctional τ γ‖ ≤
      ‖(ω : A →L[ℂ] ℂ) - τ‖ * ‖(ω' : B →L[ℂ] ℂ)‖ +
        ‖(τ : A →L[ℂ] ℂ)‖ * ‖(ω' : B →L[ℂ] ℂ) - γ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  -- `(ω - τ) ⊗ ω'` and `τ ⊗ (ω' - γ)`, each evaluated through a slice of `u`
  have h₁ : ‖productFunctional ω ω' u - productFunctional τ ω' u‖ ≤
      ‖(ω : A →L[ℂ] ℂ) - τ‖ * (‖(ω' : B →L[ℂ] ℂ)‖ * ‖u‖) := by
    simpa [productFunctional_eq_apply_ridCLM_lTensorCP] using
      ((ω : A →L[ℂ] ℂ) - τ).le_opNorm_of_le (norm_ridCLM_lTensorCP_apply_le ω' u)
  have h₂ : ‖productFunctional τ ω' u - productFunctional τ γ u‖ ≤
      ‖(ω' : B →L[ℂ] ℂ) - γ‖ * (‖(τ : A →L[ℂ] ℂ)‖ * ‖u‖) := by
    simpa [productFunctional_eq_apply_lidCLM_rTensorCP] using
      ((ω' : B →L[ℂ] ℂ) - γ).le_opNorm_of_le (norm_lidCLM_rTensorCP_apply_le τ u)
  calc _ = ‖productFunctional ω ω' u - productFunctional τ γ u‖ := by simp
    _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (productFunctional τ ω' u) _
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by ring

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

section Kronecker

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [PartialOrder (MinTensorProduct (CStarMatrix m m ℂ) (CStarMatrix n n ℂ))]
  [StarOrderedRing (MinTensorProduct (CStarMatrix m m ℂ) (CStarMatrix n n ℂ))]

/-- `tr_m ⊗ tr_n` is `tr_{m × n}` under `M_m(ℂ) ⊗min M_n(ℂ) ≃ M_{m × n}(ℂ)`. -/
@[simp]
theorem normalizedTrace_kroneckerEquiv
    (u : MinTensorProduct (CStarMatrix m m ℂ) (CStarMatrix n n ℂ)) :
    CStarMatrix.normalizedTrace (kroneckerEquiv m n u) =
      productFunctional CStarMatrix.normalizedTrace CStarMatrix.normalizedTrace u := by
  let φ : MinTensorProduct (CStarMatrix m m ℂ) (CStarMatrix n n ℂ) →CP
      CStarMatrix (m × n) (m × n) ℂ :=
    .ofClass (kroneckerEquiv m n).toNonUnitalStarAlgHom
  have hφ (v) : φ v = kroneckerEquiv m n v := StarAlgEquiv.toNonUnitalStarAlgHom_apply _ _
  have h : CStarMatrix.normalizedTrace.comp (.ofClass φ) =
      productFunctional (CStarMatrix.normalizedTrace (n := m))
        (CStarMatrix.normalizedTrace (n := n)) :=
    eq_productFunctional fun x y ↦ by simp [hφ]
  simpa [hφ] using DFunLike.congr_fun h u

end Kronecker

section FinKronecker

variable {k l : ℕ}
  [PartialOrder
    (MinTensorProduct (CStarMatrix (Fin k) (Fin k) ℂ) (CStarMatrix (Fin l) (Fin l) ℂ))]
  [StarOrderedRing
    (MinTensorProduct (CStarMatrix (Fin k) (Fin k) ℂ) (CStarMatrix (Fin l) (Fin l) ℂ))]

/-- `tr_k ⊗ tr_l` is `tr_{kl}` under `M_k ⊗min M_l ≃ M_{kl}`. -/
@[simp]
theorem normalizedTrace_finKroneckerEquiv
    (u : MinTensorProduct (CStarMatrix (Fin k) (Fin k) ℂ) (CStarMatrix (Fin l) (Fin l) ℂ)) :
    CStarMatrix.normalizedTrace (finKroneckerEquiv k l u) =
      productFunctional CStarMatrix.normalizedTrace CStarMatrix.normalizedTrace u := by
  rw [finKroneckerEquiv_apply, CStarMatrix.normalizedTrace_reindexₐ, normalizedTrace_kroneckerEquiv]

end FinKronecker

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
