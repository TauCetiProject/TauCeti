/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Matrix
public import TauCeti.Analysis.CStarAlgebra.State.AmenableTrace.Tensor

/-!
# Examples of product traces

Under `M_k ⊗min M_l ≃ M_{kl}` the product `tr_k ⊗ tr_l` of the normalized traces is the normalized
trace `tr_{kl}`. For the matrix unit `e₁₁ ∈ M_2`, the product trace of `e₁₁ ⊗ e₁₁` is `1/4` and its
normalized 2-norm is `1/2`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder TensorProduct

namespace TauCeti.ProductTraceExample

open CStarMatrix CStarTensorProduct MinTensorProduct

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [PartialOrder (MinTensorProduct (CStarMatrix m m ℂ) (CStarMatrix n n ℂ))]
  [StarOrderedRing (MinTensorProduct (CStarMatrix m m ℂ) (CStarMatrix n n ℂ))]

/-- `tr_k ⊗ tr_l` is `tr_{kl}` under `M_k ⊗min M_l ≃ M_{kl}`. -/
theorem normalizedTrace_kroneckerEquiv
    (u : MinTensorProduct (CStarMatrix m m ℂ) (CStarMatrix n n ℂ)) :
    normalizedTrace (kroneckerEquiv m n u) =
      productFunctional normalizedTrace normalizedTrace u := by
  let φ : MinTensorProduct (CStarMatrix m m ℂ) (CStarMatrix n n ℂ) →CP
    CStarMatrix (m × n) (m × n) ℂ :=
      .ofClass (kroneckerEquiv m n).toNonUnitalStarAlgHom
  have hφ (v) : φ v = kroneckerEquiv m n v := StarAlgEquiv.toNonUnitalStarAlgHom_apply _ _
  have h : normalizedTrace.comp (.ofClass φ) =
      productFunctional (normalizedTrace (n := m)) (normalizedTrace (n := n)) :=
    eq_productFunctional fun x y ↦ by simp [hφ]
  simpa [hφ] using DFunLike.congr_fun h u

/-- `tr_k ⊗ tr_l` is an amenable trace. -/
example [DecidableEq n] : (productFunctional (normalizedTrace (n := m))
    (normalizedTrace (n := n))).IsAmenableTrace :=
  isAmenableTrace_normalizedTrace.productFunctional isAmenableTrace_normalizedTrace

section FinTwo

/-- The tensor `e₁₁ ⊗ e₁₁` of matrix units of `M_2`. -/
abbrev e : MinTensorProduct (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  of _ (matrixUnit 0 0 ⊗ₜ matrixUnit 0 0)

/-- The product trace of `e₁₁ ⊗ e₁₁`, read in `M_4`, is `1/4`. -/
theorem normalizedTrace_e : normalizedTrace (kroneckerEquiv (Fin 2) (Fin 2) e) = 1 / 4 := by
  rw [e, kroneckerEquiv_of_tmul]
  refine (normalizedTrace_kronecker _ _).trans ?_
  norm_num

/-- The normalized 2-norm of `e₁₁ ⊗ e₁₁` in `M_4` is `1/2`. -/
theorem normalizedTwoNorm_e : normalizedTwoNorm (kroneckerEquiv (Fin 2) (Fin 2) e) = 1 / 2 := by
  rw [e, kroneckerEquiv_of_tmul]
  refine (normalizedTwoNorm_kronecker _ _).trans ?_
  rw [normalizedTwoNorm_matrixUnit, ← mul_inv]
  norm_num

end FinTwo

end TauCeti.ProductTraceExample
