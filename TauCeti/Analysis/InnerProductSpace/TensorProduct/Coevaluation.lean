/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import TauCeti.LinearAlgebra.Trace.Coevaluation

/-!
# Dimension bounds from solutions of the zigzag equation

Let `E` and `F` be inner product spaces, and let `c : 𝕜 →L[𝕜] E ⊗ F` and `e : F ⊗ E →L[𝕜] 𝕜`
satisfy the zigzag equation. Writing `c 1 = ∑ xᵢ ⊗ yᵢ`, the zigzag equation says that the identity
of `E` is the finite rank operator `x ↦ ∑ e (yᵢ ⊗ x) • xᵢ`, whose trace is `∑ e (yᵢ ⊗ xᵢ)`. Hence
the Hilbert dimension of `E` is `e` applied to the flip of `c 1`
(`LinearMap.finrank_eq_apply_comm_of_zigzag`). Since the flip is an isometry, the dimension of
`E` is at most the product `‖c‖ ‖e‖` of the operator norms.

## Main statements

* `ContinuousLinearMap.finrank_le_norm_mul_norm_of_zigzag`: the dimension bound for continuous
  linear maps satisfying the zigzag equation.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, K-Theory 11 (1997), 103–159, §3.
-/

public section

open TensorProduct Module

/-- The Hilbert dimension of an inner product space `E` is at most `‖c‖ ‖e‖` when
`c : 𝕜 →L[𝕜] E ⊗ F` and `e : F ⊗ E →L[𝕜] 𝕜` satisfy the zigzag equation
`(E ◁ e) ∘ α ∘ (c ▷ E) = ρ⁻¹ ∘ λ`. -/
theorem ContinuousLinearMap.finrank_le_norm_mul_norm_of_zigzag {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (c : 𝕜 →L[𝕜] E ⊗[𝕜] F) (e : F ⊗[𝕜] E →L[𝕜] 𝕜)
    (h : ∀ x : E, TensorProduct.rid 𝕜 E
      (e.lTensor E (assocIsometry 𝕜 E F E (c.rTensor E (1 ⊗ₜ x)))) = x) :
    (finrank 𝕜 E : ℝ) ≤ ‖c‖ * ‖e‖ := by
  have hz : ∀ x : E, TensorProduct.rid 𝕜 E
      ((e : F ⊗[𝕜] E →ₗ[𝕜] 𝕜).lTensor E (TensorProduct.assoc 𝕜 E F E (c 1 ⊗ₜ x))) = x := by
    simpa [ContinuousLinearMap.rTensor_tmul] using h
  have hdim := LinearMap.finrank_eq_apply_comm_of_zigzag (e : F ⊗[𝕜] E →ₗ[𝕜] 𝕜) (c 1) hz
  calc (finrank 𝕜 E : ℝ) = ‖e (TensorProduct.comm 𝕜 E F (c 1))‖ := by
        rw [← RCLike.norm_natCast (K := 𝕜), hdim, coe_coe]
    _ ≤ ‖e‖ * ‖c 1‖ := by
        simpa using e.le_opNorm (TensorProduct.comm 𝕜 E F (c 1))
    _ ≤ ‖e‖ * ‖c‖ := by
        gcongr
        simpa using c.le_opNorm 1
    _ = ‖c‖ * ‖e‖ := mul_comm _ _
