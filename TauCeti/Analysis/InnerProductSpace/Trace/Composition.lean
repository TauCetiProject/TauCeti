/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# The trace of a composition in orthonormal bases

For linear maps `A : W → V` and `B : V → W` between finite-dimensional inner product spaces over
`𝕜 = ℝ` or `ℂ`, and orthonormal bases `bᵢ` of `W` and `cⱼ` of `V`, the trace of `B ∘ A` is the
sum of products of the matrix coefficients of `A` and `B`:
`tr (B ∘ A) = ∑ᵢⱼ ⟪cⱼ, A bᵢ⟫ ⟪bᵢ, B cⱼ⟫`.

## Main statements

* `LinearMap.trace_comp_eq_sum_sum_inner_mul_inner`: the trace of a composition in orthonormal
  bases of the two spaces.
-/

public section

namespace LinearMap

open scoped InnerProductSpace

variable {𝕜 W V : Type*} [RCLike 𝕜] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- **The trace of a composition in orthonormal bases.** For orthonormal bases `bᵢ` of `W` and
`cⱼ` of `V`, `tr (B ∘ A) = ∑ᵢⱼ ⟪cⱼ, A bᵢ⟫ ⟪bᵢ, B cⱼ⟫`. -/
theorem trace_comp_eq_sum_sum_inner_mul_inner {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : W →ₗ[𝕜] V) (B : V →ₗ[𝕜] W) (b : OrthonormalBasis ι 𝕜 W) (c : OrthonormalBasis κ 𝕜 V) :
    trace 𝕜 W (B ∘ₗ A) = ∑ i, ∑ j, ⟪c j, A (b i)⟫_𝕜 * ⟪b i, B (c j)⟫_𝕜 := by
  classical
  rw [trace_eq_matrix_trace 𝕜 b.toBasis, toMatrix_comp b.toBasis c.toBasis b.toBasis,
    ← Matrix.transpose_transpose (toMatrix c.toBasis b.toBasis B),
    Matrix.trace_transpose_mul_eq_sum, Finset.sum_comm]
  simp only [Matrix.transpose_apply, toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, mul_comm]

end LinearMap
