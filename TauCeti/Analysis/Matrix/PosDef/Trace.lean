/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# The trace form weighted by a positive definite matrix

Let `M` be a positive definite matrix over `𝕜 = ℝ` or `ℂ`. On Hermitian matrices `Z`, the
quadratic form `Z ↦ trace (M * Z * M * Z)` is positive definite. It is the square of the Frobenius
norm of `M^(1/2) Z M^(1/2)`, and is the quadratic form of the Kronecker product `Mᵀ ⊗ₖ M` at the
vectorization of `Z`. This is the weighted Frobenius norm in which the DFP and BFGS updates of
quasi-Newton methods are least-change updates.

## Main results

* `Matrix.PosDef.trace_mul_mul_mul_pos`: if `M` is positive definite and `Z` is a nonzero
  Hermitian matrix, then `0 < trace (M * Z * M * Z)`.
-/

public section

open scoped Kronecker ComplexOrder

namespace Matrix.PosDef

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- The trace form weighted by a positive definite matrix is positive definite on Hermitian
matrices: if `M` is positive definite and `Z` is a nonzero Hermitian matrix, then
`0 < trace (M * Z * M * Z)`. -/
theorem trace_mul_mul_mul_pos {M Z : Matrix n n 𝕜} (hM : M.PosDef) (hZ : Z.IsHermitian)
    (hZ0 : Z ≠ 0) : 0 < (M * Z * M * Z).trace := by
  -- The quadratic form of the positive definite matrix `Mᵀ ⊗ₖ M` at `vec Z` is
  -- `trace (Zᴴ * (M * Z * M))`.
  have h := (hM.transpose.kronecker hM).dotProduct_mulVec_pos (x := vec Z)
    (by rwa [Ne, vec_eq_zero_iff])
  rw [kronecker_mulVec_vec, transpose_transpose, star_vec_dotProduct_vec, hZ.eq] at h
  rwa [trace_mul_comm] at h

end Matrix.PosDef
