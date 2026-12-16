/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The averaging matrix `J / n`

For the all-ones matrix `J` on `n` indices, `J * J = n • J`; more generally the product of two
rectangular all-ones matrices is the all-ones matrix scaled by the inner dimension. Hence the
averaging matrix `J / n` is an idempotent, and it has trace one when `n` is invertible. When `n`
vanishes in the field, `J / n` is the zero matrix, as `0⁻¹ = 0`.

## Main results

* `Matrix.of_one_mul_of_one`: the product of two all-ones matrices is `n J`, where `n` is the
  inner dimension.
* `Matrix.isIdempotentElem_inv_card_smul_allOnes`: `J / n` is idempotent.
* `Matrix.trace_inv_card_smul_allOnes`: `J / n` has trace one when `n` is invertible.
-/

public section

namespace Matrix

/-- The product of two all-ones matrices is the all-ones matrix scaled by the inner dimension:
`J J = n J`. -/
theorem of_one_mul_of_one {l m n R : Type*} [Fintype m] [NonAssocSemiring R] :
    of (fun (_ : l) (_ : m) ↦ (1 : R)) * of (fun (_ : m) (_ : n) ↦ (1 : R)) =
      (Fintype.card m : R) • of fun _ _ ↦ (1 : R) := by
  ext
  simp [Matrix.mul_apply]

variable {ι K : Type*} [Fintype ι] [Field K]

/-- The averaging matrix `J / n` is idempotent. When `n` vanishes in `K` it is `0`, as `0⁻¹ = 0`. -/
theorem isIdempotentElem_inv_card_smul_allOnes :
    IsIdempotentElem ((Fintype.card ι : K)⁻¹ • of fun _ _ => (1 : K) : Matrix ι ι K) := by
  by_cases hι : (Fintype.card ι : K) = 0
  · simp [hι, IsIdempotentElem]
  rw [IsIdempotentElem, smul_mul_smul_comm, of_one_mul_of_one]
  simp [smul_smul, hι]

/-- The averaging matrix `J / n` has trace one when the number `n` of indices is invertible. -/
theorem trace_inv_card_smul_allOnes (hι : (Fintype.card ι : K) ≠ 0) :
    ((Fintype.card ι : K)⁻¹ • of fun _ _ => (1 : K) : Matrix ι ι K).trace = 1 := by
  simp [trace, hι]

end Matrix
