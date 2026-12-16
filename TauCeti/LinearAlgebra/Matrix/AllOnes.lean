/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The averaging matrix `J / n`

For the all-ones matrix `J` on `n` indices, `J * J = n • J`. Hence the averaging matrix `J / n`
is an idempotent, and it has trace one when `n` is invertible. When `n` vanishes in the field,
`J / n` is the zero matrix, as `0⁻¹ = 0`.

## Main results

* `Matrix.allOnes_mul_allOnes`: `J * J = n • J`.
* `Matrix.isIdempotentElem_inv_card_smul_allOnes`: `J / n` is idempotent.
* `Matrix.trace_inv_card_smul_allOnes`: `J / n` has trace one when `n` is invertible.
-/

public section

namespace Matrix

/-- The square of the all-ones matrix `J` on `n` indices is `n • J`. -/
theorem allOnes_mul_allOnes {ι α : Type*} [Fintype ι] [NonAssocSemiring α] :
    (of fun _ _ => (1 : α) : Matrix ι ι α) * of (fun _ _ => 1) =
      (Fintype.card ι : α) • of fun _ _ => 1 := by
  ext x y
  simp [Matrix.mul_apply]

variable {ι K : Type*} [Fintype ι] [Field K]

/-- The averaging matrix `J / n` is idempotent. When `n` vanishes in `K` it is `0`, as `0⁻¹ = 0`. -/
theorem isIdempotentElem_inv_card_smul_allOnes :
    IsIdempotentElem ((Fintype.card ι : K)⁻¹ • of fun _ _ => (1 : K) : Matrix ι ι K) := by
  by_cases hι : (Fintype.card ι : K) = 0
  · simp [hι, IsIdempotentElem]
  rw [IsIdempotentElem, smul_mul_smul_comm, allOnes_mul_allOnes]
  simp [smul_smul, hι]

/-- The averaging matrix `J / n` has trace one when the number `n` of indices is invertible. -/
theorem trace_inv_card_smul_allOnes (hι : (Fintype.card ι : K) ≠ 0) :
    ((Fintype.card ι : K)⁻¹ • of fun _ _ => (1 : K) : Matrix ι ι K).trace = 1 := by
  simp [trace, hι]

end Matrix
