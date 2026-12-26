/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Trace functions of the two Gram matrices of a rectangular matrix

For a rectangular matrix `A` over `ℝ` or `ℂ`, the Gram matrices `Aᴴ * A` and `A * Aᴴ` have the same
nonzero eigenvalues with the same multiplicities, but different sizes. So for a real function `f`
the traces of `f(Aᴴ * A)` and of `f(A * Aᴴ)` differ only by copies of `f 0`, and they agree when
`f 0 = 0`. This applies to the powers behind the Schatten norms and to `x ↦ -x log x`, whose trace
function is the von Neumann entropy.

## Main results

* `Matrix.trace_cfc_conjTranspose_mul_self_add`: the comparison for an arbitrary real function.
* `Matrix.trace_cfc_conjTranspose_mul_self`: `Tr f(Aᴴ * A) = Tr f(A * Aᴴ)` when `f 0 = 0`.
-/

public section

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The traces of a function of the two Gram matrices of an `m × n` matrix differ by the values at
`0` that account for their sizes:
`Tr f(Aᴴ * A) + card m • f 0 = Tr f(A * Aᴴ) + card n • f 0`. -/
theorem trace_cfc_conjTranspose_mul_self_add (A : Matrix m n 𝕜) (f : ℝ → ℝ) :
    (cfc f (Aᴴ * A)).trace + Fintype.card m • (f 0 : 𝕜) =
      (cfc f (A * Aᴴ)).trace + Fintype.card n • (f 0 : 𝕜) := by
  have hl := isHermitian_conjTranspose_mul_self A
  have hr := isHermitian_mul_conjTranspose_self A
  rw [hl.trace_cfc, hr.trace_cfc]
  rcases le_total (Fintype.card m) (Fintype.card n) with hle | hle
  · rw [hl.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hr (charpoly_mul_comm_of_le Aᴴ A hle)
      fun x ↦ (f x : 𝕜), add_right_comm, ← add_nsmul, Nat.sub_add_cancel hle, add_comm]
  · rw [hr.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul hl (charpoly_mul_comm_of_le A Aᴴ hle)
      fun x ↦ (f x : 𝕜), add_right_comm, ← add_nsmul, Nat.sub_add_cancel hle, add_comm]

/-- For a real function with `f 0 = 0`, the functions `f(Aᴴ * A)` and `f(A * Aᴴ)` of the two Gram
matrices of a rectangular matrix have the same trace. -/
theorem trace_cfc_conjTranspose_mul_self (A : Matrix m n 𝕜) {f : ℝ → ℝ} (hf : f 0 = 0) :
    (cfc f (Aᴴ * A)).trace = (cfc f (A * Aᴴ)).trace := by
  simpa [hf] using trace_cfc_conjTranspose_mul_self_add A f

end Matrix
