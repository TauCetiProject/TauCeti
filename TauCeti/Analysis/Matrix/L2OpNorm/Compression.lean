/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Operator norms of compressions

Euclidean operator norm bounds for the compressions `Vᴴ X W` of a matrix `X` by matrices `V` and `W`
of bounded norm.

## Main results

* `Matrix.l2_opNorm_conjTranspose_mul_mul_le`: `‖Vᴴ X W‖ ≤ d c d'` from bounds for the factors.
* `Filter.Eventually.tendsto_conjTranspose_mul_mul_zero`: compressions of matrices of norm tending
  to `0` by bounded matrices tend to `0`.
-/

public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- The norm of `Vᴴ X W` is at most the product of bounds for the norms of the factors. -/
theorem l2_opNorm_conjTranspose_mul_mul_le {n' m' : Type*} [Fintype n'] [DecidableEq n']
    [Fintype m'] [DecidableEq m'] {V : Matrix n m 𝕜} {X : Matrix n n' 𝕜} {W : Matrix n' m' 𝕜}
    {d c d' : ℝ} (hV : ‖V‖ ≤ d) (hX : ‖X‖ ≤ c) (hW : ‖W‖ ≤ d') : ‖Vᴴ * X * W‖ ≤ d * c * d' := by
  classical
  rw [← l2_opNorm_conjTranspose V] at hV
  exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg ((l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg hV hX (norm_nonneg _) ((norm_nonneg _).trans hX))) hW (norm_nonneg _)
    ((norm_nonneg _).trans hW))

/-- Let matrices `U k` with a fixed column type be bounded in norm. If the norms of the matrices
`X k` tend to `0`, then the compressions `(U k)ᴴ (X k) (U k)` tend to `0`. -/
theorem _root_.Filter.Eventually.tendsto_conjTranspose_mul_mul_zero {κ : Type*} {l : Filter κ}
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] {U : ∀ k, Matrix (ι k) m 𝕜}
    {D : ℝ} (hU : ∀ᶠ k in l, ‖U k‖ ≤ D) {X : ∀ k, Matrix (ι k) (ι k) 𝕜}
    (hX : Tendsto (fun k ↦ ‖X k‖) l (𝓝 0)) : Tendsto (fun k ↦ (U k)ᴴ * X k * U k) l (𝓝 0) := by
  exact squeeze_zero_norm' (hU.mono fun k hk ↦ l2_opNorm_conjTranspose_mul_mul_le hk le_rfl hk)
    (by simpa using (hX.const_mul D).mul_const D)

end Matrix
