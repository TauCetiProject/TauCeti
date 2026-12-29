/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Kernel
import TauCeti.Analysis.Matrix.DeterminantBound.Hadamard
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Determinant

/-!
# Hadamard's bound for Pfaffians

The square of the Pfaffian of a skew matrix is its determinant, so Hadamard's inequality for
determinants bounds the Pfaffian of a skew matrix of size `n` with entries of norm at most `c` by
`(√n * c) ^ (n / 2)`. For a skew `2 × 2` matrix kernel with bounded entries, the Pfaffian at `k`
points is at most `(√(2k) * c) ^ k`. Divided by `k!` these bounds are summable, also after
multiplication by the `k`-th power of a constant, which makes the Fredholm Pfaffians of bounded skew
kernels with respect to finite measures converge.

## Main results

* `Matrix.norm_pfaffian_sq_le`: `‖Pf A‖² ≤ (√n * c) ^ n`.
* `TauCeti.norm_kernelPfaffian_le`: `‖pf [K (xᵢ, xⱼ)]‖ ≤ (√(2k) * c) ^ k`.
-/

public section

open Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Hadamard's bound for Pfaffians.** If every entry of a skew matrix `A` of size `n` has norm
at most `c`, then `‖Pf A‖² ≤ (√n * c) ^ n`. -/
theorem Matrix.norm_pfaffian_sq_le {n : Type*} [Fintype n] [LinearOrder n] {A : Matrix n n 𝕜}
    (hA : Aᵀ = -A) {c : ℝ} (hc : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.pfaffian‖ ^ 2 ≤ (√(Fintype.card n : ℝ) * c) ^ Fintype.card n := by
  have h0 (i : n) : A i i = 0 := self_eq_neg.1 (by simpa using congrFun₂ hA i i)
  rw [← norm_pow, pfaffian_sq A hA h0]
  exact norm_det_le_sqrt_card_mul_pow hc

/-- **Hadamard's bound for the Pfaffians of a kernel.** If the skew matrix kernel `K` has entries
of norm at most `c` at the points `x`, then its Pfaffian at these `k` points is at most
`(√(2k) * c) ^ k`. -/
theorem TauCeti.norm_kernelPfaffian_le {E κ : Type*} [Fintype κ] [LinearOrder κ]
    {K : E → E → Matrix (Fin 2) (Fin 2) 𝕜} {x : κ → E}
    (hK : ∀ i j, (K (x j) (x i))ᵀ = -K (x i) (x j)) {c : ℝ}
    (hc : ∀ i j σ τ, ‖K (x i) (x j) σ τ‖ ≤ c) :
    ‖kernelPfaffian K x‖ ≤ (√(2 * Fintype.card κ : ℝ) * c) ^ Fintype.card κ := by
  have hcard : Fintype.card (κ ×ₗ Fin 2) = 2 * Fintype.card κ := by
    rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin, mul_comm]
  have h := norm_pfaffian_sq_le (c := c)
    (kernelPairMatrix_transpose (K := fun i j ↦ K (x i) (x j)) hK id) fun p q ↦ by
      rw [kernelPairMatrix_apply]
      exact hc _ _ _ _
  rw [← kernelPfaffian_def, kernelPfaffian_comp K x, Function.comp_id, hcard, Nat.cast_mul,
    Nat.cast_ofNat, mul_comm 2 (Fintype.card κ), pow_mul] at h
  refine (sq_le_sq₀ (norm_nonneg _) ?_).1 h
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨i⟩⟩
  · simp
  · exact pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) ((norm_nonneg _).trans (hc i i 0 0))) _
