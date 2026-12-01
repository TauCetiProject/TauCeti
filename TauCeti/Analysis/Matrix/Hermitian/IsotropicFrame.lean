/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Short duals for a Euclidean-orthogonal isotropic frame

Let the matrix `J` of a Hermitian form in Euclidean coordinates satisfy `J² = 1`.
For mutually Euclidean-orthogonal nonzero columns `Vᵢ` spanning a totally isotropic space,
`JVᵢ / ‖Vᵢ‖²` are isotropic dual columns, of lengths exactly `‖Vᵢ‖⁻¹`. They are also
orthogonal for the Hermitian form to any extra columns that were Euclidean-orthogonal to `V`.
In the split unitary group this permits retaining the negative middle vector of the
Gram–Schmidt frame while replacing the original duals by short ones.

The dual-vector step is used in `New.besselLength_le_of_norm_orthoFrame` in
[lsernau/grh-lean, `New/Spanning/Bessel/Basic.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/Basic.lean
-/

public section

open WithLp
open scoped InnerProductSpace

namespace Matrix

variable {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m]

/-- A Euclidean-orthogonal nonzero isotropic frame for a Hermitian involution has isotropic
Hermitian duals whose Euclidean lengths are the reciprocals of the frame lengths. The duals
are Hermitian-orthogonal to any auxiliary columns `Z` that are Euclidean-orthogonal to `V`. -/
theorem IsHermitian.exists_isotropic_dual_with_norm_eq_inv [DecidableEq m] [DecidableEq n]
    {J : Matrix m m 𝕜} (hJ : J.IsHermitian) (hJ₂ : J * J = 1)
    (V : Matrix m n 𝕜) (Z : Matrix m p 𝕜)
    (horth : Pairwise fun i j ↦ ⟪toLp 2 (V.col i), toLp 2 (V.col j)⟫_𝕜 = 0)
    (hne : ∀ i, V.col i ≠ 0) (hiso : Vᴴ * J * V = 0) (hZ : Zᴴ * V = 0) :
    ∃ W : Matrix m n 𝕜, Vᴴ * J * W = 1 ∧ Wᴴ * J * W = 0 ∧ Zᴴ * J * W = 0 ∧
      ∀ i, ‖toLp 2 (W.col i)‖ = ‖toLp 2 (V.col i)‖⁻¹ := by
  have hnz (i : n) : toLp 2 (V.col i) ≠ 0 := by simpa using hne i
  let : Finite n := (linearIndependent_of_ne_zero_of_inner_eq_zero hnz horth).finite
  let : Fintype n := Fintype.ofFinite n
  let d (i : n) : 𝕜 := (‖toLp 2 (V.col i)‖ : 𝕜) ^ 2
  let D := diagonal fun i ↦ (d i)⁻¹
  let W := J * V * D
  have hn (i : n) : ‖toLp 2 (V.col i)‖ ≠ 0 := norm_ne_zero_iff.mpr (hnz i)
  have hgram : Vᴴ * V = diagonal d := by
    ext i j
    rw [← inner_matrix_col_col]
    by_cases hij : i = j
    · subst j
      simpa only [diagonal_apply_eq, col, transpose_apply, of_apply, d] using
        (inner_self_eq_norm_sq_to_K (toLp 2 (V.col i)))
    · rw [diagonal_apply_ne _ hij]
      exact horth hij
  have hD : diagonal d * D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (by simp [d, hn i])
  have hstar : Dᴴ = D := by
    simp [D, d]
  have hJW : J * W = V * D := by
    dsimp only [W]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ₂, Matrix.one_mul]
  have hW : Wᴴ = D * (Vᴴ * J) := by
    simp only [W, conjTranspose_mul, hstar, hJ.eq]
  have hdual : Vᴴ * J * W = 1 := by
    rw [Matrix.mul_assoc, hJW, ← Matrix.mul_assoc, hgram, hD]
  refine ⟨W, hdual, ?_, ?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_assoc, hJW, hW]
    calc
      _ = D * (Vᴴ * J * V) * D := by simp only [Matrix.mul_assoc]
      _ = 0 := by simp [hiso]
  · rw [Matrix.mul_assoc, hJW, ← Matrix.mul_assoc, hZ, Matrix.zero_mul]
  · have hWW : Wᴴ * W = D := by
      rw [hW, Matrix.mul_assoc, hdual, mul_one]
    have he := inner_matrix_col_col W W i i
    rw [hWW] at he
    dsimp only [D] at he
    rw [diagonal_apply_eq] at he
    have hs : (‖toLp 2 (W.col i)‖ : 𝕜) ^ 2 = (d i)⁻¹ := by
      simpa only [inner_self_eq_norm_sq_to_K, col, transpose_apply, of_apply] using he
    apply (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))).mp
    exact RCLike.ofReal_injective (K := 𝕜) (by simpa [d, RCLike.ofReal_pow, inv_pow] using hs)

end Matrix
