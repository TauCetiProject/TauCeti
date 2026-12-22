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
the columns `JVᵢ / ‖Vᵢ‖²` are isotropic duals of lengths exactly `‖Vᵢ‖⁻¹`
(`Matrix.IsHermitian.exists_isotropic_dual_with_norm_eq_inv`). They are also orthogonal for the
Hermitian form to any extra columns that are Euclidean-orthogonal to `V`. In the split unitary
group this keeps the negative middle vector of the Gram–Schmidt frame while it replaces the
original duals by short ones.

The proof goes through the Gram matrix `Vᴴ * V`. Its entries are the Euclidean inner products of
the columns (`Matrix.inner_toLp_col_col`), its diagonal entries are the squared column lengths
(`Matrix.conjTranspose_mul_self_apply_self`), and it is diagonal for orthogonal columns
(`Matrix.conjTranspose_mul_self_eq_diagonal_of_pairwise_inner_eq_zero`).

The choice of dual columns follows `New.besselLength_le_of_norm_orthoFrame` in
`grh/src/New/Spanning/Bessel/Basic.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), as adapted in
TauCetiProject/TauCeti#50785 by sqrt-of-2.
-/

public section

open WithLp
open scoped InnerProductSpace

namespace Matrix

variable {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m]

/-- The Euclidean inner product of column `i` of `A` with column `j` of `B` is the entry
`(Aᴴ * B) i j`. This is Mathlib's `Matrix.inner_matrix_col_col`, which is stated for the
transpose rows `Aᵀ i`, written for the columns `A.col i`; the two agree by definition of
`Matrix.col`. -/
theorem inner_toLp_col_col {n' : Type*} (A : Matrix m n' 𝕜) (B : Matrix m n 𝕜) (i : n')
    (j : n) : ⟪toLp 2 (A.col i), toLp 2 (B.col j)⟫_𝕜 = (Aᴴ * B) i j :=
  inner_matrix_col_col A B i j

/-- A diagonal entry of the Gram matrix `Aᴴ * A` is the squared Euclidean length of the
corresponding column. -/
theorem conjTranspose_mul_self_apply_self (A : Matrix m n 𝕜) (i : n) :
    (Aᴴ * A) i i = (‖toLp 2 (A.col i)‖ : 𝕜) ^ 2 := by
  rw [← inner_toLp_col_col, inner_self_eq_norm_sq_to_K]

/-- Pairwise Euclidean-orthogonal columns have a diagonal Gram matrix, with the squared column
lengths on the diagonal. -/
theorem conjTranspose_mul_self_eq_diagonal_of_pairwise_inner_eq_zero [DecidableEq n]
    {A : Matrix m n 𝕜}
    (h : Pairwise fun i j ↦ ⟪toLp 2 (A.col i), toLp 2 (A.col j)⟫_𝕜 = 0) :
    Aᴴ * A = diagonal fun i ↦ (‖toLp 2 (A.col i)‖ : 𝕜) ^ 2 := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [diagonal_apply_eq, conjTranspose_mul_self_apply_self]
  · rw [diagonal_apply_ne _ hij, ← inner_toLp_col_col, h hij]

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
  have hD : diagonal d * D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (by simp [d, hnz i])
  have hJW : J * W = V * D := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ₂, Matrix.one_mul]
  have hstar : Dᴴ = D := by
    simp [D, d]
  have hW : Wᴴ = D * (Vᴴ * J) := by
    simp only [W, conjTranspose_mul, hstar, hJ.eq]
  have hdual : Vᴴ * J * W = 1 := by
    rw [Matrix.mul_assoc, hJW, ← Matrix.mul_assoc,
      conjTranspose_mul_self_eq_diagonal_of_pairwise_inner_eq_zero horth, hD]
  refine ⟨W, hdual, ?_, ?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_assoc, hJW, hW]
    calc
      _ = D * (Vᴴ * J * V) * D := by simp only [Matrix.mul_assoc]
      _ = 0 := by simp [hiso]
  · rw [Matrix.mul_assoc, hJW, ← Matrix.mul_assoc, hZ, Matrix.zero_mul]
  · have hs := conjTranspose_mul_self_apply_self W i
    rw [hW, Matrix.mul_assoc, hdual, Matrix.mul_one] at hs
    simp only [D, diagonal_apply_eq] at hs
    apply (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))).mp
    exact RCLike.ofReal_injective (K := 𝕜)
      (by simpa [d, RCLike.ofReal_pow, inv_pow] using hs.symm)

end Matrix
