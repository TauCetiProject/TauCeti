/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The resolvent of a Hermitian dilation

For a rectangular matrix `A`, the resolvent of the Hermitian block matrix
`D = [[0, Aᴴ], [A, 0]]` has diagonal blocks `z (AᴴA - z² I)⁻¹` and
`z (AAᴴ - z² I)⁻¹`. Its off-diagonal blocks use the same two Gram resolvents.
This identity lets the resolvent method for singular values work with a matrix linear
in the entries of `A`. Squaring the dilation gives the two Gram matrices on the diagonal,
and the dilation preserves the Euclidean operator norm. Conjugating by `diag(1, -1)` negates a
block matrix with zero diagonal blocks, so its spectrum is symmetric about `0`; in particular the
largest eigenvalue of the dilation is the operator norm of `A`, which is how tail bounds for
Hermitian matrices transfer to rectangular ones.

## References

* C. Bordenave and D. Chafaï, *Around the circular law*, Probability Surveys 9 (2012),
  Lemma 4.19.
-/

public section

noncomputable section

namespace Matrix

/-- The block dilation with off-diagonal blocks `Aᴴ` and `A` is Hermitian. -/
@[simp]
theorem isHermitian_fromBlocks_zero_conjTranspose {m n α : Type*} [AddMonoid α] [StarAddMonoid α]
    (A : Matrix m n α) : (fromBlocks 0 Aᴴ A 0).IsHermitian :=
  isHermitian_zero.fromBlocks (conjTranspose_conjTranspose A) isHermitian_zero

/-- The square of a rectangular Hermitian dilation is block diagonal with the two Gram matrices. -/
theorem fromBlocks_zero_conjTranspose_mul_self {m n α : Type*} [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring α] [Star α] (A : Matrix m n α) :
    fromBlocks 0 Aᴴ A 0 * fromBlocks 0 Aᴴ A 0 = fromBlocks (Aᴴ * A) 0 0 (A * Aᴴ) := by
  simp [fromBlocks_multiply]

open scoped Matrix.Norms.L2Operator in
/-- A rectangular matrix and its Hermitian dilation have the same Euclidean operator norm. -/
theorem l2_opNorm_fromBlocks_zero_conjTranspose {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [RCLike 𝕜] (A : Matrix m n 𝕜) :
    ‖fromBlocks 0 Aᴴ A 0‖ = ‖A‖ := by
  let H := fromBlocks 0 Aᴴ A 0
  have hblock : H.submatrix Sum.inr Sum.inl = A := by
    ext i j
    simp [H]
  have hle := l2_opNorm_submatrix_le H Sum.inr_injective Sum.inl_injective
  rw [hblock] at hle
  refine le_antisymm ?_ hle
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply (l2_opNorm_sq_le_iff (sq_nonneg ‖A‖)).mpr
  intro x
  simp only [fromBlocks_mulVec, zero_mulVec, zero_add, add_zero, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, ← Function.comp_apply (f := x), mul_add]
  exact add_le_add
    (by simpa only [l2_opNorm_conjTranspose] using Aᴴ.sum_norm_sq_mulVec_le (x ∘ Sum.inr))
    (A.sum_norm_sq_mulVec_le (x ∘ Sum.inl)) |>.trans_eq (add_comm _ _)

/-- A block matrix with zero diagonal blocks has the same spectrum as its negative: conjugation by
`fromBlocks 1 0 0 (-1)`, which is its own inverse, negates it. -/
theorem spectrum_neg_fromBlocks_zero₁₁_zero₂₂ {m n R α : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommSemiring R] [Ring α] [Algebra R α]
    (B : Matrix n m α) (C : Matrix m n α) :
    spectrum R (-fromBlocks 0 B C 0) = spectrum R (fromBlocks 0 B C 0) := by
  have hu : (fromBlocks 1 0 0 (-1) : Matrix (n ⊕ m) (n ⊕ m) α) * fromBlocks 1 0 0 (-1) = 1 := by
    simp [fromBlocks_multiply]
  let u : (Matrix (n ⊕ m) (n ⊕ m) α)ˣ := ⟨_, _, hu, hu⟩
  have h : -fromBlocks 0 B C 0 = u.val * fromBlocks 0 B C 0 * u⁻¹.val := by
    simp [u, fromBlocks_multiply, fromBlocks_neg]
  rw [h, spectrum.units_conjugate]

open scoped Matrix.Norms.L2Operator in
/-- The Hermitian dilation `[[0, Aᴴ], [A, 0]]` has an eigenvalue at least `t` whenever
`0 < t ≤ ‖A‖`: its largest eigenvalue is the Euclidean operator norm of `A`. -/
theorem exists_le_mem_spectrum_fromBlocks_zero_conjTranspose_of_le_norm {m n 𝕜 : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [RCLike 𝕜] (A : Matrix m n 𝕜)
    {t : ℝ} (ht : 0 < t) (h : t ≤ ‖A‖) :
    ∃ x ∈ spectrum ℝ (fromBlocks 0 Aᴴ A 0), t ≤ x := by
  rw [← l2_opNorm_fromBlocks_zero_conjTranspose] at h
  rcases (isHermitian_fromBlocks_zero_conjTranspose A).exists_le_mem_spectrum_or_of_le_norm ht h
    with h | h
  · exact h
  · rwa [spectrum_neg_fromBlocks_zero₁₁_zero₂₂] at h

open scoped Matrix.Norms.L2Operator in
/-- Hermitian dilation embeds a rectangular matrix into the square matrix `[[0, Aᴴ], [A, 0]]`.
It is continuous and real-linear for the Euclidean operator norms. -/
noncomputable def hermitianDilationCLM {n m K : Type*} [Fintype n] [Fintype m] [RCLike K] :
    Matrix n m K →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) K :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ fromBlocks 0 Aᴴ A 0
      map_add' := fun A B ↦ by
        simp [fromBlocks_add, conjTranspose_add]
      map_smul' := fun c A ↦ by
        simp [fromBlocks_smul, conjTranspose_smul] }

open scoped Matrix.Norms.L2Operator in
/-- The upper-right block of the Hermitian dilation is `Aᴴ` and the lower-left block is `A`. -/
@[simp]
theorem hermitianDilationCLM_apply {n m K : Type*} [Fintype n] [Fintype m] [RCLike K]
    (A : Matrix n m K) : hermitianDilationCLM A = fromBlocks 0 Aᴴ A 0 := (rfl)

open scoped Matrix.Norms.L2Operator in
/-- The rectangular Hermitian dilation map takes values in Hermitian matrices. -/
@[simp↓]
theorem isHermitian_hermitianDilationCLM {n m K : Type*} [Fintype n] [Fintype m] [RCLike K]
    (A : Matrix n m K) : (hermitianDilationCLM A).IsHermitian := by
  rw [hermitianDilationCLM_apply]
  exact isHermitian_fromBlocks_zero_conjTranspose A

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [RCLike 𝕜]

/-- The resolvent of the Hermitian dilation of a rectangular matrix, expressed in terms of the
resolvents of its two Gram matrices. -/
theorem inv_fromBlocks_zero_conjTranspose_sub_smul_one (A : Matrix m n 𝕜) {z : 𝕜}
    (hz : RCLike.im z ≠ 0) :
    let P := (Aᴴ * A - z ^ 2 • 1)⁻¹
    let Q := (A * Aᴴ - z ^ 2 • 1)⁻¹
    (fromBlocks 0 Aᴴ A 0 - z • 1)⁻¹ = fromBlocks (z • P) (Aᴴ * Q) (A * P) (z • Q) := by
  dsimp only
  let D := fromBlocks 0 Aᴴ A 0
  let P := Aᴴ * A - z ^ 2 • 1
  let Q := A * Aᴴ - z ^ 2 • 1
  have hd : D.IsHermitian := isHermitian_fromBlocks_zero_conjTranspose A
  have hblock (w : 𝕜) : D + w • 1 = fromBlocks (w • 1) Aᴴ A (w • 1) := by
    simp [D, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
  have hminus : D - z • 1 = fromBlocks (-z • 1) Aᴴ A (-z • 1) := by
    rw [sub_eq_add_neg, ← neg_smul, hblock]
  have hfactor : (D - z • 1) * (D + z • 1) = fromBlocks P 0 0 Q := by
    rw [hminus, hblock, fromBlocks_multiply]
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, P, Q, pow_two, sub_eq_add_neg, add_comm]
  have hunit : IsUnit (fromBlocks P 0 0 Q) := hfactor ▸
    (hd.isUnit_sub_smul_one_of_im_ne_zero hz).mul
      (by simpa only [map_neg, neg_ne_zero, neg_smul, sub_neg_eq_add] using
        hd.isUnit_sub_smul_one_of_im_ne_zero (z := -z) (by simpa using hz))
  obtain ⟨hp, hq⟩ := isUnit_fromBlocks_zero₂₁.mp hunit
  have hinv : (D - z • 1)⁻¹ = (D + z • 1) * fromBlocks P⁻¹ 0 0 Q⁻¹ := by
    apply inv_eq_right_inv
    rw [← Matrix.mul_assoc, hfactor, fromBlocks_multiply]
    simp [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hp),
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hq), fromBlocks_one]
  rw [hinv, hblock, fromBlocks_multiply]
  simp [P, Q]

end Matrix
