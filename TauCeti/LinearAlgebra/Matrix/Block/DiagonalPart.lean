/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The block-diagonal part of a matrix

A ranking of the indices defines a projection onto entries with equal row and column ranks.
The projection commutes with multiplication on either side by a matrix it fixes.
It also commutes with the conjugate transpose, so it preserves Hermitian matrices.

## References

The left and right multiplication lemmas generalize `New.blockDiagPart_mul_left` and
`New.blockDiagPart_mul_right` from grh-lean
(Apache 2.0, Copyright 2026 Anthropic, PBC). The declarations are in
[`src/Lib/DiscreteSeries/Holomorphic/MaximalCompactMinors.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Holomorphic/MaximalCompactMinors.lean).
The left multiplication lemma is used in
[`src/New/Appendix/DiscreteSeries/Localization.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/Localization.lean).
-/

public section

namespace Matrix

variable {m S α : Type*}

/-- The block-diagonal part of a matrix for a ranking `b` of its indices: the entries between
indices of equal rank, with all other entries replaced by zero. -/
def blockDiagonalPart [Zero S] [DecidableEq α] (M : Matrix m m S) (b : m → α) : Matrix m m S :=
  of fun i j ↦ if b i = b j then M i j else 0

@[simp]
theorem blockDiagonalPart_apply [Zero S] [DecidableEq α] (M : Matrix m m S) (b : m → α) (i j : m) :
    M.blockDiagonalPart b i j = if b i = b j then M i j else 0 :=
  (rfl)

/-- Taking the block diagonal part fixes a matrix whose off-block entries vanish. -/
theorem blockDiagonalPart_eq_self [Zero S] [DecidableEq α] {M : Matrix m m S} {b : m → α}
    (h : ∀ i j, b i ≠ b j → M i j = 0) : M.blockDiagonalPart b = M := by
  ext i j
  by_cases hij : b i = b j
  · simp [hij]
  · simp [hij, h i j hij]

@[simp]
theorem blockDiagonalPart_map [Zero S] [DecidableEq α] {T : Type*} [Zero T] (M : Matrix m m S)
    (b : m → α) {f : S → T} (hf : f 0 = 0) :
    (M.map f).blockDiagonalPart b = (M.blockDiagonalPart b).map f := by
  ext i j
  by_cases h : b i = b j <;> simp [h, hf]

/-- The conjugate transpose commutes with taking the block diagonal part. -/
@[simp]
theorem conjTranspose_blockDiagonalPart [AddMonoid S] [StarAddMonoid S] [DecidableEq α]
    (M : Matrix m m S) (b : m → α) : (M.blockDiagonalPart b)ᴴ = Mᴴ.blockDiagonalPart b := by
  ext i j
  by_cases h : b i = b j <;> simp [h, eq_comm]

/-- The block diagonal part of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.blockDiagonalPart [AddMonoid S] [StarAddMonoid S] [DecidableEq α]
    {M : Matrix m m S} (hM : M.IsHermitian) (b : m → α) : (M.blockDiagonalPart b).IsHermitian := by
  rw [IsHermitian, conjTranspose_blockDiagonalPart, hM.eq]

/-- Left multiplication by a block-diagonal matrix (`K.blockDiagonalPart ε = K`) commutes with
the block-diagonal projection. -/
theorem blockDiagonalPart_mul_of_blockDiagonalPart_eq_left [Fintype m]
    [NonUnitalNonAssocSemiring S] [DecidableEq α] {ε : m → α} {K : Matrix m m S}
    (hK : K.blockDiagonalPart ε = K) (A : Matrix m m S) :
    (K * A).blockDiagonalPart ε = K * A.blockDiagonalPart ε := by
  ext i j
  rw [blockDiagonalPart_apply, ← hK, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hij : ε i = ε j
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : ε i = ε k
    · simp [← hik, hij]
    · simp [hik]
  · simp only [hij, ↓reduceIte]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    by_cases hik : ε i = ε k
    · simp [← hik, hij]
    · simp [hik]

/-- Right multiplication by a block-diagonal matrix (`K.blockDiagonalPart ε = K`) commutes with
the block-diagonal projection. -/
theorem blockDiagonalPart_mul_of_blockDiagonalPart_eq_right [Fintype m]
    [NonUnitalNonAssocSemiring S] [DecidableEq α] {ε : m → α} {K : Matrix m m S}
    (hK : K.blockDiagonalPart ε = K) (A : Matrix m m S) :
    (A * K).blockDiagonalPart ε = A.blockDiagonalPart ε * K := by
  ext i j
  rw [blockDiagonalPart_apply, ← hK, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hij : ε i = ε j
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkj : ε k = ε j <;> simp [hkj, hij]
  · simp only [hij, ↓reduceIte]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    by_cases hkj : ε k = ε j <;> simp [hkj, hij]

/-- If `M` is block diagonal and `Λ` vanishes on the diagonal blocks of the partition `p`, then
so does the commutator `M * Λ - Λ * M`. -/
theorem mul_sub_mul_apply_eq_zero_of_forall_ne_apply_eq_zero
    {n κ R : Type*} [Fintype n] [NonUnitalNonAssocRing R] {p : n → κ}
    {M Λ : Matrix n n R} (hM : ∀ i j, p i ≠ p j → M i j = 0)
    (hΛ : ∀ i j, p i = p j → Λ i j = 0) {i j : n} (hij : p i = p j) : (M * Λ - Λ * M) i j = 0 := by
  classical
  have hM' := blockDiagonalPart_eq_self hM
  have hΛ' : Λ.blockDiagonalPart p = 0 := by
    ext a b
    by_cases hab : p a = p b
    · simp [hab, hΛ a b hab]
    · simp [hab]
  have h₁ := blockDiagonalPart_mul_of_blockDiagonalPart_eq_left hM' Λ
  have h₂ := blockDiagonalPart_mul_of_blockDiagonalPart_eq_right hM' Λ
  rw [hΛ', Matrix.mul_zero] at h₁
  rw [hΛ', Matrix.zero_mul] at h₂
  rw [Matrix.sub_apply, sub_eq_zero]
  simpa [hij] using Matrix.ext_iff.mpr (h₁.trans h₂.symm) i j

/-- Diagonal block projection commutes with multiplication on both sides by matrices
supported on the diagonal blocks. -/
theorem blockDiagonalPart_mul_mul_of_blockDiagonal {ι S α : Type*} [Fintype ι]
    [NonUnitalNonAssocSemiring S] [DecidableEq α] {μ : ι → α} {D E : Matrix ι ι S}
    (A : Matrix ι ι S)
    (hD : ∀ i j, μ i ≠ μ j → D i j = 0) (hE : ∀ i j, μ i ≠ μ j → E i j = 0) :
    (D * A * E).blockDiagonalPart μ = D * A.blockDiagonalPart μ * E := by
  rw [blockDiagonalPart_mul_of_blockDiagonalPart_eq_right (blockDiagonalPart_eq_self hE),
    blockDiagonalPart_mul_of_blockDiagonalPart_eq_left (blockDiagonalPart_eq_self hD)]

end Matrix
