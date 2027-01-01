/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.LinearAlgebra.Matrix.Triangular
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.Order.Extension.Linear
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Rigidity of triangular factors of a symmetric matrix

Let `N` be a matrix with unit diagonal, triangular for a partial order on its indices.
If `M` is triangular for the same order and `Nᵀ * M` is symmetric, then `M` is obtained
from `N` by rescaling its rows.

Over the integers the symmetric product remembers much more. A unimodular integral matrix
carrying one positive diagonal form to another has a single nonzero entry, equal to `1` or
`-1`, in each column. Consequently an integral matrix `N` as above is determined by
`Nᵀ * diagonal w * N` for positive weights `w`, without fixing the order for which it is
triangular. Integrality is essential: over the rational numbers the square-root-free
Cholesky factorizations of a positive definite matrix for two orders are usually different.

## Main results

* `Matrix.eq_diagonal_mul_of_isSymm_transpose_mul`: triangular factors of a symmetric
  product are proportional row by row.
* `Matrix.exists_perm_of_transpose_mul_diagonal_mul_eq_diagonal`: integral isometries of
  positive diagonal forms are signed permutations.
* `Matrix.eq_of_transpose_mul_diagonal_mul_eq`: integral unitriangular factors are unique,
  even for varying orders.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `N` and `M` are triangular for a partial order, `N` has unit diagonal and `Nᵀ * M` is
symmetric, then each row of `M` is the multiple of the row of `N` by the diagonal entry of `M`. -/
theorem eq_diagonal_mul_of_isSymm_transpose_mul {R : Type*} [CommRing R] [PartialOrder n]
    {N M : Matrix n n R} (hN : ∀ i j, ¬ j ≤ i → N i j = 0) (hN₁ : ∀ i, N i i = 1)
    (hM : ∀ i j, ¬ j ≤ i → M i j = 0) (h : (Nᵀ * M).IsSymm) : M = diagonal M.diag * N := by
  have hdet : IsUnit N.det := by
    simp [det_eq_prod_diag_of_apply_eq_zero_of_not_le hN, hN₁]
  let := N.invertibleOfIsUnitDet hdet
  let b : n → (LinearExtension n)ᵒᵈ := fun i ↦ OrderDual.toDual (toLinearExtension i)
  have tri {Y : Matrix n n R} (hY : ∀ i j, ¬ j ≤ i → Y i j = 0) : Y.BlockTriangular b :=
    fun i j hij ↦ hY i j fun hji ↦
      (toLinearExtension.monotone hji).not_gt (OrderDual.toDual_lt_toDual.mp hij)
  -- The quotient `Z` is both triangular and symmetric, hence diagonal.
  let Z := M * N⁻¹
  have hZ : Z.BlockTriangular b :=
    (tri hM).mul (blockTriangular_inv_of_blockTriangular (tri hN))
  have hZN : Z * N = M := by simp [Z, Matrix.mul_assoc]
  have hsymm : Zᵀ = Z := by
    have h₁ : Nᵀ * (Z * N) = Nᵀ * (Zᵀ * N) := by
      rw [hZN, ← Matrix.mul_assoc, ← transpose_mul, hZN, ← h.eq, transpose_mul, transpose_transpose]
    have h₂ := congrArg (fun Y ↦ (N⁻¹)ᵀ * Y * N⁻¹) h₁
    simpa [← Matrix.mul_assoc, ← transpose_mul] using h₂.symm
  have hdiag : Z = diagonal Z.diag := by
    ext i j
    obtain rfl | hij := eq_or_ne i j
    · simp
    rw [diagonal_apply_ne _ hij]
    have hb : b i ≠ b j := fun e ↦ hij (OrderDual.toDual.injective e)
    obtain hlt | hlt := hb.lt_or_gt
    · rw [← hsymm, transpose_apply, hZ hlt]
    · exact hZ hlt
  have hMZ : M.diag = Z.diag := by
    ext i
    rw [diag_apply, ← hZN, hdiag, diagonal_mul, hN₁, mul_one, diag_diagonal]
  rw [hMZ, ← hdiag, hZN]

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- An integral matrix with determinant `1` or `-1` which carries one positive diagonal form to
another is a signed permutation matrix. -/
theorem exists_perm_of_transpose_mul_diagonal_mul_eq_diagonal {X : Matrix n n ℤ}
    (hX : IsUnit X.det) {w w' : n → K} (hw : ∀ i, 0 < w i)
    (h : (X.map (Int.cast : ℤ → K))ᵀ * diagonal w * X.map Int.cast = diagonal w') :
    ∃ σ : Equiv.Perm n, ∀ k, IsUnit (X (σ k) k) ∧ ∀ j, j ≠ σ k → X j k = 0 := by
  obtain ⟨σ, hσ⟩ := exists_perm_forall_ne_zero_of_det_ne_zero hX.ne_zero
  refine ⟨σ, fun k ↦ ?_⟩
  have hXY : X.map (Int.cast : ℤ → K) * X⁻¹.map Int.cast = 1 := by
    rw [← Matrix.map_mul_intCast, mul_nonsing_inv X hX, Matrix.map_one _ Int.cast_zero Int.cast_one]
  -- The entries of the inverse are weighted transposed entries.
  have hY (j : n) : w' k * (X⁻¹ k j : K) = X j k * w j := by
    have hW : diagonal w' * X⁻¹.map Int.cast = (X.map (Int.cast : ℤ → K))ᵀ * diagonal w := by
      rw [← h, Matrix.mul_assoc _ (X.map _), hXY, Matrix.mul_one]
    simpa using congrFun₂ hW k j
  have hmul (j : n) : w' k * ((X⁻¹ k j * X j k : ℤ) : K) = (X j k : K) ^ 2 * w j := by
    rw [Int.cast_mul, ← mul_assoc, hY]
    ring
  have hw' : 0 < w' k := by
    have := congrFun₂ h k k
    rw [diagonal_apply_eq, Matrix.mul_apply] at this
    simp only [mul_diagonal, transpose_apply, map_apply] at this
    rw [← this]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨σ k, Finset.mem_univ _, ?_⟩
    · rw [mul_right_comm]
      exact mul_nonneg (mul_self_nonneg _) (hw j).le
    · rw [mul_right_comm]
      exact mul_pos (mul_self_pos.mpr (Int.cast_ne_zero.mpr (hσ k))) (hw _)
  have hnonneg (j : n) : 0 ≤ X⁻¹ k j * X j k := by
    have : 0 ≤ w' k * ((X⁻¹ k j * X j k : ℤ) : K) := by
      rw [hmul]
      exact mul_nonneg (sq_nonneg _) (hw j).le
    exact_mod_cast nonneg_of_mul_nonneg_right this hw'
  have hpos (j : n) (hj : X j k ≠ 0) : 0 < X⁻¹ k j * X j k := by
    refine (hnonneg j).lt_of_ne fun e ↦ ?_
    have := hmul j
    rw [← e, Int.cast_zero, mul_zero] at this
    exact (mul_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hj)) (hw j)).ne this
  have hsum : ∑ j, X⁻¹ k j * X j k = 1 := by
    rw [← Matrix.mul_apply, nonsing_inv_mul X hX, one_apply_eq]
  have hone : X⁻¹ k (σ k) * X (σ k) k = 1 :=
    le_antisymm (hsum ▸ Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ _))
      (hpos _ (hσ k))
  refine ⟨.of_mul_eq_one_right _ hone, fun j hj ↦ ?_⟩
  by_contra hne
  have := Finset.add_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ j) (Finset.mem_univ (σ k)) hj
  have := hpos j hne
  omega

/-- **Integral uniqueness of triangular diagonalizations.** Suppose that `N` is integral with
unit diagonal, and triangular for some partial order. If `N'` is integral with unit diagonal and
determinant `1` or `-1`, then an equality `Nᵀ * diagonal w * N = N'ᵀ * diagonal w' * N'` with
positive `w` forces `N = N'` and `w = w'`. In particular `N'` may be triangular for an unrelated
order. -/
theorem eq_of_transpose_mul_diagonal_mul_eq [PartialOrder n] {N N' : Matrix n n ℤ}
    (hN : ∀ i j, ¬ j ≤ i → N i j = 0) (hN₁ : ∀ i, N i i = 1)
    (hN' : IsUnit N'.det) (hN'₁ : ∀ i, N' i i = 1) {w w' : n → K} (hw : ∀ i, 0 < w i)
    (h : (N.map (Int.cast : ℤ → K))ᵀ * diagonal w * N.map Int.cast =
      (N'.map (Int.cast : ℤ → K))ᵀ * diagonal w' * N'.map Int.cast) : N = N' ∧ w = w' := by
  let X := N * N'⁻¹
  have hXN : X * N' = N := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hN', Matrix.mul_one]
  have hX : IsUnit X.det := by
    rw [det_mul, det_eq_prod_diag_of_apply_eq_zero_of_not_le hN]
    simpa [hN₁] using (isUnit_nonsing_inv_det_iff).mpr hN'
  have hinv : N'.map (Int.cast : ℤ → K) * N'⁻¹.map Int.cast = 1 := by
    rw [← Matrix.map_mul_intCast, mul_nonsing_inv _ hN',
      Matrix.map_one _ Int.cast_zero Int.cast_one]
  have hXw : (X.map (Int.cast : ℤ → K))ᵀ * diagonal w * X.map Int.cast = diagonal w' := by
    rw [Matrix.map_mul_intCast, transpose_mul]
    calc
      _ = (N'⁻¹.map (Int.cast : ℤ → K))ᵀ *
          ((N.map (Int.cast : ℤ → K))ᵀ * diagonal w * N.map Int.cast) * N'⁻¹.map Int.cast := by
        simp only [Matrix.mul_assoc]
      _ = (N'.map (Int.cast : ℤ → K) * N'⁻¹.map Int.cast)ᵀ * diagonal w' *
          (N'.map (Int.cast : ℤ → K) * N'⁻¹.map Int.cast) := by
        rw [h, transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = diagonal w' := by rw [hinv, transpose_one, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨σ, hσ⟩ := exists_perm_of_transpose_mul_diagonal_mul_eq_diagonal hX hw hXw
  -- Each row of `N` is, up to sign, a row of `N'`. Triangularity of `N` fixes the permutation.
  have hrow (k l : n) : N (σ k) l = X (σ k) k * N' k l := by
    rw [← hXN, Matrix.mul_apply]
    refine Finset.sum_eq_single k (fun j _ hj ↦ ?_) (by simp)
    rw [(hσ j).2 (σ k) fun e ↦ hj (σ.injective e).symm, zero_mul]
  have hle (k : n) : k ≤ σ k := by
    by_contra hk
    have := hN _ _ hk
    rw [hrow, hN'₁, mul_one] at this
    exact (hσ k).1.ne_zero this
  have hσ₁ : σ = 1 := by
    have hpow (m : ℕ) (k : n) : k ≤ (σ ^ m) k := by
      induction m with
      | zero => simp
      | succ m ih => exact ih.trans (by rw [pow_succ', Equiv.Perm.mul_apply]; exact hle _)
    ext k
    refine le_antisymm ?_ (hle k)
    have := hpow (orderOf σ - 1) (σ k)
    rwa [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ),
      pow_orderOf_eq_one] at this
  subst hσ₁
  have hX₁ : X = 1 := by
    ext i j
    obtain rfl | hij := eq_or_ne i j
    · simpa [hN₁, hN'₁] using (hrow i i).symm
    · rw [one_apply_ne hij, (hσ j).2 i (by simpa using hij)]
  refine ⟨by rw [← hXN, hX₁, Matrix.one_mul], diagonal_injective ?_⟩
  simpa [hX₁] using hXw

end Matrix
