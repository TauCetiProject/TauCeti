/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Centering
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Classical scaling

For a dissimilarity matrix `Δ : Matrix ι ι ℝ` the doubly centred matrix is
`B = -½ H (Δ ∘ Δ) H`, where `H` is the centering matrix and `Δ ∘ Δ` squares entrywise. For the
distance matrix `Δᵢⱼ = ‖xᵢ - xⱼ‖` of points of a real inner product space, `B` is the Gram matrix
`Bᵢⱼ = ⟪xᵢ - m, xⱼ - m⟫` of the points centred at their centroid `m`. Conversely, for a symmetric
`Δ` with zero diagonal, `Bᵢᵢ + Bⱼⱼ - 2 Bᵢⱼ = Δᵢⱼ²`, so if `Δ` is also nonnegative, any Gram
factorization of `B` realizes `Δ` as a distance matrix. This is classical (Torgerson–Gower) scaling,
and gives Schoenberg's criterion with the dimension: a symmetric nonnegative `Δ` with zero diagonal
is the distance matrix of points of `ℝᵖ` exactly when `B` is positive semidefinite of rank at most
`p`.

## Main definitions

* `Matrix.doubleCenteredGram Δ`: the doubly centred matrix `-½ H (Δ ∘ Δ) H`.

## Main results

* `Matrix.doubleCenteredGram_apply`: its entries.
* `Matrix.doubleCenteredGram_dist`: for points of a real inner product space, it is the Gram
  matrix of the centred points.
* `Matrix.doubleCenteredGram_apply_add_apply_sub`: for symmetric `Δ` with zero diagonal,
  `Bᵢᵢ + Bⱼⱼ - 2 Bᵢⱼ = Δᵢⱼ²`.
* `Matrix.exists_euclidean_realization_iff`: Schoenberg's criterion with the dimension.

## References

* K. V. Mardia, J. T. Kent and J. M. Bibby, *Multivariate Analysis*, Academic Press, 1979,
  Theorem 14.2.1, p. 397.
* I. J. Schoenberg, *Remarks to Maurice Frechet's article*, Ann. of Math. 36 (1935), 724–732.

The double-centering computation is adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Geometry/GeometricStatistics.lean`
(`neg_half_mul_doubleCentered_sq_sub_eq`, `posSemidef_double_centering_iff_sq_euclidean_distances`).
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The doubly centred matrix `B = -½ H (Δ ∘ Δ) H` of a dissimilarity matrix `Δ`, where `H` is
the centering matrix and `Δ ∘ Δ` squares entrywise. -/
def doubleCenteredGram (Δ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (-(1 / 2 : ℝ)) • (centeringMatrix ι * Δ.map (· ^ 2) * centeringMatrix ι)

/-- The defining formula of the doubly centred matrix. -/
theorem doubleCenteredGram_def (Δ : Matrix ι ι ℝ) :
    doubleCenteredGram Δ =
      (-(1 / 2 : ℝ)) • (centeringMatrix ι * Δ.map (· ^ 2) * centeringMatrix ι) :=
  (rfl)

/-- Double centering preserves symmetry. -/
theorem IsSymm.doubleCenteredGram {Δ : Matrix ι ι ℝ} (h : Δ.IsSymm) :
    (doubleCenteredGram Δ).IsSymm := by
  simp only [doubleCenteredGram_def, IsSymm, transpose_smul, transpose_mul,
    transpose_centeringMatrix, (h.map (· ^ 2)).eq, Matrix.mul_assoc]

/-- Double centering preserves the Hermitian property for real matrices. -/
theorem IsHermitian.doubleCenteredGram {Δ : Matrix ι ι ℝ} (h : Δ.IsHermitian) :
    (doubleCenteredGram Δ).IsHermitian := by
  simpa only [isHermitian_iff_isSymm] using h.isSymm.doubleCenteredGram

/-- The entries of the doubly centred matrix, with `n = card ι`:
`Bᵢⱼ = -½ (Δᵢⱼ² - n⁻¹ ∑ₖ Δₖⱼ² - n⁻¹ ∑ₖ Δᵢₖ² + n⁻² ∑ₖ ∑ₗ Δₖₗ²)`. -/
theorem doubleCenteredGram_apply (Δ : Matrix ι ι ℝ) (i j : ι) :
    doubleCenteredGram Δ i j =
      -(1 / 2) * (Δ i j ^ 2 - (Fintype.card ι : ℝ)⁻¹ * ∑ k, Δ k j ^ 2 -
        (Fintype.card ι : ℝ)⁻¹ * ∑ k, Δ i k ^ 2 +
          (Fintype.card ι : ℝ)⁻¹ ^ 2 * ∑ k, ∑ l, Δ k l ^ 2) := by
  rw [doubleCenteredGram_def, Matrix.smul_apply, centeringMatrix_mul_mul_apply, smul_eq_mul]
  simp only [Matrix.map_apply]

/-- For a symmetric `Δ` with zero diagonal, the doubly centred matrix `B` satisfies
`Bᵢᵢ + Bⱼⱼ - 2 Bᵢⱼ = Δᵢⱼ²`. -/
theorem doubleCenteredGram_apply_add_apply_sub {Δ : Matrix ι ι ℝ} (hsymm : Δ.IsSymm)
    (hdiag : ∀ i, Δ i i = 0) (i j : ι) :
    doubleCenteredGram Δ i i + doubleCenteredGram Δ j j - 2 * doubleCenteredGram Δ i j =
      Δ i j ^ 2 := by
  have hcol (j : ι) : ∑ k, Δ k j ^ 2 = ∑ k, Δ j k ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hsymm.apply k j]
  rw [doubleCenteredGram_apply, doubleCenteredGram_apply, doubleCenteredGram_apply, hdiag i,
    hdiag j, hcol i, hcol j]
  ring

/-- For points `xᵢ` of a real inner product space, the doubly centred matrix of their distance
matrix is the Gram matrix of the centred points `xᵢ - m`, where `m = n⁻¹ ∑ⱼ xⱼ`. -/
theorem doubleCenteredGram_dist {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ι → E) :
    doubleCenteredGram (of fun i j ↦ dist (x i) (x j)) =
      gram ℝ fun i ↦ x i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, x j := by
  ext i j
  set y : ι → E := fun i ↦ x i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, x j with hy
  have : Nonempty ι := ⟨i⟩
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- The centred points sum to `0`.
  have hsum : ∑ k, y k = 0 := by
    simp [hy, Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn]
  have hd (k l : ι) : dist (x k) (x l) ^ 2 = ‖y k‖ ^ 2 + ‖y l‖ ^ 2 - 2 * ⟪y k, y l⟫ := by
    rw [dist_eq_norm, show x k - x l = y k - y l by simp only [hy, sub_sub_sub_cancel_right],
      norm_sub_sq_real]
    ring
  rw [doubleCenteredGram_apply, gram_apply]
  simp only [of_apply, hd, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner, ← inner_sum, hsum,
    inner_zero_left, inner_zero_right, mul_zero, sub_zero]
  field_simp
  ring

/-- **Classical scaling** (Schoenberg's criterion with the dimension): a symmetric nonnegative
matrix `Δ` with zero diagonal is the distance matrix of points of `ℝᵖ` exactly when its doubly
centred matrix `-½ H (Δ ∘ Δ) H` is positive semidefinite of rank at most `p`. -/
theorem exists_euclidean_realization_iff (Δ : Matrix ι ι ℝ) (hsymm : Δ.IsSymm)
    (hdiag : ∀ i, Δ i i = 0) (hnn : ∀ i j, 0 ≤ Δ i j) (p : ℕ) :
    (∃ x : ι → EuclideanSpace ℝ (Fin p), ∀ i j, Δ i j = dist (x i) (x j)) ↔
      (doubleCenteredGram Δ).PosSemidef ∧ (doubleCenteredGram Δ).rank ≤ p := by
  have hG := posSemidef_and_rank_le_iff_eq_gram (m := Fin p) (B := doubleCenteredGram Δ)
  rw [Fintype.card_fin] at hG
  rw [hG]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun i ↦ x i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, x j, ?_⟩
    rw [← doubleCenteredGram_dist]
    congr 1
    ext i j
    rw [of_apply]
    exact hx i j
  · rintro ⟨v, hv⟩
    refine ⟨v, fun i j ↦ ?_⟩
    have h := doubleCenteredGram_apply_add_apply_sub hsymm hdiag i j
    rw [hv, gram_apply, gram_apply, gram_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at h
    refine (sq_eq_sq₀ (hnn i j) dist_nonneg).1 ?_
    rw [← h, dist_eq_norm, norm_sub_sq_real]
    ring

end Matrix
