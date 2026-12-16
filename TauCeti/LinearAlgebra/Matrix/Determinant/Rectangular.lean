/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Determinants of rectangular products

Multilinearity of the determinant in its rows expands `det (A * B)`, for a rectangular middle
factor, as a weighted sum of determinants of row selections of `B`. When the middle index type
is strictly smaller, every such row selection repeats a row, so the product has determinant
zero over any commutative ring; no field or rank theory is needed. This also handles oversized
minors of pairing matrices. For a weighted Hermitian square `A * diagonal d * Aᴴ` over a star
ring, regrouping the expansion along the permutations of the rows gives the expansion of
`(card ι)! * det (A * diagonal d * Aᴴ)` as a sum of weighted squared column minors of `A`, over all
maps into the column index type.

## Main results

* `Matrix.det_mul_eq_sum_prod_mul_det_submatrix`: the expansion of `det (A * B)` for a
  rectangular middle factor, as a sum over maps into the middle index type.
* `Matrix.exists_det_submatrix_ne_zero_of_det_mul_ne_zero` selects a nonzero entry in each
  row of the first factor so the corresponding rows of the second form a nonzero minor.
* `Matrix.det_submatrix_eq_zero_of_apply_eq`: a submatrix with a repeated row index has
  determinant zero.
* `Matrix.injective_row_indices_of_det_submatrix_ne_zero` and
  `Matrix.injective_col_indices_of_det_submatrix_ne_zero` give injectivity of both index maps
  of a nonzero minor.
* `Matrix.det_mul_eq_zero_of_card_lt`: a square matrix factoring through a strictly smaller
  index type has determinant zero.
* `Matrix.factorial_mul_det_mul_diagonal_mul_conjTranspose`: `(card ι)! * det (A * diagonal d * Aᴴ)`
  is the sum over all maps `f` of `∏ i, d (f i)` times the squared column minor of `A` at `f`.

## References

* J. B. Hough, M. Krishnapur, Y. Peres, B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, University Lecture Series 51, AMS (2009), (4.5.2).
-/

public section

namespace Matrix

variable {ι m R : Type*} [CommRing R]

/-- **The determinant of a product through a rectangular middle factor.** For `A : ι × m` and
`B : m × ι`, the determinant of `A * B` is the sum, over all maps `f : ι → m`, of
`∏ i, A i (f i)` times the determinant of `B.submatrix f id`. This is multilinearity of the
determinant in the rows of `A * B`; after the repeated-row terms vanish, grouping the injective
terms by the image of `f` gives the Cauchy–Binet formula. -/
theorem det_mul_eq_sum_prod_mul_det_submatrix [Fintype ι] [DecidableEq ι] [Fintype m]
    (A : Matrix ι m R) (B : Matrix m ι R) :
    (A * B).det = ∑ f : ι → m, (∏ i, A i (f i)) * (B.submatrix f id).det := by
  have hrows : (A * B : ι → ι → R) = fun i ↦ ∑ j, A i j • (B j : ι → R) := by
    funext i
    rw [Matrix.mul_apply_eq_vecMul, Matrix.vecMul_eq_sum]
  have hsum := (detRowAlternating (R := R) (n := ι)).toMultilinearMap.map_sum
    (fun i j ↦ A i j • (B j : ι → R))
  simp only [AlternatingMap.coe_multilinearMap, MultilinearMap.map_smul_univ] at hsum
  rw [det, hrows, hsum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  -- Identify the row family `i ↦ B (f i)` with the row-selection matrix `B.submatrix f id`.
  have hsub : (fun i ↦ B (f i)) = B.submatrix f id := by
    funext i j
    simp only [Matrix.submatrix_apply, id_eq]
  simp only [smul_eq_mul, det, hsub, RingHom.id_apply]

/-- A nonzero determinant of a rectangular product selects a nonzero entry in each row
of the first factor such that the corresponding rows of the second form a nonzero minor. -/
theorem exists_det_submatrix_ne_zero_of_det_mul_ne_zero [Fintype ι] [DecidableEq ι] [Fintype m]
    {A : Matrix ι m R} {B : Matrix m ι R} (h : (A * B).det ≠ 0) :
    ∃ f : ι → m, (∀ i, A i (f i) ≠ 0) ∧ (B.submatrix f id).det ≠ 0 := by
  rw [det_mul_eq_sum_prod_mul_det_submatrix] at h
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨f, fun i hz ↦ left_ne_zero_of_mul hf (Finset.prod_eq_zero (Finset.mem_univ i) hz),
    right_ne_zero_of_mul hf⟩

/-- A submatrix with a repeated row index has determinant zero: if `f i = f j` for `i ≠ j`, rows
`i` and `j` of `A.submatrix f g` agree. -/
theorem det_submatrix_eq_zero_of_apply_eq {n : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix m n R) {f : ι → m} (g : ι → n) {i j : ι} (hij : i ≠ j) (hf : f i = f j) :
    (A.submatrix f g).det = 0 :=
  det_zero_of_row_eq hij (by ext k; simp [hf])

/-- The row indices of a nonzero minor are distinct. -/
theorem injective_row_indices_of_det_submatrix_ne_zero {n : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix m n R} {f : ι → m} {g : ι → n} (h : (A.submatrix f g).det ≠ 0) :
    Function.Injective f :=
  fun _ _ he ↦ by_contra fun hne ↦ h (det_submatrix_eq_zero_of_apply_eq A g hne he)

/-- The column indices of a nonzero minor are distinct. -/
theorem injective_col_indices_of_det_submatrix_ne_zero {n : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix m n R} {f : ι → m} {g : ι → n} (h : (A.submatrix f g).det ≠ 0) :
    Function.Injective g := by
  rw [← det_transpose, transpose_submatrix] at h
  exact injective_row_indices_of_det_submatrix_ne_zero h

/-- A square matrix factoring through a strictly smaller finite index type has determinant
zero, over any commutative ring. -/
theorem det_mul_eq_zero_of_card_lt [Fintype ι] [Fintype m] [DecidableEq ι]
    (M : Matrix ι m R) (N : Matrix m ι R)
    (h : Fintype.card m < Fintype.card ι) : (M * N).det = 0 := by
  rw [det_mul_eq_sum_prod_mul_det_submatrix]
  apply Finset.sum_eq_zero
  intro f _
  obtain ⟨a, b, hab, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f h
  rw [det_submatrix_eq_zero_of_apply_eq N id hab hf, mul_zero]

/-- **The determinant of a weighted Hermitian square, summed over all maps.** For `A : ι × κ`
and weights `d : κ → R` over a commutative star ring, `(card ι)! * det (A * diagonal d * Aᴴ)` is
the sum, over all maps `f : ι → κ`, of `∏ i, d (f i)` times `det M * star (det M)` for the column
minor `M = A.submatrix id f`. Maps that are not injective contribute `0`, and each set of
`card ι` columns is counted once for each of its orderings. -/
theorem factorial_mul_det_mul_diagonal_mul_conjTranspose [StarRing R] {κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ R) (d : κ → R) :
    ((Fintype.card ι).factorial : R) * (A * diagonal d * Aᴴ).det =
      ∑ f : ι → κ, (∏ i, d (f i)) * ((A.submatrix id f).det * star (A.submatrix id f).det) := by
  -- Expanding along the rows of `A`, the term of `f` is `T f`.
  set T : (ι → κ) → R := fun f ↦
    (∏ i, d (f i)) * ((∏ i, A i (f i)) * star (A.submatrix id f).det) with hT
  have hexp : (A * diagonal d * Aᴴ).det = ∑ f, T f := by
    rw [Matrix.mul_assoc, det_mul_eq_sum_prod_mul_det_submatrix]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hrow : (diagonal d * Aᴴ).submatrix f id =
        of fun i j ↦ d (f i) * (A.submatrix id f)ᴴ i j := by
      ext i j
      simp [diagonal_mul]
    rw [hrow, det_mul_column, det_conjTranspose]
    ring
  -- Precomposing `f` with a permutation `σ` multiplies the minor by the sign of `σ`.
  have hperm (f : ι → κ) (σ : Equiv.Perm ι) :
      T (f ∘ σ) = (∏ i, d (f i)) * star (A.submatrix id f).det *
        ((Equiv.Perm.sign σ : ℤ) * ∏ i, (A.submatrix id f)ᵀ (σ i) i) := by
    have hsub : A.submatrix id (f ∘ σ) = (A.submatrix id f).submatrix id σ := by
      simp [submatrix_submatrix]
    simp only [hT, Function.comp_apply, hsub, det_permute', star_mul', star_intCast,
      Equiv.prod_comp σ fun i ↦ d (f i), transpose_apply, submatrix_apply, id_eq]
    ring
  -- Summing over all permutations turns the row products into the minor itself.
  have hsum (f : ι → κ) : ∑ σ : Equiv.Perm ι, T (f ∘ σ) =
      (∏ i, d (f i)) * ((A.submatrix id f).det * star (A.submatrix id f).det) := by
    simp_rw [hperm, ← Finset.mul_sum, ← det_apply', det_transpose]
    ring
  calc ((Fintype.card ι).factorial : R) * (A * diagonal d * Aᴴ).det
      = ∑ _σ : Equiv.Perm ι, ∑ f, T f := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul, hexp]
    _ = ∑ σ : Equiv.Perm ι, ∑ f, T (f ∘ σ) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        exact (Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl κ)) T).symm
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ ↦ hsum f

end Matrix
