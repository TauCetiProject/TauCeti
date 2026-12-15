/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Matrix.JacobiSOR
public import TauCeti.LinearAlgebra.Matrix.IrreduciblyDiagDominant
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# The Jacobi and Gauss–Seidel iterations under diagonal dominance

A square matrix `A` over a normed field is strictly diagonally dominant by rows if
`∑ j ∈ univ.erase i, ‖A i j‖ < ‖A i i‖` for every row `i`; this is the hypothesis of Mathlib's
`det_ne_zero_of_sum_row_lt_diag`, which makes such a matrix invertible. This file proves that for
such `A` the Jacobi iterates and the Gauss–Seidel iterates (the SOR iterates with `ω = 1`)
converge to the solution `A⁻¹ *ᵥ b` of `A *ᵥ x = b`, for every right-hand side `b` and every
starting vector `x₀`.

Both iteration matrices contract the maximum norm `‖v‖ = max i, ‖v i‖` on vectors by a factor
`q < 1`. For the Jacobi matrix, row `i` gives the factor `∑ j ≠ i, ‖A i j‖ / ‖A i i‖`. For the
Gauss–Seidel matrix, if `w = sorMatrix A 1 *ᵥ v` then `(D + L) *ᵥ w = -(U *ᵥ v)`, and row `i` of
this equation at an index where `‖w i‖ = ‖w‖` gives
`‖w‖ (‖A i i‖ - ∑ j < i, ‖A i j‖) ≤ (∑ j > i, ‖A i j‖) ‖v‖`. A matrix contracting the maximum
norm is topologically nilpotent (`Matrix.isTopologicallyNilpotent_of_norm_mulVec_le`), and the
iterates of a stationary iteration with topologically nilpotent iteration matrix tend to its fixed
point (`Matrix.tendsto_stationaryIterate_of_isFixedPt`), which is the solution of the system by
`Matrix.isFixedPt_jacobiMatrix_iff` and `Matrix.isFixedPt_sorMatrix_iff`.

Strictness is needed: `!![1, 1; 1, 1]` is diagonally dominant with equality and singular.

The file also proves that the Jacobi and the Gauss–Seidel matrices have spectral radius less than
one when `A` is irreducibly diagonally dominant (`Matrix.IsIrreduciblyDiagDominant`: weakly
dominant by rows, strictly in at least one row, with an irreducible matrix of norms), when its
transpose is, or when `A` is strictly diagonally dominant by columns. Here the diagonal entries
are nonzero, and for `‖μ‖ ≥ 1` the factorizations
`D * (μ - jacobiMatrix A) = μ • D + L + U` and `(D + L) * (μ - sorMatrix A 1) = μ • (D + L) + U`
show that `μ` is not an eigenvalue. Indeed, compared with `A`, both right-hand sides have the
diagonal multiplied by `μ` and the off-diagonal entries multiplied by `μ` or by `1`, so they
inherit each of these forms of dominance (scaled by `‖μ‖`) and are nonsingular, by Taussky's
theorem `Matrix.det_ne_zero_of_isIrreduciblyDiagDominant` or by Mathlib's
`det_ne_zero_of_sum_col_lt_diag`. The spectrum of a matrix is finite, so the spectral radius is
less than one.

Weak dominance without a strict row is not enough: for `!![1, 1; 1, 1]`, which is irreducible,
the Jacobi matrix has the eigenvalue `-1` and the Gauss–Seidel matrix the eigenvalue `1`.

## Main declarations

* `Matrix.diag_ne_zero_of_sum_row_lt_diag`, `Matrix.diag_ne_zero_of_sum_col_lt_diag`: the
  diagonal entries of a matrix strictly diagonally dominant by rows or by columns are nonzero.
* `Matrix.exists_norm_jacobiMatrix_mulVec_le_of_sum_row_lt_diag`,
  `Matrix.exists_norm_sorMatrix_one_mulVec_le_of_sum_row_lt_diag`: the Jacobi and the
  Gauss–Seidel matrices contract the maximum norm by a factor `q < 1`.
* `Matrix.isTopologicallyNilpotent_jacobiMatrix_of_sum_row_lt_diag`,
  `Matrix.isTopologicallyNilpotent_sorMatrix_one_of_sum_row_lt_diag`: their powers tend to `0`.
* `Matrix.tendsto_jacobiIterate_of_sum_row_lt_diag`,
  `Matrix.tendsto_sorIterate_one_of_sum_row_lt_diag`: the Jacobi and the Gauss–Seidel iterates
  tend to `A⁻¹ *ᵥ b`.
* `Matrix.IsIrreduciblyDiagDominant.spectralRadius_jacobiMatrix_lt_one`,
  `Matrix.IsIrreduciblyDiagDominant.spectralRadius_sorMatrix_one_lt_one`: the Jacobi and the
  Gauss–Seidel matrices of an irreducibly diagonally dominant matrix have spectral radius less
  than one.
* `Matrix.spectralRadius_jacobiMatrix_lt_one_of_isIrreduciblyDiagDominant_transpose`,
  `Matrix.spectralRadius_sorMatrix_one_lt_one_of_isIrreduciblyDiagDominant_transpose`: the same
  when the transpose is irreducibly diagonally dominant.
* `Matrix.spectralRadius_jacobiMatrix_lt_one_of_sum_col_lt_diag`,
  `Matrix.spectralRadius_sorMatrix_one_lt_one_of_sum_col_lt_diag`: the same for a matrix strictly
  diagonally dominant by columns.

## References

* Yousef Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003:
  Theorem 4.9, p. 121. Saad's Definition 4.5 states dominance with sums over a column, while the
  proof of Theorem 4.9 uses sums over a row; the contraction statements here are in the row
  form, and the spectral radius statements cover irreducible dominance by rows and by columns and
  strict dominance by columns.
* W. Auzinger and J. M. Melenk, *Iterative Solution of Large Linear Systems*, lecture notes,
  TU Wien, 2023: Theorem 5.5, p. 37, for the Jacobi and Gauss–Seidel matrices of an irreducibly
  diagonally dominant matrix.
-/

public section

open Filter Finset Topology

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [NormedField 𝕜] {A : Matrix ι ι 𝕜}

/-- The diagonal entries of a matrix that is strictly diagonally dominant by rows are nonzero. -/
theorem diag_ne_zero_of_sum_row_lt_diag {α : Type*} [NormedAddCommGroup α] [DecidableEq ι]
    {M : Matrix ι ι α} (h : ∀ i, ∑ j ∈ univ.erase i, ‖M i j‖ < ‖M i i‖) (i : ι) : M i i ≠ 0 :=
  norm_pos_iff.mp ((sum_nonneg fun _ _ ↦ norm_nonneg _).trans_lt (h i))

/-- The diagonal entries of a matrix that is strictly diagonally dominant by columns are
nonzero. -/
theorem diag_ne_zero_of_sum_col_lt_diag {α : Type*} [NormedAddCommGroup α] [DecidableEq ι]
    {M : Matrix ι ι α} (h : ∀ i, ∑ j ∈ univ.erase i, ‖M j i‖ < ‖M i i‖) (i : ι) : M i i ≠ 0 :=
  diag_ne_zero_of_sum_row_lt_diag (M := Mᵀ) (by simpa only [transpose_apply] using h) i

/-- Finitely many reals below `1` have a common bound `q` with `0 ≤ q < 1`. -/
private theorem exists_nonneg_lt_one_forall_le {β : Type*} [Finite β] {f : β → ℝ}
    (h : ∀ i, f i < 1) : ∃ q, 0 ≤ q ∧ q < 1 ∧ ∀ i, f i ≤ q := by
  obtain ⟨⟨q, hq⟩, hfq⟩ := Finite.exists_le fun i ↦ (⟨f i, h i⟩ : Set.Iio (1 : ℝ))
  exact ⟨max q 0, le_max_right _ _, max_lt hq one_pos,
    fun i ↦ le_max_of_le_left (Subtype.mk_le_mk.mp (hfq i))⟩

section Jacobi

variable [DecidableEq ι]

/-- Row `i` of the Jacobi matrix applied to `v` is bounded by
`(∑ j ∈ univ.erase i, ‖A i j‖) / ‖A i i‖` times the maximum norm of `v`. -/
private theorem norm_jacobiMatrix_mulVec_apply_le (hA : ∀ i, A i i ≠ 0) (v : ι → 𝕜) (i : ι) :
    ‖(jacobiMatrix A *ᵥ v) i‖ ≤ (∑ j ∈ univ.erase i, ‖A i j‖) / ‖A i i‖ * ‖v‖ := by
  have hJ (j : ι) : jacobiMatrix A i j = (1 : Matrix ι ι 𝕜) i j - (A i i)⁻¹ * A i j := by
    rw [jacobiMatrix_apply fun i ↦ (hA i).isUnit, Ring.inverse_eq_inv']
  rw [mulVec, dotProduct, ← sum_erase (a := i) _ (by simp [hJ, hA i]), sum_div, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj ↦ ?_)
  have hJj : ‖jacobiMatrix A i j‖ = ‖A i j‖ / ‖A i i‖ := by
    simp [hJ, one_apply_ne (ne_of_mem_erase hj).symm, div_eq_inv_mul]
  rw [norm_mul, hJj]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (by positivity)

/-- The Jacobi matrix of a matrix that is strictly diagonally dominant by rows contracts the
maximum norm on vectors: `‖jacobiMatrix A *ᵥ v‖ ≤ q * ‖v‖` for some `q < 1` and every `v`. One
can take `q` to be the largest of the ratios `(∑ j ∈ univ.erase i, ‖A i j‖) / ‖A i i‖`. -/
theorem exists_norm_jacobiMatrix_mulVec_le_of_sum_row_lt_diag
    (h : ∀ i, ∑ j ∈ univ.erase i, ‖A i j‖ < ‖A i i‖) :
    ∃ q < 1, ∀ v, ‖jacobiMatrix A *ᵥ v‖ ≤ q * ‖v‖ := by
  have hA := diag_ne_zero_of_sum_row_lt_diag h
  obtain ⟨q, hq0, hq, hfq⟩ := exists_nonneg_lt_one_forall_le fun i ↦
    (div_lt_one (norm_pos_iff.mpr (hA i))).mpr (h i)
  refine ⟨q, hq, fun v ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_⟩
  exact (norm_jacobiMatrix_mulVec_apply_le hA v i).trans
    (mul_le_mul_of_nonneg_right (hfq i) (norm_nonneg v))

/-- The Jacobi matrix of a matrix that is strictly diagonally dominant by rows is topologically
nilpotent: its powers tend to `0`. -/
theorem isTopologicallyNilpotent_jacobiMatrix_of_sum_row_lt_diag
    (h : ∀ i, ∑ j ∈ univ.erase i, ‖A i j‖ < ‖A i i‖) :
    IsTopologicallyNilpotent (jacobiMatrix A) :=
  let ⟨_, hq, hv⟩ := exists_norm_jacobiMatrix_mulVec_le_of_sum_row_lt_diag h
  isTopologicallyNilpotent_of_norm_mulVec_le hq hv

/-- If `A` is strictly diagonally dominant by rows, the Jacobi iterates for `A *ᵥ x = b` converge
to the solution `A⁻¹ *ᵥ b` from every starting vector `x₀` (Saad, Theorem 4.9). -/
theorem tendsto_jacobiIterate_of_sum_row_lt_diag
    (h : ∀ i, ∑ j ∈ univ.erase i, ‖A i j‖ < ‖A i i‖) (b x₀ : ι → 𝕜) :
    Tendsto (jacobiIterate A b x₀) atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  have hdet : IsUnit A.det := (det_ne_zero_of_sum_row_lt_diag h).isUnit
  rw [jacobiIterate_def]
  refine tendsto_stationaryIterate_of_isFixedPt _ _ _
    (isTopologicallyNilpotent_jacobiMatrix_of_sum_row_lt_diag h) ?_
  rw [isFixedPt_jacobiMatrix_iff fun i ↦ (diag_ne_zero_of_sum_row_lt_diag h i).isUnit,
    mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

end Jacobi

section GaussSeidel

variable [LinearOrder ι]

/-- For `i ≠ j`, the entry `A i j` lies in exactly one of the strictly lower and the strictly
upper triangular parts of `A`, so the off-diagonal row sum of norms splits into the row sums of
norms of the two parts. -/
private theorem sum_norm_strictLowerPart_add_sum_norm_strictUpperPart (A : Matrix ι ι 𝕜)
    (i : ι) :
    ∑ j, ‖strictLowerPart A i j‖ + ∑ j, ‖strictUpperPart A i j‖ = ∑ j ∈ univ.erase i, ‖A i j‖ := by
  rw [← sum_add_distrib, ← sum_erase (a := i) _ (by simp)]
  refine sum_congr rfl fun j hj ↦ ?_
  rcases (ne_of_mem_erase hj).lt_or_gt with hji | hij
  · simp [hji, hji.not_gt]
  · simp [hij, hij.not_gt]

/-- Row `i` of the Gauss–Seidel equation `(D + L) *ᵥ w = -(U *ᵥ v)` for
`w = sorMatrix A 1 *ᵥ v`, in norms. -/
private theorem norm_mul_norm_sorMatrix_one_mulVec_apply_le (hA : ∀ i, A i i ≠ 0)
    (v : ι → 𝕜) (i : ι) :
    ‖A i i‖ * ‖(sorMatrix A 1 *ᵥ v) i‖ ≤
      (∑ j, ‖strictLowerPart A i j‖) * ‖sorMatrix A 1 *ᵥ v‖ +
        (∑ j, ‖strictUpperPart A i j‖) * ‖v‖ := by
  set w := sorMatrix A 1 *ᵥ v
  have hsplit := diagonal_add_smul_strictLowerPart_mul_sorMatrix (fun i ↦ (hA i).isUnit) 1
  simp only [one_smul, sub_self, zero_smul, zero_sub] at hsplit
  have hw : diagonal A.diag *ᵥ w + strictLowerPart A *ᵥ w = -(strictUpperPart A *ᵥ v) := by
    rw [← add_mulVec, mulVec_mulVec, hsplit, neg_mulVec]
  have hwi : A i i * w i = -(strictLowerPart A *ᵥ w) i - (strictUpperPart A *ᵥ v) i := by
    have := congrFun hw i
    simp only [Pi.add_apply, Pi.neg_apply, mulVec_diagonal, diag_apply] at this
    linear_combination this
  rw [← norm_mul, hwi, sub_eq_add_neg, ← neg_add, norm_neg]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_mulVec_apply_le _ _ _) (norm_mulVec_apply_le _ _ _))

/-- The Gauss–Seidel matrix `sorMatrix A 1` of a matrix that is strictly diagonally dominant by
rows contracts the maximum norm on vectors: `‖sorMatrix A 1 *ᵥ v‖ ≤ q * ‖v‖` for some `q < 1` and
every `v`. One can take `q` to be the largest of the ratios
`(∑ j > i, ‖A i j‖) / (‖A i i‖ - ∑ j < i, ‖A i j‖)`. -/
theorem exists_norm_sorMatrix_one_mulVec_le_of_sum_row_lt_diag
    (h : ∀ i, ∑ j ∈ univ.erase i, ‖A i j‖ < ‖A i i‖) :
    ∃ q < 1, ∀ v, ‖sorMatrix A 1 *ᵥ v‖ ≤ q * ‖v‖ := by
  have hA := diag_ne_zero_of_sum_row_lt_diag h
  -- `a i` and `b i` are the row sums of norms of the strictly lower and upper parts.
  set a : ι → ℝ := fun i ↦ ∑ j, ‖strictLowerPart A i j‖
  set b : ι → ℝ := fun i ↦ ∑ j, ‖strictUpperPart A i j‖
  have hab (i : ι) : a i + b i < ‖A i i‖ :=
    (sum_norm_strictLowerPart_add_sum_norm_strictUpperPart A i).trans_lt (h i)
  have hb (i : ι) : 0 ≤ b i := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hpos (i : ι) : 0 < ‖A i i‖ - a i := by linarith [hab i, hb i]
  obtain ⟨q, -, hq, hfq⟩ := exists_nonneg_lt_one_forall_le fun i ↦
    (div_lt_one (hpos i)).mpr (by linarith [hab i] : b i < ‖A i i‖ - a i)
  refine ⟨q, hq, fun v ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim v 0]
  -- Row `i` at an index where `‖w i‖ = ‖w‖`.
  obtain ⟨i, hi⟩ := (IsGreatest.pi_norm (sorMatrix A 1 *ᵥ v)).1
  replace hi : ‖(sorMatrix A 1 *ᵥ v) i‖ = ‖sorMatrix A 1 *ᵥ v‖ := hi
  have hrow := norm_mul_norm_sorMatrix_one_mulVec_apply_le hA v i
  rw [hi] at hrow
  have hle : ‖sorMatrix A 1 *ᵥ v‖ ≤ b i / (‖A i i‖ - a i) * ‖v‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (hpos i)]
    linarith
  exact hle.trans (mul_le_mul_of_nonneg_right (hfq i) (norm_nonneg v))

/-- The Gauss–Seidel matrix `sorMatrix A 1` of a matrix that is strictly diagonally dominant by
rows is topologically nilpotent: its powers tend to `0`. -/
theorem isTopologicallyNilpotent_sorMatrix_one_of_sum_row_lt_diag
    (h : ∀ i, ∑ j ∈ univ.erase i, ‖A i j‖ < ‖A i i‖) :
    IsTopologicallyNilpotent (sorMatrix A 1) :=
  let ⟨_, hq, hv⟩ := exists_norm_sorMatrix_one_mulVec_le_of_sum_row_lt_diag h
  isTopologicallyNilpotent_of_norm_mulVec_le hq hv

/-- If `A` is strictly diagonally dominant by rows, the Gauss–Seidel iterates (the SOR iterates
with `ω = 1`) for `A *ᵥ x = b` converge to the solution `A⁻¹ *ᵥ b` from every starting vector
`x₀` (Saad, Theorem 4.9). -/
theorem tendsto_sorIterate_one_of_sum_row_lt_diag
    (h : ∀ i, ∑ j ∈ univ.erase i, ‖A i j‖ < ‖A i i‖) (b x₀ : ι → 𝕜) :
    Tendsto (sorIterate A 1 b x₀) atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  have hdet : IsUnit A.det := (det_ne_zero_of_sum_row_lt_diag h).isUnit
  rw [sorIterate_def]
  refine tendsto_stationaryIterate_of_isFixedPt _ _ _
    (isTopologicallyNilpotent_sorMatrix_one_of_sum_row_lt_diag h) ?_
  rw [isFixedPt_sorMatrix_iff (fun i ↦ (diag_ne_zero_of_sum_row_lt_diag h i).isUnit)
    (one_mem _), mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

end GaussSeidel

/-! ### The spectral radius under irreducible or column diagonal dominance -/

section SpectralRadius

/-- A square matrix over a normed field has spectral radius less than one when `μ - M` is
invertible for every `μ` with `1 ≤ ‖μ‖`: its spectrum is finite. -/
private theorem spectralRadius_lt_one_of_isUnit [DecidableEq ι] {M : Matrix ι ι 𝕜}
    (h : ∀ μ : 𝕜, 1 ≤ ‖μ‖ → IsUnit (algebraMap 𝕜 (Matrix ι ι 𝕜) μ - M)) :
    spectralRadius 𝕜 M < 1 := by
  rw [TauCeti.spectralRadius_lt_iff_of_isCompact one_pos (finite_spectrum M).isCompact]
  intro μ hμ
  by_contra! hle
  rw [← ofReal_norm, ENNReal.one_le_ofReal] at hle
  exact spectrum.mem_iff.mp hμ (h μ hle)

variable [DecidableEq ι]

/-- `A` is nonsingular under scaling: every matrix `B` whose diagonal entries are at least `r`
times those of `A` in norm, and whose off-diagonal entries are at most `r` times those of `A` in
norm and vanish only where those of `A` do, for some `r > 0`, has nonzero determinant. The
matrices `μ D + L + U` and `μ (D + L) + U` with `1 ≤ ‖μ‖` are of this form, with `r = ‖μ‖`. -/
private def ScaledNonsingular (A : Matrix ι ι 𝕜) : Prop :=
  ∀ (B : Matrix ι ι 𝕜) (r : ℝ), 0 < r → (∀ i, r * ‖A i i‖ ≤ ‖B i i‖) →
    (∀ i j, i ≠ j → ‖B i j‖ ≤ r * ‖A i j‖) → (∀ i j, i ≠ j → A i j ≠ 0 → B i j ≠ 0) →
      B.det ≠ 0

private theorem IsIrreduciblyDiagDominant.scaledNonsingular
    (hA : A.IsIrreduciblyDiagDominant) : ScaledNonsingular A :=
  fun _ _ hr hdiag hoff hne ↦
    det_ne_zero_of_isIrreduciblyDiagDominant (hA.of_norm_le hr hdiag hoff hne)

private theorem scaledNonsingular_of_isIrreduciblyDiagDominant_transpose
    (hA : Aᵀ.IsIrreduciblyDiagDominant) : ScaledNonsingular A := by
  intro B r hr hdiag hoff hne
  rw [← det_transpose]
  refine det_ne_zero_of_isIrreduciblyDiagDominant (hA.of_norm_le (B := Bᵀ) hr ?_ ?_ ?_)
  · simpa only [transpose_apply] using hdiag
  · simpa only [transpose_apply] using fun i j hij ↦ hoff j i (Ne.symm hij)
  · simpa only [transpose_apply] using fun i j hij ↦ hne j i (Ne.symm hij)

private theorem scaledNonsingular_of_sum_col_lt_diag
    (h : ∀ i, ∑ j ∈ univ.erase i, ‖A j i‖ < ‖A i i‖) : ScaledNonsingular A := by
  intro B r hr hdiag hoff _
  refine det_ne_zero_of_sum_col_lt_diag fun i ↦ ?_
  calc ∑ j ∈ univ.erase i, ‖B j i‖ ≤ ∑ j ∈ univ.erase i, r * ‖A j i‖ :=
        sum_le_sum fun j hj ↦ hoff j i (ne_of_mem_erase hj)
    _ = r * ∑ j ∈ univ.erase i, ‖A j i‖ := (mul_sum ..).symm
    _ < r * ‖A i i‖ := mul_lt_mul_of_pos_left (h i) hr
    _ ≤ ‖B i i‖ := hdiag i

/-- The Jacobi matrix of `A` has spectral radius less than one when the diagonal entries of `A`
are nonzero and `A` is nonsingular under scaling: for `1 ≤ ‖μ‖`, the matrix
`D * (μ - jacobiMatrix A) = A + (μ - 1) • D` is nonsingular, hence so is `μ - jacobiMatrix A`. -/
private theorem spectralRadius_jacobiMatrix_lt_one_of_scaledNonsingular (hA : ∀ i, A i i ≠ 0)
    (hdet : ScaledNonsingular A) : spectralRadius 𝕜 (jacobiMatrix A) < 1 := by
  have hu (i : ι) : IsUnit (A i i) := (hA i).isUnit
  refine spectralRadius_lt_one_of_isUnit fun μ hμ ↦ ?_
  set B := A + (μ - 1) • diagonal A.diag with hBdef
  have hB : diagonal A.diag * (algebraMap 𝕜 (Matrix ι ι 𝕜) μ - jacobiMatrix A) = B := by
    rw [hBdef, Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, diagonal_diag_mul_jacobiMatrix hu,
      Matrix.mul_smul, Matrix.mul_one, sub_smul, one_smul]
    abel
  have hBdet : B.det ≠ 0 := by
    refine hdet B ‖μ‖ (one_pos.trans_le hμ) (fun i ↦ ?_) (fun i j hij ↦ ?_) fun i j hij ↦ ?_
    · have : B i i = μ * A i i := by simp [B]; ring
      rw [this, norm_mul]
    · simpa [B, hij] using le_mul_of_one_le_left (norm_nonneg (A i j)) hμ
    · simp [B, hij]
  rw [isUnit_iff_isUnit_det]
  refine isUnit_of_mul_isUnit_right (x := (diagonal A.diag).det) ?_
  rw [← det_mul, hB]
  exact hBdet.isUnit

/-- The Jacobi matrix of an irreducibly diagonally dominant matrix has spectral radius less than
one (Auzinger and Melenk, Theorem 5.5). -/
theorem IsIrreduciblyDiagDominant.spectralRadius_jacobiMatrix_lt_one
    (hA : A.IsIrreduciblyDiagDominant) : spectralRadius 𝕜 (jacobiMatrix A) < 1 :=
  spectralRadius_jacobiMatrix_lt_one_of_scaledNonsingular hA.diag_ne_zero hA.scaledNonsingular

/-- The Jacobi matrix of a matrix whose transpose is irreducibly diagonally dominant (that is,
irreducibly diagonally dominant by columns) has spectral radius less than one (Saad,
Theorem 4.9). -/
theorem spectralRadius_jacobiMatrix_lt_one_of_isIrreduciblyDiagDominant_transpose
    (hA : Aᵀ.IsIrreduciblyDiagDominant) : spectralRadius 𝕜 (jacobiMatrix A) < 1 :=
  spectralRadius_jacobiMatrix_lt_one_of_scaledNonsingular
    (fun i ↦ by simpa only [transpose_apply] using hA.diag_ne_zero i)
    (scaledNonsingular_of_isIrreduciblyDiagDominant_transpose hA)

/-- The Jacobi matrix of a matrix that is strictly diagonally dominant by columns has spectral
radius less than one (Saad, Theorem 4.9). -/
theorem spectralRadius_jacobiMatrix_lt_one_of_sum_col_lt_diag
    (h : ∀ i, ∑ j ∈ univ.erase i, ‖A j i‖ < ‖A i i‖) : spectralRadius 𝕜 (jacobiMatrix A) < 1 :=
  spectralRadius_jacobiMatrix_lt_one_of_scaledNonsingular (diag_ne_zero_of_sum_col_lt_diag h)
    (scaledNonsingular_of_sum_col_lt_diag h)

end SpectralRadius

section SpectralRadiusGaussSeidel

variable [LinearOrder ι]

/-- The Gauss–Seidel matrix of `A` has spectral radius less than one when the diagonal entries
of `A` are nonzero and `A` is nonsingular under scaling: for `1 ≤ ‖μ‖`, the matrix
`(D + L) * (μ - sorMatrix A 1) = μ • (D + L) + U` is nonsingular, hence so is
`μ - sorMatrix A 1`. -/
private theorem spectralRadius_sorMatrix_one_lt_one_of_scaledNonsingular (hA : ∀ i, A i i ≠ 0)
    (hdet : ScaledNonsingular A) : spectralRadius 𝕜 (sorMatrix A 1) < 1 := by
  have hu (i : ι) : IsUnit (A i i) := (hA i).isUnit
  refine spectralRadius_lt_one_of_isUnit fun μ hμ ↦ ?_
  have hμ0 : μ ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hμ)
  set B := μ • (diagonal A.diag + strictLowerPart A) + strictUpperPart A with hBdef
  have hsplit := diagonal_add_smul_strictLowerPart_mul_sorMatrix hu 1
  rw [one_smul, sub_self, zero_smul, zero_sub, one_smul] at hsplit
  have hB : (diagonal A.diag + strictLowerPart A) *
      (algebraMap 𝕜 (Matrix ι ι 𝕜) μ - sorMatrix A 1) = B := by
    rw [hBdef, Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, hsplit, Matrix.mul_smul,
      Matrix.mul_one, sub_neg_eq_add]
  -- Off the diagonal, `B` is `μ • A` below the diagonal and `A` above it.
  have hoff (i j : ι) (hij : i ≠ j) : B i j = (if j < i then μ else 1) * A i j := by
    rcases hij.lt_or_gt with h | h
    · simp [B, hij, h, h.not_gt]
    · simp [B, hij, h, h.not_gt]
  have hBdet : B.det ≠ 0 := by
    refine hdet B ‖μ‖ (one_pos.trans_le hμ) (fun i ↦ ?_) (fun i j hij ↦ ?_) fun i j hij hA ↦ ?_
    · simp [B, norm_mul]
    · rw [hoff i j hij, norm_mul]
      split_ifs
      · exact le_rfl
      · simpa using le_mul_of_one_le_left (norm_nonneg (A i j)) hμ
    · rw [hoff i j hij]
      split_ifs <;> simp [hμ0, hA]
  rw [isUnit_iff_isUnit_det]
  refine isUnit_of_mul_isUnit_right (x := (diagonal A.diag + strictLowerPart A).det) ?_
  rw [← det_mul, hB]
  exact hBdet.isUnit

/-- The Gauss–Seidel matrix `sorMatrix A 1` of an irreducibly diagonally dominant matrix has
spectral radius less than one (Auzinger and Melenk, Theorem 5.5). -/
theorem IsIrreduciblyDiagDominant.spectralRadius_sorMatrix_one_lt_one
    (hA : A.IsIrreduciblyDiagDominant) : spectralRadius 𝕜 (sorMatrix A 1) < 1 :=
  spectralRadius_sorMatrix_one_lt_one_of_scaledNonsingular hA.diag_ne_zero hA.scaledNonsingular

/-- The Gauss–Seidel matrix `sorMatrix A 1` of a matrix whose transpose is irreducibly diagonally
dominant (that is, irreducibly diagonally dominant by columns) has spectral radius less than one
(Saad, Theorem 4.9). -/
theorem spectralRadius_sorMatrix_one_lt_one_of_isIrreduciblyDiagDominant_transpose
    (hA : Aᵀ.IsIrreduciblyDiagDominant) : spectralRadius 𝕜 (sorMatrix A 1) < 1 :=
  spectralRadius_sorMatrix_one_lt_one_of_scaledNonsingular
    (fun i ↦ by simpa only [transpose_apply] using hA.diag_ne_zero i)
    (scaledNonsingular_of_isIrreduciblyDiagDominant_transpose hA)

/-- The Gauss–Seidel matrix `sorMatrix A 1` of a matrix that is strictly diagonally dominant by
columns has spectral radius less than one (Saad, Theorem 4.9). -/
theorem spectralRadius_sorMatrix_one_lt_one_of_sum_col_lt_diag
    (h : ∀ i, ∑ j ∈ univ.erase i, ‖A j i‖ < ‖A i i‖) : spectralRadius 𝕜 (sorMatrix A 1) < 1 :=
  spectralRadius_sorMatrix_one_lt_one_of_scaledNonsingular (diag_ne_zero_of_sum_col_lt_diag h)
    (scaledNonsingular_of_sum_col_lt_diag h)

end SpectralRadiusGaussSeidel

end Matrix
