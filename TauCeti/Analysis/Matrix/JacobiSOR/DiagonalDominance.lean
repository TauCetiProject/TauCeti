/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.Analysis.Matrix.JacobiSOR
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Analysis.Matrix.Normed

/-!
# Convergence of the Jacobi and Gauss–Seidel iterations under strict diagonal dominance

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

## Main declarations

* `Matrix.diag_ne_zero_of_sum_row_lt_diag`: the diagonal entries of a strictly diagonally
  dominant matrix are nonzero.
* `Matrix.exists_norm_jacobiMatrix_mulVec_le_of_sum_row_lt_diag`,
  `Matrix.exists_norm_sorMatrix_one_mulVec_le_of_sum_row_lt_diag`: the Jacobi and the
  Gauss–Seidel matrices contract the maximum norm by a factor `q < 1`.
* `Matrix.isTopologicallyNilpotent_jacobiMatrix_of_sum_row_lt_diag`,
  `Matrix.isTopologicallyNilpotent_sorMatrix_one_of_sum_row_lt_diag`: their powers tend to `0`.
* `Matrix.tendsto_jacobiIterate_of_sum_row_lt_diag`,
  `Matrix.tendsto_sorIterate_one_of_sum_row_lt_diag`: the Jacobi and the Gauss–Seidel iterates
  tend to `A⁻¹ *ᵥ b`.

## References

* Yousef Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003:
  Theorem 4.9, p. 121. Saad's Definition 4.5 states dominance with sums over a column, while the
  proof of Theorem 4.9 uses sums over a row; the statements here are in the row form.
-/

public section

open Filter Finset Topology

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [NormedField 𝕜] {A : Matrix ι ι 𝕜}

/-- The diagonal entries of a matrix that is strictly diagonally dominant by rows are nonzero. -/
theorem diag_ne_zero_of_sum_row_lt_diag {α : Type*} [NormedAddCommGroup α] [DecidableEq ι]
    {M : Matrix ι ι α} (h : ∀ i, ∑ j ∈ univ.erase i, ‖M i j‖ < ‖M i i‖) (i : ι) : M i i ≠ 0 :=
  norm_pos_iff.mp ((sum_nonneg fun _ _ ↦ norm_nonneg _).trans_lt (h i))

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
  rw [hJ, one_apply_ne (ne_of_mem_erase hj).symm, zero_sub, neg_mul, norm_neg, norm_mul,
    norm_mul, norm_inv, inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (by positivity)

/-- The Jacobi matrix of a matrix that is strictly diagonally dominant by rows contracts the
maximum norm on vectors: `‖jacobiMatrix A *ᵥ v‖ ≤ q * ‖v‖` for some `q < 1` and every `v`. One
can take `q` to be the largest of the ratios `(∑ j ∈ univ.erase i, ‖A i j‖) / ‖A i i‖`. -/
theorem exists_norm_jacobiMatrix_mulVec_le_of_sum_row_lt_diag
    (h : ∀ i, ∑ j ∈ univ.erase i, ‖A i j‖ < ‖A i i‖) :
    ∃ q < 1, ∀ v, ‖jacobiMatrix A *ᵥ v‖ ≤ q * ‖v‖ := by
  have hA := diag_ne_zero_of_sum_row_lt_diag h
  -- A common bound `q < 1` for the finitely many row ratios.
  obtain ⟨⟨q, hq⟩, hfq⟩ := Finite.exists_le fun i ↦ (⟨_, (div_lt_one (norm_pos_iff.mpr (hA i))).mpr
    (h i)⟩ : Set.Iio (1 : ℝ))
  simp only [Subtype.mk_le_mk] at hfq
  refine ⟨q, hq, fun v ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp [Subsingleton.elim v 0]
  -- `q` bounds a nonnegative ratio, so it is nonnegative.
  have hq0 : 0 ≤ q := (div_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)).trans
    (hfq i₀)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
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
  rw [one_smul, sub_self, zero_smul, zero_sub, one_smul] at hsplit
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
  -- A common bound `q < 1` for the finitely many row ratios.
  obtain ⟨⟨q, hq⟩, hfq⟩ := Finite.exists_le fun i ↦
    (⟨b i / (‖A i i‖ - a i), (div_lt_one (hpos i)).mpr (by linarith [hab i])⟩ : Set.Iio (1 : ℝ))
  simp only [Subtype.mk_le_mk] at hfq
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

end Matrix
