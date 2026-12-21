/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Algebra.BigOperators.Finset.Erase
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet
import TauCeti.NumberTheory.GeometryOfNumbers.LinearForms

/-!
# Independent integer vectors for a system of linear forms

Let `r > 0`. Suppose every nonzero integer vector has image of sup norm greater than
`max 1 (n - 1) * r` under a real square matrix `A` of size `n`.
For each coordinate axis, Minkowski's linear forms theorem gives a nonzero
integer vector whose image has all other coordinates bounded by `r`.
The remaining coordinate is bounded by `|det A| / r ^ (n - 1)`.

The images form a strictly diagonally dominant matrix. Thus the integer
vectors are independent. This gives short spanning sets for the height
estimates in the proof of nondivergence of unipotent flows.
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exists_int_near_axis (A : Matrix ι ι ℝ) (hA : A.det ≠ 0)
    {r : ℝ} (hr : 0 < r) (j : ι) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ ∀ i, |∑ k, A i k * z k| ≤
      if i = j then |A.det| / r ^ (Fintype.card ι - 1) else r := by
  have : Nonempty ι := ⟨j⟩
  apply A.exists_ne_zero_int_abs_sum_mul_le hA
  · intro i
    simp only [Pi.zero_apply]
    split <;> positivity
  · rw [Finset.prod_ite_eq_mul_prod_erase (Finset.mem_univ j)]
    simp [hr.ne']

/-- An integer matrix of nonzero determinant whose columns have short images under `A`.
Each image has at most one coordinate larger than `r`, at the index of its column. -/
theorem exists_intMatrix_det_ne_zero_of_forall_lt_norm_mulVec (A : Matrix ι ι ℝ)
    {r : ℝ} (hr : 0 < r)
    (h : ∀ z : ι → ℤ, z ≠ 0 →
      (max 1 (Fintype.card ι - 1) : ℕ) * r < ‖A *ᵥ (fun i ↦ (z i : ℝ))‖) :
    ∃ B : Matrix ι ι ℤ, B.det ≠ 0 ∧ ∀ i j, |(A * B.map (Int.cast : ℤ → ℝ)) i j| ≤
      if i = j then |A.det| / r ^ (Fintype.card ι - 1) else r := by
  let d : ℝ := (max 1 (Fintype.card ι - 1) : ℕ) * r
  have hrd : r ≤ d := le_mul_of_one_le_left hr.le (by exact_mod_cast le_max_left 1 _)
  have hA : A.det ≠ 0 := by
    intro he
    obtain ⟨z, hz, hlt⟩ := A.exists_ne_zero_int_norm_mulVec_lt_of_exists_mulVec_eq_zero
      (A.exists_mulVec_eq_zero_iff.mpr he) hr
    exact (h z hz).not_ge (hlt.le.trans hrd)
  choose z hz hbox using A.exists_int_near_axis hA hr
  let B := Matrix.of fun i j ↦ z j i
  let C := A * B.map (Int.cast : ℤ → ℝ)
  have hCbox (i j : ι) : |C i j| ≤
      if i = j then |A.det| / r ^ (Fintype.card ι - 1) else r := by
    simp only [C, B, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
    exact hbox j i
  refine ⟨B, ?_, hCbox⟩
  have hoff (i j : ι) (hij : i ≠ j) : ‖C i j‖ ≤ r := by
    rw [Real.norm_eq_abs]
    simpa only [ite_eq_right hij] using hCbox i j
  have hC : C.det ≠ 0 := by
    apply det_ne_zero_of_sum_col_lt_diag
    intro j
    calc
      _ ≤ ∑ _ ∈ Finset.univ.erase j, r :=
        Finset.sum_le_sum fun i hi ↦ hoff i j (Finset.mem_erase.mp hi).1
      _ ≤ d := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem
          (Finset.mem_univ j), Finset.card_univ]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 1 _) hr.le
      _ < ‖C j j‖ := by
        by_contra! hj
        have hcol : C.col j = A *ᵥ (fun i ↦ (z j i : ℝ)) := by
          simp only [C, Matrix.col_mul_eq_mulVec_col, Matrix.col_map, B, Matrix.col_of,
            Function.swap, Function.comp_def]
        apply (h _ (hz j)).not_ge
        rw [← hcol]
        refine (pi_norm_le_iff_of_nonneg (hr.le.trans hrd)).mpr fun i ↦ ?_
        rw [Matrix.col_apply]
        exact if hij : i = j then hij.symm ▸ hj else (hoff i j hij).trans hrd
  intro he
  apply hC
  simp [C, det_mul, ← Int.cast_det, he]

end Matrix
