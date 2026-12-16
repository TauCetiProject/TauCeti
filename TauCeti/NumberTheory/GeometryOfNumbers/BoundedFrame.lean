/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet
import TauCeti.NumberTheory.GeometryOfNumbers.LinearForms

/-!
# Independent integer vectors for a system of linear forms

Suppose every nonzero integer vector has image of sup norm greater than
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

/-- A singular real matrix takes arbitrarily small values on nonzero integer
vectors. Approximate a multiple of a kernel vector with one coordinate equal to one. -/
theorem exists_ne_zero_int_norm_mulVec_lt_of_det_eq_zero (A : Matrix ι ι ℝ)
    (hA : A.det = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ ‖A *ᵥ (fun i ↦ (z i : ℝ))‖ < ε := by
  obtain ⟨v, hv, hAv⟩ := A.exists_mulVec_eq_zero_iff.mpr hA
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  let w := (v j)⁻¹ • v
  have hw : w j = 1 := by simp [w, hj]
  have hAw : A *ᵥ w = 0 := by simp [w, mulVec_smul, hAv]
  have hc : Continuous (fun x ↦ A *ᵥ x) := A.mulVecLin.continuous_of_finiteDimensional
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  obtain ⟨Q, hQ, hsmall⟩ := exists_gt (max 1 δ⁻¹) |>.imp fun _ h ↦ max_lt_iff.mp h
  obtain ⟨z, y, hy, _, hz⟩ := TauCeti.simultaneous_dirichlet w hQ
  refine ⟨z, ?_, ?_⟩
  · intro h
    have hl : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
    have hu := hz j
    rw [h, Pi.zero_apply, Int.cast_zero, hw, one_mul, zero_sub, abs_neg,
      abs_of_pos (zero_lt_one.trans_le hl)] at hu
    exact hl.not_gt (hu.trans_lt (inv_lt_one_of_one_lt₀ hQ))
  · have hdist : dist ((fun i ↦ (z i : ℝ)) - (y : ℝ) • w) 0 < δ := by
      rw [dist_zero_right]
      refine (pi_norm_lt_iff hδ).mpr fun i ↦ ?_
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm (y : ℝ), Real.norm_eq_abs]
      exact (hz i).trans_lt ((inv_lt_comm₀ (zero_lt_one.trans hQ) hδ).mpr hsmall)
    have hlt := hd hdist
    simpa only [mulVec_sub, mulVec_smul, hAw, smul_zero, sub_zero, mulVec_zero,
      dist_zero_right] using hlt

private theorem exists_int_near_axis (A : Matrix ι ι ℝ) (hA : A.det ≠ 0)
    {r : ℝ} (hr : 0 < r) (j : ι) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ ∀ i, |∑ k, A i k * z k| ≤
      if i = j then |A.det| / r ^ (Fintype.card ι - 1) else r := by
  have : Nonempty ι := ⟨j⟩
  apply A.exists_ne_zero_int_abs_sum_mul_le hA
  · intro i
    simp only [Pi.zero_apply]
    split <;> positivity
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl,
      Finset.prod_congr (s₂ := Finset.univ.erase j) rfl
        (g := fun _ ↦ r) (fun i hi ↦ ite_eq_right (Finset.mem_erase.mp hi).1)]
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
    obtain ⟨z, hz, hlt⟩ := A.exists_ne_zero_int_norm_mulVec_lt_of_det_eq_zero he hr
    exact (h z hz).not_ge (hlt.le.trans hrd)
  choose z hz hbox using A.exists_int_near_axis hA hr
  let B := Matrix.of fun i j ↦ z j i
  let C := A * B.map (Int.cast : ℤ → ℝ)
  have hoff (i j : ι) (hij : i ≠ j) : ‖C i j‖ ≤ r := by
    rw [Real.norm_eq_abs]
    exact (hbox j i).trans (ite_eq_right hij).le
  refine ⟨B, ?_, fun i j ↦ hbox j i⟩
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
        apply (h _ (hz j)).not_ge
        refine (pi_norm_le_iff_of_nonneg (hr.le.trans hrd)).mpr fun i ↦ ?_
        exact if hij : i = j then hij.symm ▸ hj else (hoff i j hij).trans hrd
  intro he
  apply hC
  change (A * (Int.castRingHom ℝ).mapMatrix B).det = 0
  rw [det_mul, ← RingHom.map_det, he, map_zero, mul_zero]

end Matrix
