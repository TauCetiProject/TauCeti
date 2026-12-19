/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Realify
public import Mathlib.Analysis.Matrix.Normed

/-!
# Row-sum norm bounds for matrix realification

`Matrix.linfty_opNorm_le_linfty_opNorm_realify` and
`Matrix.linfty_opNorm_realify_le_sqrt_two_mul` compare the induced row-sum infinity norms of a
complex matrix and its real block representation, with at most a factor of `Real.sqrt 2` loss.
-/

public section

namespace Matrix

open scoped Matrix Matrix.Norms.Operator

noncomputable section

private lemma abs_re_add_abs_im_le_sqrt_two_mul_norm (z : ℂ) :
    |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := by
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.sq_norm,
    Complex.normSq_apply]
  nlinarith [sq_nonneg (|z.re| - |z.im|), sq_abs z.re, sq_abs z.im]

private lemma linfty_opNNNorm_le_realify {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) : ‖A‖₊ ≤ ‖A.realify‖₊ := by
  classical
  rw [Matrix.linfty_opNNNorm_def, Matrix.linfty_opNNNorm_def]
  refine Finset.sup_le fun i _hi => ?_
  calc
    (∑ j : n, ‖A i j‖₊) ≤
        ∑ j : n, (‖A.realify (Sum.inl i) (Sum.inl j)‖₊ +
          ‖A.realify (Sum.inl i) (Sum.inr j)‖₊) := by
      refine Finset.sum_le_sum fun j _hj => ?_
      apply NNReal.coe_le_coe.mp
      simp only [Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
        NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs, norm_neg]
      exact Complex.norm_le_abs_re_add_abs_im (A i j)
    _ = ∑ q : n ⊕ n, ‖A.realify (Sum.inl i) q‖₊ := by
      rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    _ ≤ (Finset.univ : Finset (n ⊕ n)).sup
        (fun p => ∑ q : n ⊕ n, ‖A.realify p q‖₊) :=
      Finset.le_sup (s := (Finset.univ : Finset (n ⊕ n)))
        (f := fun p => ∑ q : n ⊕ n, ‖A.realify p q‖₊)
        (Finset.mem_univ (Sum.inl i))

private theorem norm_comparison_realify
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ‖A‖ ≤ ‖A.realify‖ ∧ ‖A.realify‖ ≤ Real.sqrt 2 * ‖A‖ := by
  have lowerNN := linfty_opNNNorm_le_realify A
  let C : NNReal := ⟨Real.sqrt 2 * ‖A‖, mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)⟩
  have upperNN : ‖A.realify‖₊ ≤ C := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun p _hp => ?_
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_sum, coe_nnNorm, C]
    rcases p with i | i
    · simp only [Fintype.sum_sum_type, Matrix.realify_apply_inl_inl,
        Matrix.realify_apply_inl_inr, Real.norm_eq_abs, abs_neg]
      rw [← Finset.sum_add_distrib]
      calc
        (∑ j : n, (|Complex.re (A i j)| + |Complex.im (A i j)|)) ≤
            ∑ j : n, Real.sqrt 2 * ‖A i j‖ := by
          exact Finset.sum_le_sum fun j _hj => abs_re_add_abs_im_le_sqrt_two_mul_norm (A i j)
        _ = Real.sqrt 2 * ∑ j : n, ‖A i j‖ := by rw [Finset.mul_sum]
        _ ≤ Real.sqrt 2 * ‖A‖ := by
          gcongr
          simpa only [NNReal.coe_sum, coe_nnNorm] using
            NNReal.coe_le_coe.mpr
              ((Finset.le_sup (s := (Finset.univ : Finset n))
                (f := fun r => ∑ j : n, ‖A r j‖₊) (Finset.mem_univ i)).trans_eq
                  (Matrix.linfty_opNNNorm_def A).symm)
    · simp only [Fintype.sum_sum_type, Matrix.realify_apply_inr_inl,
        Matrix.realify_apply_inr_inr, Real.norm_eq_abs]
      rw [← Finset.sum_add_distrib]
      calc
        (∑ j : n, (|Complex.im (A i j)| + |Complex.re (A i j)|)) =
            ∑ j : n, (|Complex.re (A i j)| + |Complex.im (A i j)|) := by
          apply Finset.sum_congr rfl
          intro j _hj
          ac_rfl
        _ ≤ ∑ j : n, Real.sqrt 2 * ‖A i j‖ := by
          exact Finset.sum_le_sum fun j _hj => abs_re_add_abs_im_le_sqrt_two_mul_norm (A i j)
        _ = Real.sqrt 2 * ∑ j : n, ‖A i j‖ := by rw [Finset.mul_sum]
        _ ≤ Real.sqrt 2 * ‖A‖ := by
          gcongr
          simpa only [NNReal.coe_sum, coe_nnNorm] using
            NNReal.coe_le_coe.mpr
              ((Finset.le_sup (s := (Finset.univ : Finset n))
                (f := fun r => ∑ j : n, ‖A r j‖₊) (Finset.mem_univ i)).trans_eq
                  (Matrix.linfty_opNNNorm_def A).symm)
  constructor
  · exact_mod_cast lowerNN
  · change (‖A.realify‖₊ : ℝ) ≤ Real.sqrt 2 * ‖A‖
    exact_mod_cast upperNN

/-- The induced row-sum infinity norm does not decrease under block realification. -/
theorem linfty_opNorm_le_linfty_opNorm_realify
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ‖A‖ ≤ ‖A.realify‖ :=
  (norm_comparison_realify A).1

/-- Block realification increases the induced row-sum infinity norm by at most `Real.sqrt 2`. -/
theorem linfty_opNorm_realify_le_sqrt_two_mul
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ‖A.realify‖ ≤ Real.sqrt 2 * ‖A‖ :=
  (norm_comparison_realify A).2

end

end Matrix
