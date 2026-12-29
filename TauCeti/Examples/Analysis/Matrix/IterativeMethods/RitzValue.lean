/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.RitzValue
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.SpectralMeasure.Support
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Checks for the largest Ritz value

For `A = diag(1, 2, 3, 6)` and `b = (1, 1, 1, 1)` the scalar spectral measure of `A` at `b` is
`δ₁ + δ₂ + δ₃ + δ₆`, and the grade of `b` is `4`. The Kaniel–Paige–Saad bound for the eigenvalue
`lam = 6` and the interval `[1, 3]`, where `tan² φ = 3`, is compared with the largest Ritz value
`θ_n`, the largest eigenvalue of the Lanczos matrix of size `n`:

* for `n = 2` the bound is `6 - 15 / T₁(4)² = 81/16 = 5.0625`, and `θ₂ = (51 + √767)/14 ≈ 5.6211`;
* for `n = 3` the bound is `6 - 15 / T₂(4)² = 5751/961 ≈ 5.9844`.
-/

public section

open Matrix MeasureTheory Polynomial TauCeti.OrthogonalPolynomials

namespace TauCeti.Examples.LargestRitzValue

/-- The scalar spectral measure of `diag(1, 2, 3, 6)` at `(1, 1, 1, 1)`. -/
noncomputable def specMeasure : Measure ℝ :=
  (isHermitian_diagonal ![(1 : ℝ), 2, 3, 6]).vectorSpectralMeasure ![1, 1, 1, 1]

/-- The defining equation of `specMeasure`. -/
theorem specMeasure_def :
    specMeasure =
      (isHermitian_diagonal ![(1 : ℝ), 2, 3, 6]).vectorSpectralMeasure ![1, 1, 1, 1] :=
  (rfl)

/-- The eigenvalues of `diag(1, 2, 3, 6)` are among `1, 2, 3, 6`. -/
private theorem eigenvalues_mem (i : Fin 4) :
    (isHermitian_diagonal ![(1 : ℝ), 2, 3, 6]).eigenvalues i ∈ ({1, 2, 3, 6} : Set ℝ) := by
  have h := (isHermitian_diagonal ![(1 : ℝ), 2, 3, 6]).eigenvalues_mem_spectrum_real i
  rw [spectrum_diagonal] at h
  obtain ⟨j, hj⟩ := h
  rw [← hj]
  fin_cases j <;> simp

/-- The `j`-th moment of the spectral measure is `1 + 2ʲ + 3ʲ + 6ʲ`. -/
theorem integral_pow (j : ℕ) : ∫ x, x ^ j ∂specMeasure = 1 + 2 ^ j + 3 ^ j + 6 ^ j := by
  have h := (isHermitian_diagonal ![(1 : ℝ), 2, 3, 6]).integral_pow_vectorSpectralMeasure
    ![1, 1, 1, 1] j
  simpa [specMeasure, diagonal_pow, mulVec_diagonal, dotProduct, Fin.sum_univ_four] using h

private instance : IsFiniteMeasure specMeasure := by
  rw [specMeasure_def]
  infer_instance

private theorem integrable_pow (j : ℕ) : Integrable (fun x : ℝ ↦ x ^ j) specMeasure := by
  rw [specMeasure_def]
  exact IsHermitian.integrable_vectorSpectralMeasure _ _ _

/-- The spectral measure is `δ₁ + δ₂ + δ₃ + δ₆`. -/
theorem specMeasure_eq_sum_dirac :
    specMeasure = Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3 + Measure.dirac 6 := by
  refine Measure.ext_of_forall_lt_card_integral_pow_eq_of_support {1, 2, 3, 6} ?_ ?_ fun j _ ↦ ?_
  · have hs : ({1, 2, 3, 6} : Set ℝ) ∈ ae specMeasure := by
      rw [specMeasure_def]
      exact Filter.mem_of_superset Measure.support_mem_ae
        (IsHermitian.support_vectorSpectralMeasure_subset _ eigenvalues_mem _)
    simpa using mem_ae_iff.1 hs
  · simp
  · have hI (a : ℝ) : Integrable (fun x : ℝ ↦ x ^ j) (Measure.dirac a) :=
      integrable_dirac eNorm_lt_top
    rw [integral_pow, integral_add_measure (((hI 1).add_measure (hI 2)).add_measure (hI 3)) (hI 6),
      integral_add_measure ((hI 1).add_measure (hI 2)) (hI 3), integral_add_measure (hI 1) (hI 2)]
    simp

/-- The support of the spectral measure is `{1, 2, 3, 6}`. -/
theorem support_specMeasure : specMeasure.support = {1, 2, 3, 6} := by
  rw [specMeasure_def]
  refine (IsHermitian.support_vectorSpectralMeasure_subset _ eigenvalues_mem _).antisymm ?_
  have h (i : Fin 4) : ![(1 : ℝ), 2, 3, 6] i ∈ ((isHermitian_diagonal
      ![(1 : ℝ), 2, 3, 6]).vectorSpectralMeasure ![1, 1, 1, 1]).support := by
    rw [IsHermitian.mem_support_vectorSpectralMeasure_iff]
    exact ⟨Pi.single i 1, (hasEigenvector_mulVecLin_diagonal _ i).apply_eq_smul,
      by fin_cases i <;> simp⟩
  rintro _ (rfl | rfl | rfl | rfl)
  exacts [h 0, h 1, h 2, h 3]

/-- The grade of `(1, 1, 1, 1)` is `4`. -/
theorem ncard_support_specMeasure : specMeasure.support.ncard = 4 := by
  have h : specMeasure.support = (({1, 2, 3, 6} : Finset ℝ) : Set ℝ) := by
    simp [support_specMeasure]
  rw [h, Set.ncard_coe_finset]
  norm_num

private theorem le_encard {n : ℕ} (hn : n ≤ 4) : (n : ℕ∞) ≤ specMeasure.support.encard :=
  (Nat.cast_le.2 (hn.trans_eq ncard_support_specMeasure.symm)).trans (Set.ncard_le_encard _)

/-- The mass of the eigenvalue `6` is `1`. -/
theorem measureReal_six : specMeasure.real {6} = 1 := by
  rw [specMeasure_eq_sum_dirac]
  norm_num [measureReal_def]

/-- The mass off the eigenvalue `6` is `3`. -/
theorem measureReal_compl_six : specMeasure.real {6}ᶜ = 3 := by
  have h := integral_pow 0
  rw [measureReal_compl (measurableSet_singleton 6), measureReal_six]
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one] at h
  rw [h]
  norm_num

/-- The Kaniel–Paige–Saad bound for `lam = 6` and `[a, c] = [1, 3]`. -/
private theorem zeros_last_mem_Icc {k : ℕ} (hk : k + 1 ≤ 4) :
    zeros specMeasure (k + 1) (Fin.last k) ∈
      Set.Icc (6 - 15 / (Chebyshev.T ℝ k).eval 4 ^ 2) 6 := by
  have h := IsHermitian.zeros_last_vectorSpectralMeasure_mem_Icc
    (isHermitian_diagonal ![(1 : ℝ), 2, 3, 6]) ![1, 1, 1, 1] (lam := 6) (a := 1) (c := 3) (k := k)
    (fun i ↦ by rcases eigenvalues_mem i with h | h | h | h <;> rw [h] <;> norm_num) (by norm_num)
    (by rw [← specMeasure_def, measureReal_six]; norm_num)
    (by rwa [← specMeasure_def, ncard_support_specMeasure])
  rw [← specMeasure_def, measureReal_six, measureReal_compl_six] at h
  norm_num at h ⊢
  exact h

/-- For the Lanczos matrix of size `2` the bound is `81/16`. -/
theorem le_zeros_two : 81 / 16 ≤ zeros specMeasure 2 1 := by
  have h := (zeros_last_mem_Icc (k := 1) (by norm_num)).1
  norm_num at h ⊢
  exact h

/-- For the Lanczos matrix of size `3` the bound is `5751/961`. -/
theorem le_zeros_three : 5751 / 961 ≤ zeros specMeasure 3 2 := by
  have h := (zeros_last_mem_Icc (k := 2) (by norm_num)).1
  norm_num [Chebyshev.T_two] at h ⊢
  exact h

/-- The monic orthogonal polynomial of degree `2` is `X² - (51/7) X + 131/14`. -/
theorem monic_two : monic specMeasure 2 = X ^ 2 - C (51 / 7) * X + C (131 / 14) := by
  have hdeg : (X ^ 2 - C (51 / 7) * X + C (131 / 14) : ℝ[X]).natDegree = 2 := by compute_degree!
  refine (eq_monic integrable_pow (le_encard (by norm_num)) (by monicity!) hdeg
    fun q hq ↦ ?_).symm
  obtain ⟨u, v, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.1 hq)
  have hI (a : ℝ) : Integrable (fun x : ℝ ↦ (X ^ 2 - C (51 / 7) * X + C (131 / 14) : ℝ[X]).eval x *
      (C u * X + C v).eval x) (Measure.dirac a) := integrable_dirac eNorm_lt_top
  rw [pairing_def, specMeasure_eq_sum_dirac,
    integral_add_measure (((hI 1).add_measure (hI 2)).add_measure (hI 3)) (hI 6),
    integral_add_measure ((hI 1).add_measure (hI 2)) (hI 3), integral_add_measure (hI 1) (hI 2)]
  simp only [integral_dirac, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
  ring

/-- The largest Ritz value for the Lanczos matrix of size `2` is `(51 + √767)/14`. -/
theorem zeros_two : zeros specMeasure 2 1 = (51 + √767) / 14 := by
  have hroot := eval_monic_zeros_of_le_encard integrable_pow (n := 2) (le_encard (by norm_num)) 1
  rw [monic_two] at hroot
  simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C] at hroot
  have hge := le_zeros_two
  have hs : √767 = 14 * zeros specMeasure 2 1 - 51 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by linarith)]
    linarith
  rw [hs]
  ring

end TauCeti.Examples.LargestRitzValue
