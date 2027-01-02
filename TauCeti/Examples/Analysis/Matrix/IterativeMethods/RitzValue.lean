/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.RitzValue
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.SpectralMeasure.Vector.Diagonal
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Checks for the largest Ritz value

For `A = diag(1, 2, 3, 6)` and `b = (1, 1, 1, 1)` the scalar spectral measure of `A` at `b` is
`δ₁ + δ₂ + δ₃ + δ₆`, and the grade of `b` is `4`. The Kaniel–Paige–Saad bound for the eigenvalue
`lam = 6` and the interval `[1, 3]`, where `tan² φ = 3`, is compared with the largest Ritz value
`θ_n`, the largest eigenvalue of the Lanczos matrix of size `n`:

* for `n = 1` the bound is `6 - 15 / T₀(4)² = -9`, and `θ₁ = 3` is the mean of the eigenvalues;
* for `n = 2` the bound is `6 - 15 / T₁(4)² = 81/16 = 5.0625`, and `θ₂ = (51 + √767)/14 ≈ 5.6211`;
* for `n = 3` the bound is `6 - 15 / T₂(4)² = 5751/961 ≈ 5.9844`, and `θ₃` is a root of
  `181 x³ - 1776 x² + 4691 x - 3276` between `5.989` and `5.990`;
* for `n = 4`, the grade, the Ritz values are the eigenvalues `1, 2, 3, 6`, so `θ₄ = 6`.

Two systems of size `2` show that the bound needs its hypotheses on the eigenvalue `lam`, here for
`n = 1`. If `b` is orthogonal to the eigenspace of `lam`, the Lanczos process does not see `lam`:
for `A = diag(2, 1)`, `b = (0, 1)` and `lam = 2` the only Ritz value is `1`. If the interval
`[a, c]` lies to the right of `lam`, the Ritz value can exceed `lam`: for `A = diag(1, 2)`,
`b = (1, 1)` and `lam = 1` it is `3/2`.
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

/-- The spectral measure is finite. -/
instance : IsFiniteMeasure specMeasure := by
  rw [specMeasure_def]
  infer_instance

/-- The spectral measure has finite moments. -/
theorem integrable_pow (j : ℕ) : Integrable (fun x : ℝ ↦ x ^ j) specMeasure := by
  rw [specMeasure_def]
  exact IsHermitian.integrable_vectorSpectralMeasure _ _ _

/-- The spectral measure is `δ₁ + δ₂ + δ₃ + δ₆`, the counting measure of `{1, 2, 3, 6}`. -/
theorem specMeasure_eq_sum_dirac :
    specMeasure = (({1, 2, 3, 6} : Multiset ℝ).map Measure.dirac).sum := by
  refine Measure.ext_of_forall_lt_card_integral_pow_eq_of_support {1, 2, 3, 6} ?_ ?_ fun j _ ↦ ?_
  · have hs : ({1, 2, 3, 6} : Set ℝ) ∈ ae specMeasure := by
      rw [specMeasure_def]
      exact Filter.mem_of_superset Measure.support_mem_ae
        (IsHermitian.support_vectorSpectralMeasure_subset _ eigenvalues_mem _)
    simpa using mem_ae_iff.1 hs
  · simp
  · rw [integral_pow, Multiset.integral_sum_map_dirac]
    simp [add_assoc]

/-- The support of the spectral measure is `{1, 2, 3, 6}`. -/
theorem support_specMeasure : specMeasure.support = {1, 2, 3, 6} := by
  simp [specMeasure_eq_sum_dirac, Measure.support_add, -Set.union_singleton, -Set.union_insert]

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

/-- For the Lanczos matrix of size `1` the bound is `-9`. -/
theorem le_zeros_one : -9 ≤ zeros specMeasure 1 0 := by
  have h := (zeros_last_mem_Icc (k := 0) (by norm_num)).1
  norm_num [-zeros_one] at h ⊢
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

/-- The Ritz value for the Lanczos matrix of size `1` is the mean `3` of the eigenvalues. -/
theorem zeros_one_eq : zeros specMeasure 1 0 = 3 := by
  have h0 := integral_pow 0
  have h1 := integral_pow 1
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one, pow_one] at h0 h1
  rw [zeros_one, h0, h1]
  norm_num

/-- The monic orthogonal polynomial of degree `2` is `X² - (51/7) X + 131/14`. -/
theorem monic_two : monic specMeasure 2 = X ^ 2 - C (51 / 7) * X + C (131 / 14) := by
  have hdeg : (X ^ 2 - C (51 / 7) * X + C (131 / 14) : ℝ[X]).natDegree = 2 := by compute_degree!
  refine (eq_monic integrable_pow (le_encard (by norm_num)) (by monicity!) hdeg
    fun q hq ↦ ?_).symm
  obtain ⟨u, v, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.1 hq)
  rw [pairing_def, specMeasure_eq_sum_dirac, Multiset.integral_sum_map_dirac]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, eval_add, eval_sub, eval_pow, eval_mul, eval_X,
    eval_C]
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

/-- The monic orthogonal polynomial of degree `3` is
`X³ - (1776/181) X² + (4691/181) X - 3276/181`. -/
theorem monic_three :
    monic specMeasure 3 = X ^ 3 - C (1776 / 181) * X ^ 2 + C (4691 / 181) * X - C (3276 / 181) := by
  have hdeg : (X ^ 3 - C (1776 / 181) * X ^ 2 + C (4691 / 181) * X - C (3276 / 181) :
      ℝ[X]).natDegree = 3 := by compute_degree!
  refine (eq_monic integrable_pow (le_encard (by norm_num)) (by monicity!) hdeg
    fun q hq ↦ ?_).symm
  rw [q.as_sum_range_C_mul_X_pow' hq, pairing_def, specMeasure_eq_sum_dirac,
    Multiset.integral_sum_map_dirac]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, Finset.sum_range_succ, Finset.sum_range_zero,
    eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_zero]
  ring

/-- The largest Ritz value for the Lanczos matrix of size `3` lies between `5.989` and `5.990`. -/
theorem zeros_three_mem_Ioo : zeros specMeasure 3 2 ∈ Set.Ioo 5.989 5.990 := by
  have hroot := eval_monic_zeros_of_le_encard integrable_pow (n := 3) (le_encard (by norm_num)) 2
  rw [monic_three] at hroot
  simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C] at hroot
  -- to the right of the bound `5751/961` the cubic increases, and it changes sign in the interval
  have hge := le_zeros_three
  constructor <;> by_contra! h <;> nlinarith [mul_nonneg (sub_nonneg.2 hge) (sub_nonneg.2 h)]

/-- The Ritz values for the Lanczos matrix of size `4` are the eigenvalues `1, 2, 3, 6`. -/
theorem zeros_four : zeros specMeasure 4 = ![1, 2, 3, 6] := by
  refine zeros_eq_of_support_eq_range integrable_pow ?_ ?_
  · simpa [strictMono_vecCons] using by norm_num
  · simp [support_specMeasure, Set.insert_eq, -Set.singleton_union, -Set.union_singleton]

/-! ### The hypotheses on the eigenvalue -/

/-- **The starting vector must have a component in the eigenspace of `lam`.** For `A = diag(2, 1)`
and `b = (0, 1)` every eigenvalue is `lam = 2` or lies in `[1, 1]`, and the grade of `b` is `1`, but
`μ{2} = 0`. The Ritz value of the Lanczos matrix of size `1` is `1`, below the lower bound, which
is `2` because Lean sets `1 / 0 = 0`. -/
theorem zeros_one_notMem_Icc :
    let hA := isHermitian_diagonal ![(2 : ℝ), 1]
    let μ := hA.vectorSpectralMeasure ![0, 1]
    (∀ i, hA.eigenvalues i = 2 ∨ hA.eigenvalues i ∈ Set.Icc 1 1) ∧ μ.support.ncard = 1 ∧
      μ.real {2} = 0 ∧ zeros μ 1 0 = 1 ∧
      zeros μ 1 0 ∉ Set.Icc (2 - (2 - 1) * (μ.real {2}ᶜ / μ.real {2}) /
        (Chebyshev.T ℝ 0).eval (1 + 2 * (2 - 1) / (1 - 1)) ^ 2) 2 := by
  intro hA μ
  have hμ : μ = Measure.dirac 1 := by
    simp [μ, IsHermitian.vectorSpectralMeasure_diagonal_real]
  have hz : zeros μ 1 0 = 1 := by simp [hμ]
  have h2 : μ.real {2} = 0 := by simp [hμ, measureReal_def]
  refine ⟨fun i ↦ ?_, by simp [hμ], h2, hz, ?_⟩
  · simpa [spectrum_diagonal, eq_comm, or_comm] using hA.eigenvalues_mem_spectrum_real i
  · rw [hz, h2]
    norm_num

/-- **The interval must not lie to the right of `lam`.** For `A = diag(1, 2)` and `b = (1, 1)` every
eigenvalue is `lam = 1` or lies in `[2, 2]`, the grade of `b` is `2`, and `μ{1} = 1`. The Ritz value
of the Lanczos matrix of size `1` is `3/2`, above the upper bound `lam`. -/
theorem zeros_one_notMem_Iic :
    let hA := isHermitian_diagonal ![(1 : ℝ), 2]
    let μ := hA.vectorSpectralMeasure ![1, 1]
    (∀ i, hA.eigenvalues i = 1 ∨ hA.eigenvalues i ∈ Set.Icc 2 2) ∧ μ.support.ncard = 2 ∧
      μ.real {1} = 1 ∧ zeros μ 1 0 = 3 / 2 ∧ zeros μ 1 0 ∉ Set.Iic 1 := by
  intro hA μ
  have hμ : μ = Measure.dirac 1 + Measure.dirac 2 := by
    simp [μ, IsHermitian.vectorSpectralMeasure_diagonal_real]
  have hz : zeros μ 1 0 = 3 / 2 := by
    rw [zeros_one, hμ,
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    norm_num [measureReal_def]
  refine ⟨fun i ↦ ?_, ?_, by simp [hμ, measureReal_def], hz, by rw [hz]; norm_num⟩
  · simpa [spectrum_diagonal, eq_comm, or_comm] using hA.eigenvalues_mem_spectrum_real i
  · rw [hμ, Measure.support_add]
    simp

end TauCeti.Examples.LargestRitzValue
