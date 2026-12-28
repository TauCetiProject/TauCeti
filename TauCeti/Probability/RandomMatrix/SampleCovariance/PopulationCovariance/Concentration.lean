/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.PopulationCovariance
public import TauCeti.Probability.Moments.HansonWright
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.SampleCovariance.Measurable
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Independence.Matrix

/-!
# Column errors of a sample covariance with a population covariance

Let `X` be an `m × n` matrix with independent directionally sub-Gaussian entries of unit second
moment, let `A` be a deterministic `p × m` matrix, and let `Y = A X`, whose columns have
population covariance `T = A Aᴴ`. For a deterministic test matrix `C`, the column error
`n⁻¹ (yₖᴴ Rₖ C yₖ - tr (T Rₖ C))` (`Matrix.populationCovarianceColumnError`) is a centered
quadratic form in the column `xₖ`, with the matrix `n⁻¹ Aᴴ Rₖ C A` independent of `xₖ`. The
Hanson–Wright inequality and a union bound over the columns show that all errors are small at the
same time, up to a probability which is exponentially small in `n` when `‖A‖`, `‖C‖` and `m / n` are
bounded. So along a sequence of growing dimensions the largest error tends to zero almost surely.

## Main results

* `ProbabilityTheory.iIndepFun.measureReal_norm_populationCovarianceColumnError_gt_le`: the tail
  bound for the error of one column, with moment assumptions on that column only.
* `ProbabilityTheory.iIndepFun.measureReal_exists_norm_populationCovarianceColumnError_gt_le`: the
  tail bound for the largest column error.
* `TauCeti.Probability.ae_tendsto_norm_populationCovarianceColumnError`: almost sure convergence of
  the largest column error to zero.

## References

* Z. D. Bai, J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*, 2nd ed.,
  Springer, 2010, Chapter 4.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω p m n : Type*} [MeasurableSpace Ω] [Fintype p] [Fintype m] [Fintype n]
  [DecidableEq p] [DecidableEq m] [DecidableEq n] {P : Measure Ω} {X : Ω → Matrix m n ℂ} {K : ℝ≥0}

omit [Fintype n] [DecidableEq n] in
/-- The operator norm of the matrix `c Aᴴ R C A` of the quadratic form in a column. -/
private lemma norm_smul_conjTranspose_mul_mul_mul_le {A : Matrix p m ℂ} {R C : Matrix p p ℂ}
    {c : ℂ} {b r : ℝ}
    (hR : ‖R‖ ≤ r) (hb : ‖A‖ ^ 2 * ‖C‖ * r ≤ b) : ‖c • (Aᴴ * R * C * A)‖ ≤ ‖c‖ * b := by
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hb) (norm_nonneg _)
  calc _ ≤ ‖Aᴴ‖ * ‖R‖ * ‖C‖ * ‖A‖ :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ((l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _))
    _ ≤ ‖A‖ * r * ‖C‖ * ‖A‖ := by
        rw [l2_opNorm_conjTranspose]
        gcongr
    _ = _ := by ring

/-- **Tail bound for one column error.** Let the entries of the `m × n` matrix `X` be independent,
let those of the column `k` be of unit second moment and directionally sub-Gaussian with proxy `K`,
and let `A` and `C` be deterministic. If `‖A‖² ‖C‖ / |Im z| ≤ b` and `m ≤ d`, then the probability
that the error of the column `k` of `Y = A X`, for the population covariance `A Aᴴ` and the test
matrix `C`, exceeds `t` is at most `2 exp (-c min (n² t² / (K² b² d)) (n t / (K b)))` with an
absolute constant `c`. -/
theorem measureReal_norm_populationCovarianceColumnError_gt_le
    (hind : iIndepFun (fun ij : m × n ↦ fun ω ↦ X ω ij.1 ij.2) P) (hm : AEMeasurable X P) (k : n)
    (hX : ∀ i (u : ℂ), HasSubgaussianMGF (fun ω ↦ (star u * X ω i k).re) (‖u‖₊ ^ 2 * K) P)
    (hunit : ∀ i, ∫ ω, ‖X ω i k‖ ^ 2 ∂P = 1) (A : Matrix p m ℂ) (C : Matrix p p ℂ)
    {z : ℂ} (hz : z.im ≠ 0)
    {b d : ℝ} (hb : ‖A‖ ^ 2 * ‖C‖ * |z.im|⁻¹ ≤ b) (hd : (Fintype.card m : ℝ) ≤ d) {t : ℝ} :
    P.real {ω | t < ‖populationCovarianceColumnError (A * Aᴴ) (A * X ω) C z k‖} ≤
      2 * Real.exp (-(1 / 150528) * min (t ^ 2 / ((K : ℝ) ^ 2 *
        (d * ((Fintype.card n : ℝ)⁻¹ * b) ^ 2))) (t / (K * ((Fintype.card n : ℝ)⁻¹ * b)))) := by
  -- The matrix of the quadratic form, as a function of the data without the column `k`.
  let M (W : Matrix m n ℂ) : Matrix m m ℂ :=
    (Fintype.card n : ℂ)⁻¹ • (Aᴴ * (sampleCovariance (A * W) - z • 1)⁻¹ * C * A)
  have hM : Measurable M := by fun_prop
  have hop (W : Matrix m n ℂ) : ‖M W‖ ≤ (Fintype.card n : ℝ)⁻¹ * b := by
    simpa only [norm_inv, Complex.norm_natCast] using
      norm_smul_conjTranspose_mul_mul_mul_le (c := (Fintype.card n : ℂ)⁻¹)
        ((isHermitian_sampleCovariance (A * W)).l2_opNorm_inv_sub_smul_one_le hz) hb
  have hF (W : Matrix m n ℂ) :
      ∑ i, ∑ j, ‖M W i j‖ ^ 2 ≤ d * ((Fintype.card n : ℝ)⁻¹ * b) ^ 2 :=
    (sum_sum_norm_sq_le_card_mul_l2_opNorm_sq _).trans
      (mul_le_mul hd (pow_le_pow_left₀ (norm_nonneg _) (hop W) 2) (by positivity)
        ((Nat.cast_nonneg _).trans hd))
  have hup : Measurable (fun W : Matrix m n ℂ ↦ W.updateCol k 0) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.updateCol_apply]
    split_ifs <;> fun_prop
  have hcol := hind.precomp (g := fun i : m ↦ (i, k)) fun i j h ↦ congrArg Prod.fst h
  have h := hcol.measureReal_norm_star_dotProduct_mulVec_sub_sum_diag_gt_le_of_ae_bound
    hX ((hM.comp hup).comp_aemeasurable hm)
    ((hind.indepFun_updateCol_zero hm k).comp hM measurable_id)
    (.of_forall fun ω ↦ hF _) (.of_forall fun ω ↦ hop _) (t := t)
  -- The centered quadratic form is the column error.
  have hform (ω : Ω) : star (fun i ↦ X ω i k) ⬝ᵥ M ((X ω).updateCol k 0) *ᵥ (fun i ↦ X ω i k) -
      ∑ i, M ((X ω).updateCol k 0) i i * ((∫ ω', ‖X ω' i k‖ ^ 2 ∂P : ℝ) : ℂ) =
        populationCovarianceColumnError (A * Aᴴ) (A * X ω) C z k := by
    rw [populationCovarianceColumnError_mul_conjTranspose_mul]
    simp only [M, hunit, Matrix.trace, Matrix.diag_apply, Matrix.col_apply', Complex.ofReal_one,
      mul_one]
  simpa only [hform, Function.comp_def] using h

/-- **Tail bound for the largest column error.** Let the entries of the `m × n` matrix `X` be
independent, of unit second moment and directionally sub-Gaussian with proxy `K`, and let `A` and
`C` be deterministic. If `‖A‖² ‖C‖ / |Im z| ≤ b` and `m ≤ d`, then the probability that some column
error of `Y = A X` for the population covariance `A Aᴴ` and the test matrix `C` exceeds `t` is at
most `2 n exp (-c min (n² t² / (K² b² d)) (n t / (K b)))` with an absolute constant `c`. -/
theorem measureReal_exists_norm_populationCovarianceColumnError_gt_le
    (hind : iIndepFun (fun ij : m × n ↦ fun ω ↦ X ω ij.1 ij.2) P)
    (hX : ∀ i j (u : ℂ), HasSubgaussianMGF (fun ω ↦ (star u * X ω i j).re) (‖u‖₊ ^ 2 * K) P)
    (hunit : ∀ i j, ∫ ω, ‖X ω i j‖ ^ 2 ∂P = 1) (A : Matrix p m ℂ) (C : Matrix p p ℂ)
    {z : ℂ} (hz : z.im ≠ 0)
    {b d : ℝ} (hb : ‖A‖ ^ 2 * ‖C‖ * |z.im|⁻¹ ≤ b) (hd : (Fintype.card m : ℝ) ≤ d) {t : ℝ} :
    P.real {ω | ∃ k, t < ‖populationCovarianceColumnError (A * Aᴴ) (A * X ω) C z k‖} ≤
      2 * Fintype.card n * Real.exp (-(1 / 150528) * min (t ^ 2 / ((K : ℝ) ^ 2 *
        (d * ((Fintype.card n : ℝ)⁻¹ * b) ^ 2))) (t / (K * ((Fintype.card n : ℝ)⁻¹ * b)))) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hm : AEMeasurable X P := .of_eval fun i ↦ .of_eval fun j ↦
    (integrable_of_hasSubgaussianMGF_re_star_mul (hX i j)).aemeasurable
  rw [Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun k _ ↦
    hind.measureReal_norm_populationCovarianceColumnError_gt_le hm k (hX · k) (hunit · k) A C hz hb
      hd (t := t)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p m q : ℕ → ℕ}
  {X : (n : ℕ) → Ω → Matrix (Fin (m n)) (Fin (q n)) ℂ} {K : ℝ≥0}

/-- The factor `x` of the tail bound is absorbed by half of the exponent. -/
private lemma two_mul_mul_exp_neg_mul_le {r x y : ℝ} (hr : 0 < r) (hy : y ≤ x) :
    2 * x * Real.exp (-r * x) ≤ 4 / r * Real.exp (-(r / 2) * y) := by
  have h : 2 * x ≤ 4 / r * Real.exp (r / 2 * x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith [Real.add_one_le_exp (r / 2 * x)]
  calc _ ≤ 4 / r * Real.exp (r / 2 * x) * Real.exp (-r * x) := by gcongr
    _ = 4 / r * Real.exp (-(r / 2) * x) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    _ ≤ _ := by
      gcongr 4 / r * Real.exp ?_
      nlinarith

/-- **Uniform concentration of the column errors.** Let `Xₙ` be `m(n) × q(n)` matrices, each with
independent entries of unit second moment which are directionally sub-Gaussian with a common proxy,
and let `Aₙ` and `Cₙ` be deterministic. If eventually `n ≤ q(n)`, and `‖Aₙ‖`, `‖Cₙ‖` and
`m(n) / q(n)` are eventually bounded, then almost surely the largest column error of `Aₙ Xₙ` for the
population covariance `Aₙ Aₙᴴ` and the test matrix `Cₙ` tends to zero. The matrices of different
sizes may have any coupling. -/
theorem ae_tendsto_norm_populationCovarianceColumnError
    (hind : ∀ n, iIndepFun (fun ij : Fin (m n) × Fin (q n) ↦ fun ω ↦ X n ω ij.1 ij.2) P)
    (hX : ∀ n i j (u : ℂ), HasSubgaussianMGF (fun ω ↦ (star u * X n ω i j).re) (‖u‖₊ ^ 2 * K) P)
    (hunit : ∀ n i j, ∫ ω, ‖X n ω i j‖ ^ 2 ∂P = 1)
    {A : (n : ℕ) → Matrix (Fin (p n)) (Fin (m n)) ℂ}
    {C : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) ℂ}
    {a c κ : ℝ} (hA : ∀ᶠ n in atTop, ‖A n‖ ≤ a) (hC : ∀ᶠ n in atTop, ‖C n‖ ≤ c)
    (hq : ∀ᶠ n in atTop, n ≤ q n) (hm : ∀ᶠ n in atTop, (m n : ℝ) ≤ κ * q n)
    {z : ℂ} (hz : z.im ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      ‖populationCovarianceColumnError (A n * (A n)ᴴ) (A n * X n ω) (C n) z‖) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := (hind 0).isProbabilityMeasure
  -- Replace the bounds by positive ones.
  let L : ℝ≥0 := max K 1
  have hL : 0 < (L : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast le_max_right K 1)
  have hXL n i j u := (hX n i j u).mono
    (mul_le_mul_of_nonneg_left (le_max_left K 1) (by positivity))
  set b := a ^ 2 * |c| * |z.im|⁻¹ + 1
  have hb : 0 < b := by positivity
  set κ' := |κ| + 1
  have hκ : 0 < κ' := by positivity
  refine TauCeti.MeasureTheory.ae_tendsto_of_tsum_dist_ge_ne_top fun ε hε ↦ ?_
  set r := 1 / 150528 * min ((ε / 2) ^ 2 / ((L : ℝ) ^ 2 * (κ' * b ^ 2))) (ε / 2 / (L * b))
  have hr : 0 < r := by positivity
  have hs : Summable fun n : ℕ ↦ 4 / r * Real.exp (-(r / 2) * n) := by
    simpa only [pow_zero, one_mul] using
      (Real.summable_pow_mul_exp_neg_nat_mul 0 (half_pos hr)).mul_left (4 / r)
  have hsum : Summable fun n ↦ P.real {ω | ε ≤ dist
      ‖populationCovarianceColumnError (A n * (A n)ᴴ) (A n * X n ω) (C n) z‖ 0} := by
    refine hs.of_norm_bounded_eventually_nat ?_
    filter_upwards [hA, hC, hq, hm, eventually_gt_atTop 0] with n hAn hCn hqn hmn hn
    have hn' : (0 : ℝ) < q n := by exact_mod_cast hn.trans_le hqn
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hbn : ‖A n‖ ^ 2 * ‖C n‖ * |z.im|⁻¹ ≤ b := by
      have : ‖A n‖ ^ 2 * ‖C n‖ * |z.im|⁻¹ ≤ a ^ 2 * |c| * |z.im|⁻¹ := by
        gcongr
        exact hCn.trans (le_abs_self c)
      linarith
    have hdn : (Fintype.card (Fin (m n)) : ℝ) ≤ κ' * q n := by
      rw [Fintype.card_fin]
      refine hmn.trans (mul_le_mul_of_nonneg_right ?_ hn'.le)
      linarith [le_abs_self κ]
    refine ((measureReal_mono fun ω hω ↦ ?_).trans
      (((hind n).measureReal_exists_norm_populationCovarianceColumnError_gt_le (hXL n) (hunit n)
        (A n) (C n) hz hbn hdn (t := ε / 2)).trans_eq ?_)).trans
          (two_mul_mul_exp_neg_mul_le hr (Nat.cast_le.2 hqn))
    · rw [Set.mem_ofPred_eq, dist_zero_right, norm_norm] at hω
      by_contra h
      simp only [Set.mem_ofPred_eq, not_exists, not_lt] at h
      linarith [(pi_norm_le_iff_of_nonneg (by positivity)).2 h]
    · have h₁ : (ε / 2) ^ 2 / ((L : ℝ) ^ 2 * (κ' * q n * ((q n : ℝ)⁻¹ * b) ^ 2)) =
          q n * ((ε / 2) ^ 2 / ((L : ℝ) ^ 2 * (κ' * b ^ 2))) := by
        field_simp
      have h₂ : ε / 2 / (L * ((q n : ℝ)⁻¹ * b)) = q n * (ε / 2 / (L * b)) := by
        field_simp
      rw [Fintype.card_fin, h₁, h₂, ← mul_min_of_nonneg _ _ hn'.le]
      congr 2
      ring
  refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum fun n ↦ ?_)
  rw [ofReal_measureReal]

end TauCeti.Probability
