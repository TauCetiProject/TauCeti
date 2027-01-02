/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.CentralLimitTheorem.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Law

/-!
# The central limit theorem for Gaussian quadratic forms

Let `Xₙ` have the multivariate Gaussian law `N(mₙ, Vₙ)` on a Euclidean space whose dimension may
depend on `n`, with `Vₙ` positive semidefinite, and let `Aₙ` be real symmetric matrices. The
quadratic form `(Xₙ - mₙ)ᵀ Aₙ (Xₙ - mₙ)` has mean `tr(Aₙ Vₙ)` and variance `2 tr((Aₙ Vₙ)²)`. If
`tr((Aₙ Vₙ)²) > 0` for all large `n` and

`‖√Vₙ Aₙ √Vₙ‖² / tr((Aₙ Vₙ)²) → 0`

in the operator norm, then the standardized form converges in distribution to `N(0, 1)`.

The form has the law of `∑ⱼ λⱼ Zⱼ²` with `Zⱼ` independent standard normal variables and `λⱼ` the
eigenvalues of `√Vₙ Aₙ √Vₙ`, so the condition says that no single eigenvalue dominates:
`maxⱼ λⱼ² / ∑ⱼ λⱼ² → 0`. The limit is that of the weighted sums of the independent variables
`Zⱼ² - 1`, by the one-dimensional case of
`TauCeti.tendstoInDistribution_sum_smul_of_tendsto_vecMulVec`.

## Main results

* `TauCeti.Probability.tendstoInDistribution_inner_toEuclideanLin_sub_multivariateGaussian`: the
  central limit theorem for `⟪x - mₙ, Aₙ (x - mₙ)⟫` under `N(mₙ, Vₙ)`;
* `TauCeti.Probability.tendstoInDistribution_quadForm_multivariateGaussian`: the case `mₙ = 0`,
  with the form written `yᵀ Aₙ y`;
* `TauCeti.Probability.tendstoInDistribution_sum_mul_sq_pi_gaussianReal`: the central limit theorem
  for `∑ⱼ lₙⱼ Zⱼ²` with real weights `lₙⱼ`.

## References

* K. V. Mardia and R. J. Marshall, Maximum likelihood estimation of models for residual covariance
  in spatial regression, *Biometrika* 71 (1984), 135–146.
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace TauCeti.Probability

/-- **Central limit theorem for weighted sums of squares of standard normal variables.** Let `Zⱼ` be
independent standard normal variables and `lₙ` finite families of real weights, of sizes that may
depend on `n`, with `∑ⱼ lₙⱼ² > 0` for all large `n`. If `maxⱼ lₙⱼ² / ∑ⱼ lₙⱼ² → 0`, then
`∑ⱼ lₙⱼ Zⱼ²`, minus its mean `∑ⱼ lₙⱼ` and divided by its standard deviation `√(2 ∑ⱼ lₙⱼ²)`,
converges in distribution to `N(0, 1)`. -/
theorem tendstoInDistribution_sum_mul_sq_pi_gaussianReal {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    (l : ∀ n, κ n → ℝ) (hpos : ∀ᶠ n in atTop, 0 < ∑ j, l n j ^ 2)
    (hlim : Tendsto (fun n ↦ ‖l n‖ ^ 2 / ∑ j, l n j ^ 2) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n (z : κ n → ℝ) ↦ (∑ j, l n j * z j ^ 2 - ∑ j, l n j) / √(2 * ∑ j, l n j ^ 2)) atTop id
      (fun n ↦ Measure.pi fun _ : κ n ↦ gaussianReal 0 1) (gaussianReal 0 1) := by
  have hf : AEMeasurable (fun x : ℝ ↦ x ^ 2 - 1) (gaussianReal 0 1) := by fun_prop
  have hL2 : MemLp (fun x : ℝ ↦ x ^ 2 - 1) 2 (gaussianReal 0 1) := by
    convert memLp_eval_gaussianReal (p := 2) 0 1 (Polynomial.X ^ 2 - 1) ENNReal.ofNat_ne_top using 1
    ext x; simp
  have h0 : ∫ x, x ∂(gaussianReal 0 1).map (fun x ↦ x ^ 2 - 1) = 0 := by
    rw [integral_map hf (by fun_prop), integral_sub (integrable_pow_gaussianReal 0 1 2)
      (integrable_const _), integral_sq_gaussianReal]
    simp
  have hvar : Var[id; (gaussianReal 0 1).map fun x ↦ x ^ 2 - 1] = 2 := by
    rw [variance_id_map hf, variance_sub_const (by fun_prop), variance_sq_gaussianReal_zero_one]
  let c (n : ℕ) := (√(2 * ∑ j, l n j ^ 2))⁻¹ • l n
  let w (n : ℕ) (j : κ n) : EuclideanSpace ℝ Unit := PiLp.single 2 () (c n j)
  have hc : Tendsto (fun n ↦ ‖c n‖) atTop (𝓝 0) := by
    have h := (hlim.div_const 2).sqrt
    simp only [zero_div, Real.sqrt_zero] at h
    refine h.congr fun n ↦ ?_
    dsimp only [c]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_div,
      mul_comm _ (2 : ℝ), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), div_eq_inv_mul]
  have key := tendstoInDistribution_sum_smul_of_tendsto_vecMulVec
    (μ := fun n ↦ Measure.pi fun _ : κ n ↦ gaussianReal 0 1)
    (ξ := fun n j z ↦ z j ^ 2 - 1) (w := w) (Q := (2 : ℝ)⁻¹ • 1) (Z := id)
    (μ' := stdGaussian (EuclideanSpace ℝ Unit))
    (fun n ↦ iIndepFun_pi (X := fun _ x ↦ x ^ 2 - 1) fun _ ↦ hf)
    (fun n j ↦ (hasLaw_map hf).fun_comp
      (measurePreserving_eval (fun _ : κ n ↦ gaussianReal 0 1) j).hasLaw)
    ((memLp_map_measure_iff (by fun_prop) hf).2 hL2) h0 ?_ ?_ ?_
  · refine (key.continuous_comp (g := fun g ↦ g ()) (by fun_prop)).congr_map
      (fun _ ↦ Continuous.aemeasurable (by fun_prop)) (by fun_prop)
      (.of_forall fun n ↦ Measure.map_congr (.of_forall fun z ↦ ?_)) ?_
    · simp only [Function.comp_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, w,
        PiLp.single_eq_same, c, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum _ _ (√_)⁻¹]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · simpa using (measurePreserving_eval_multivariateGaussian (μ := 0)
        (S := (1 : Matrix Unit Unit ℝ)) Matrix.PosSemidef.one (i := ())).map_eq
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with n hn
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.sum_apply, vecMulVec_apply, w, PiLp.single_eq_same, c, Pi.smul_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ← sq, mul_pow,
      ← Finset.mul_sum, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * ∑ j, l n j ^ 2)]
    field_simp
  · intro δ hδ
    filter_upwards [hc.eventually (gt_mem_nhds hδ)] with n hn j
    simpa only [w, PiLp.norm_single] using (norm_le_pi_norm (c n) j).trans hn.le
  · simp [hvar, smul_smul, HasLaw.id]

/-- **Central limit theorem for Gaussian quadratic forms.** Let `Vₙ` be positive semidefinite and
`Aₙ` symmetric real matrices, of sizes that may depend on `n`, with `tr((Aₙ Vₙ)²) > 0` for all large
`n`. If `‖√Vₙ Aₙ √Vₙ‖² / tr((Aₙ Vₙ)²) → 0` in the operator norm, then under `N(mₙ, Vₙ)` the centred
quadratic form `⟪x - mₙ, Aₙ (x - mₙ)⟫`, minus its mean `tr(Aₙ Vₙ)` and divided by its standard
deviation `√(2 tr((Aₙ Vₙ)²))`, converges in distribution to `N(0, 1)`. -/
theorem tendstoInDistribution_inner_toEuclideanLin_sub_multivariateGaussian {κ : ℕ → Type*}
    [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)] (m : ∀ n, EuclideanSpace ℝ (κ n))
    {A V : ∀ n, Matrix (κ n) (κ n) ℝ} (hA : ∀ n, (A n).IsHermitian) (hV : ∀ n, (V n).PosSemidef)
    (hpos : ∀ᶠ n in atTop, 0 < ((A n * V n) ^ 2).trace)
    (hlim : Tendsto (fun n ↦ ‖CFC.sqrt (V n) * A n * CFC.sqrt (V n)‖ ^ 2 /
      ((A n * V n) ^ 2).trace) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n x ↦ (⟪x - m n, (A n).toEuclideanLin (x - m n)⟫ - (A n * V n).trace) /
        √(2 * ((A n * V n) ^ 2).trace)) atTop id
      (fun n ↦ multivariateGaussian (m n) (V n)) (gaussianReal 0 1) := by
  have hB n := isHermitian_sqrt_mul_mul_sqrt (V n) (hA n)
  have htr n : (A n * V n).trace = ∑ j, (hB n).eigenvalues j := by
    rw [← (hV n).trace_sqrt_mul_mul_sqrt, (hB n).trace_eq_sum_eigenvalues]
    simp
  have htr2 n : ((A n * V n) ^ 2).trace = ∑ j, (hB n).eigenvalues j ^ 2 := by
    have h := (hB n).trace_pow_eq_sum_eigenvalues_pow 2
    rw [pow_two, (hV n).trace_sqrt_mul_mul_sqrt_mul_self, Matrix.mul_assoc, ← pow_two] at h
    simpa using h
  simp only [(hB _).l2_opNorm_eq_norm_eigenvalues, htr2] at hlim
  simp only [htr2] at hpos
  have key := tendstoInDistribution_sum_mul_sq_pi_gaussianReal (fun n ↦ (hB n).eigenvalues) hpos
    hlim
  simp only [htr, htr2]
  refine key.congr_map (fun n ↦ by fun_prop) (by fun_prop) (.of_forall fun n ↦ ?_) rfl
  have h := congrArg (Measure.map fun t ↦ (t - ∑ j, (hB n).eigenvalues j) /
    √(2 * ∑ j, (hB n).eigenvalues j ^ 2))
    (map_inner_toEuclideanLin_sub_multivariateGaussian (m n) (V n) (hB n))
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)] at h
  simpa only [Function.comp_def] using h.symm

/-- **Central limit theorem for centred Gaussian quadratic forms.** Let `Vₙ` be positive
semidefinite and `Aₙ` symmetric real matrices, of sizes that may depend on `n`, with
`tr((Aₙ Vₙ)²) > 0` for all large `n`. If `‖√Vₙ Aₙ √Vₙ‖² / tr((Aₙ Vₙ)²) → 0` in the operator norm,
then `(yᵀ Aₙ y - tr(Aₙ Vₙ)) / √(2 tr((Aₙ Vₙ)²))` under `N(0, Vₙ)` converges in distribution to
`N(0, 1)`. -/
theorem tendstoInDistribution_quadForm_multivariateGaussian {κ : ℕ → Type*}
    [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)] {A V : ∀ n, Matrix (κ n) (κ n) ℝ}
    (hA : ∀ n, (A n).IsHermitian) (hV : ∀ n, (V n).PosSemidef)
    (hpos : ∀ᶠ n in atTop, 0 < ((A n * V n) ^ 2).trace)
    (hlim : Tendsto (fun n ↦ ‖CFC.sqrt (V n) * A n * CFC.sqrt (V n)‖ ^ 2 /
      ((A n * V n) ^ 2).trace) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n (y : EuclideanSpace ℝ (κ n)) ↦ (WithLp.ofLp y ⬝ᵥ (A n *ᵥ WithLp.ofLp y) -
        (A n * V n).trace) / √(2 * ((A n * V n) ^ 2).trace)) atTop id
      (fun n ↦ multivariateGaussian 0 (V n)) (gaussianReal 0 1) := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm] using
    tendstoInDistribution_inner_toEuclideanLin_sub_multivariateGaussian (fun _ ↦ 0) hA hV hpos hlim

end TauCeti.Probability
