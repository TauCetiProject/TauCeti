/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Weak.Basic
public import TauCeti.Analysis.Normed.Module.GaussianSum.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Exponential square integrability of finite Gaussian sums

For a finite family `x` in a normed space and `δ : ℝ`, the function `exp (δ * ‖S‖ ^ 2)` of the
Gaussian sum `S = ∑ i, gᵢ • xᵢ` is integrable exactly below a threshold set by the largest
scalar variance of `S`. That variance is the square of the weak `L²` norm
`σ = weakLpNorm 2 x`, the supremum of `(∑ i, |f (x i)| ^ 2) ^ (1 / 2)` over functionals of norm at
most one. For independent real standard Gaussian coefficients the condition is
`2 * δ * σ ^ 2 < 1`, and for independent standard circular Gaussian coefficients, with second
absolute moment one, it is `δ * σ ^ 2 < 1`.

Sufficiency follows from the Cauchy–Schwarz bound `‖S‖ ≤ σ * ‖g‖₂` and the exponential moments
of a sum of independent squared Gaussians. For necessity, the weak norm is attained by a
functional `f` of norm at most one, and `exp (δ * f(S) ^ 2)`, respectively the same with the
real part of `f(S)`, is the exponential of a scaled square of a one-dimensional Gaussian. No
completeness of the normed space is needed, and the family may be empty.

These are the finite-sum cases of the exact exponential integrability of Gaussian series; for a
convergent series the integrability of its finite head is controlled by them.

## Main results

* `TauCeti.integrable_exp_mul_norm_sq_gaussianSumCLM_iff`: real Gaussian coefficients.
* `TauCeti.integrable_exp_mul_norm_sq_complexGaussianSum_iff`: circular Gaussian coefficients.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.4, pp. 34–37. The exact threshold refines the exponential integrability
  of Gaussian sums proved there.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti

section Coordinates

variable {κ : Type*} [Fintype κ]

/-- A nonnegative continuous function of standard Gaussian coordinates that is dominated by
`c` times their squared Euclidean norm has `exp (δ * h)` integrable when `2 * δ * c < 1`. -/
private theorem integrable_exp_mul_pi_gaussianReal_of_le {h : (κ → ℝ) → ℝ} (hh : Continuous h)
    (h0 : ∀ u, 0 ≤ h u) {c δ : ℝ} (hb : ∀ u, h u ≤ c * ∑ j, u j ^ 2) (hc : 2 * δ * c < 1) :
    Integrable (fun u ↦ exp (δ * h u)) (Measure.pi fun _ : κ ↦ gaussianReal 0 1) := by
  have hm : AEStronglyMeasurable (fun u ↦ exp (δ * h u))
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1) := by fun_prop
  rcases le_or_gt δ 0 with hδ | hδ
  · refine Integrable.of_bound hm 1 (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hδ (h0 u)
  · have hi : Integrable (fun u : κ → ℝ ↦ exp (δ * ∑ j, c * u j ^ 2))
        (Measure.pi fun _ : κ ↦ gaussianReal 0 1) :=
      (Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff (fun _ ↦ c) δ).2
        fun _ ↦ hc
    refine hi.mono' hm (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, ← Finset.mul_sum]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (hb u) hδ.le)

/-- If `exp (δ * h)` is integrable for standard Gaussian coordinates, `δ ≥ 0`, and `h` dominates
the square of the linear form with coefficients `b`, then `2 * δ * ∑ j, b j ^ 2 < 1`. -/
private theorem two_mul_mul_sum_sq_lt_one_of_integrable {h : (κ → ℝ) → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hint : Integrable (fun u ↦ exp (δ * h u)) (Measure.pi fun _ : κ ↦ gaussianReal 0 1))
    (b : κ → ℝ) (hb : ∀ u, (∑ j, b j * u j) ^ 2 ≤ h u) :
    2 * δ * ∑ j, b j ^ 2 < 1 := by
  refine (Probability.mem_integrableExpSet_sq_sum_mul_pi_gaussianReal_iff b δ).1 ?_
  refine hint.mono (by fun_prop : Continuous fun u : κ → ℝ ↦
    exp (δ * (∑ j, b j * u j) ^ 2)).aestronglyMeasurable (.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (hb u) hδ)

end Coordinates

variable {ι : Type*} [Fintype ι]

section Real

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Exponential square integrability of real Gaussian sums.** For a finite family `x` and
independent real standard Gaussian coefficients, `exp (δ * ‖∑ i, gᵢ • xᵢ‖ ^ 2)` is integrable
exactly when `2 * δ * σ ^ 2 < 1`, where `σ` is the weak `L²` norm of `x`. -/
theorem integrable_exp_mul_norm_sq_gaussianSumCLM_iff (x : ι → Y) (δ : ℝ) :
    Integrable (fun g ↦ exp (δ * ‖gaussianSumCLM x g‖ ^ 2)) (stdGaussian (EuclideanSpace ℝ ι)) ↔
      2 * δ * weakLpNorm (𝕜 := ℝ) 2 x ^ 2 < 1 := by
  rw [← map_pi_eq_stdGaussian, integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, gaussianSumCLM_apply]
  constructor
  · intro hint
    rcases le_or_gt δ 0 with hδ | hδ
    · nlinarith [sq_nonneg (weakLpNorm (𝕜 := ℝ) 2 x)]
    obtain ⟨f, hf, hfW⟩ := exists_norm_le_one_norm_eval_eq_weakLpNorm (𝕜 := ℝ) 2 x
    have hlt := two_mul_mul_sum_sq_lt_one_of_integrable hδ.le hint (fun i ↦ f (x i)) fun u ↦ by
      have heq : ∑ i, f (x i) * u i = f (∑ i, u i • x i) := by
        simp [map_sum, mul_comm]
      rw [heq, ← sq_abs, ← Real.norm_eq_abs]
      gcongr
      exact (f.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hf)
    rw [← hfW, EuclideanSpace.real_norm_sq_eq]
    simpa using hlt
  · intro hW
    refine integrable_exp_mul_pi_gaussianReal_of_le (c := weakLpNorm (𝕜 := ℝ) 2 x ^ 2)
      (by fun_prop) (fun _ ↦ by positivity) (fun u ↦ ?_) (by linarith)
    calc ‖∑ i, u i • x i‖ ^ 2 ≤ (weakLpNorm (𝕜 := ℝ) 2 x * ‖WithLp.toLp 2 u‖) ^ 2 := by
          gcongr
          exact norm_sum_smul_le_weakLpNorm_two_mul x u
      _ = weakLpNorm (𝕜 := ℝ) 2 x ^ 2 * ∑ i, u i ^ 2 := by
          rw [mul_pow, EuclideanSpace.real_norm_sq_eq]

end Real

section Complex

/-- The standard circular Gaussian coefficients in terms of independent real standard Gaussian
coordinates `u`: `zᵢ = (u (inl i) + u (inr i) * I) / √2`. -/
private noncomputable def circularCoords (u : ι ⊕ ι → ℝ) (i : ι) : ℂ :=
  (Real.sqrt 2)⁻¹ • ((u (.inl i) : ℂ) + u (.inr i) * Complex.I)

omit [Fintype ι] in
@[fun_prop]
private theorem continuous_circularCoords : Continuous (circularCoords (ι := ι)) := by
  unfold circularCoords
  fun_prop

/-- The squared Euclidean norm of the circular coefficients is half that of their real
coordinates. -/
private theorem sum_norm_circularCoords_sq (u : ι ⊕ ι → ℝ) :
    ∑ i, ‖circularCoords u i‖ ^ 2 = (∑ j, u j ^ 2) / 2 := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [circularCoords, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt zero_le_two, Complex.sq_norm, Complex.normSq_add_mul_I]
  ring

/-- The real coefficients of the real part of `∑ i, zᵢ * aᵢ` in the real coordinates of the
circular coefficients `z`. -/
private noncomputable def reCoeffs (a : ι → ℂ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i ↦ (Real.sqrt 2)⁻¹ * (a i).re) fun i ↦ -((Real.sqrt 2)⁻¹ * (a i).im)

private theorem sum_reCoeffs_mul (a : ι → ℂ) (u : ι ⊕ ι → ℝ) :
    ∑ j, reCoeffs a j * u j = (∑ i, circularCoords u i * a i).re := by
  rw [Complex.re_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [reCoeffs, circularCoords, Sum.elim_inl, Sum.elim_inr, smul_mul_assoc,
    Complex.smul_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, smul_eq_mul]
  ring

private theorem sum_reCoeffs_sq (a : ι → ℂ) :
    ∑ j, reCoeffs a j ^ 2 = (∑ i, ‖a i‖ ^ 2) / 2 := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [reCoeffs, Sum.elim_inl, Sum.elim_inr, Complex.sq_norm, Complex.normSq_apply, neg_sq,
    mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Exponential square integrability of circular Gaussian sums.** For a finite family `x` and
independent standard circular Gaussian coefficients, `exp (δ * ‖∑ i, zᵢ • xᵢ‖ ^ 2)` is
integrable exactly when `δ * σ ^ 2 < 1`, where `σ` is the complex weak `L²` norm of `x`. -/
theorem integrable_exp_mul_norm_sq_complexGaussianSum_iff (x : ι → E) (δ : ℝ) :
    Integrable (fun z : ι → ℂ ↦ exp (δ * ‖∑ i, z i • x i‖ ^ 2))
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) ↔
      δ * weakLpNorm (𝕜 := ℂ) 2 x ^ 2 < 1 := by
  classical
  have hmap : Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1 =
      (Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1).map circularCoords := by
    -- `circularCoords` is the coordinate map of this representation.
    rw [Probability.properComplexGaussianMeasure_zero_one_eq_map_pi_gaussianReal]
    rfl
  rw [← Probability.properComplexGaussianMeasure_zero_one_eq_pi, hmap,
    integrable_map_measure (by fun_prop : Continuous fun z : ι → ℂ ↦
      exp (δ * ‖∑ i, z i • x i‖ ^ 2)).aestronglyMeasurable
      continuous_circularCoords.aemeasurable]
  simp only [Function.comp_def]
  constructor
  · intro hint
    rcases le_or_gt δ 0 with hδ | hδ
    · nlinarith [sq_nonneg (weakLpNorm (𝕜 := ℂ) 2 x)]
    obtain ⟨f, hf, hfW⟩ := exists_norm_le_one_norm_eval_eq_weakLpNorm (𝕜 := ℂ) 2 x
    have hlt := two_mul_mul_sum_sq_lt_one_of_integrable hδ.le hint (reCoeffs fun i ↦ f (x i))
      fun u ↦ by
        rw [sum_reCoeffs_mul, ← sq_abs]
        gcongr
        refine (Complex.abs_re_le_norm _).trans ?_
        have h := (f.le_opNorm (∑ i, circularCoords u i • x i)).trans
          (mul_le_of_le_one_left (norm_nonneg _) hf)
        simpa only [map_sum, map_smul, smul_eq_mul] using h
    rw [← hfW, EuclideanSpace.norm_sq_eq]
    rw [sum_reCoeffs_sq] at hlt
    linarith
  · intro hW
    refine integrable_exp_mul_pi_gaussianReal_of_le (c := weakLpNorm (𝕜 := ℂ) 2 x ^ 2 / 2)
      (by fun_prop) (fun _ ↦ by positivity) (fun u ↦ ?_) (by linarith)
    calc ‖∑ i, circularCoords u i • x i‖ ^ 2 ≤
          (weakLpNorm (𝕜 := ℂ) 2 x * ‖WithLp.toLp 2 (circularCoords u)‖) ^ 2 := by
          gcongr
          exact norm_sum_smul_le_weakLpNorm_two_mul x (circularCoords u)
      _ = weakLpNorm (𝕜 := ℂ) 2 x ^ 2 / 2 * ∑ j, u j ^ 2 := by
          rw [mul_pow, EuclideanSpace.norm_sq_eq]
          simp only [sum_norm_circularCoords_sq]
          ring

end Complex

end TauCeti
