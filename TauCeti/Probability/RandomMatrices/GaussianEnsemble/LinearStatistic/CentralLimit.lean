/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Basic
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Calculus.FDeriv.ExpSmul
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Dilated
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.CentralLimitTheorem.SteinEquation
import TauCeti.Probability.CramerWold
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.Semicircle.Chebyshev
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LinearStatistic.AsymptoticLoopEquation
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LinearStatistic.Fluctuation
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# The central limit theorem for linear statistics of the Gaussian ensembles

Let `Hₙ` be the matrix of the Gaussian orthogonal (`β = 1`) or unitary (`β = 2`) ensemble of
dimension `n + 1`, normalized so that its spectrum fills `[-2, 2]`. For a real polynomial `f` with
`f(2 cos θ) = a₀ + ∑ aₖ cos kθ`, the centred linear statistic `tr f(Hₙ) - E tr f(Hₙ)` converges in
distribution, with no normalization, to the centred normal law with variance `(2β)⁻¹ ∑ k aₖ²`
(`TauCeti.Probability.gaussianEnsemble_linear_statistic_clt`). For several polynomials the
convergence is joint, with the covariance `(2β)⁻¹ ∑ k aₖ bₖ`
(`TauCeti.Probability.gaussianEnsemble_linear_statistic_joint_clt`). This matrix is positive
semidefinite (`TauCeti.Probability.posSemidef_sum_chebyshevCoeff_mul_chebyshevCoeff`), and its
quadratic form at `t` is the variance for the polynomial `∑ t i f i`
(`TauCeti.Probability.inner_toEuclideanLin_sum_chebyshevCoeff_mul_chebyshevCoeff`). The rescaled
Chebyshev polynomials `Cₖ(2 cos θ) = 2 cos kθ` diagonalize this covariance: the limits of their
centred statistics are independent with variances `2k / β`
(`TauCeti.Probability.tendstoInDistribution_sum_eval_chebyshevC_eigenvalues`).

## Proof

Let `Z = tr f(H) - E tr f(H)`. By the characteristic function form of Stein's equation it suffices
that `E[Z exp (i t Z)] - i t v E[exp (i t Z)] → 0` for each `t`. The linearized loop equations for
the test function `φ = exp (i t Z)` express the covariance of `φ` with `tr Cₖ₊₁(H)` through the
derivatives of `φ`. As `∂φ = i t φ ∂ tr f(H)`, their contribution is `i t κ E[φ N⁻¹ tr (f' Sₖ)(H)]`,
with `κ = 2 / β`, and by the law of large numbers this is `i t κ (∫ f' Sₖ dσ) E[φ]` in the limit,
where `σ` is the standard semicircle law. The expansions `f = a₀ + ∑ (aₖ / 2) Cₖ` and
`f' = ∑ (k aₖ / 2) Sₖ₋₁`, with the polynomials `Sₖ` orthonormal for `σ`, give the variance `v`. The
joint statement follows by the Cramér–Wold theorem, because a linear combination of linear
statistics is a linear statistic.

## References

* K. Johansson, *On fluctuations of eigenvalues of random Hermitian matrices*, Duke Mathematical
  Journal 91 (1998), 151–204, Theorem 2.4.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorems 2.1.31 and 4.3.20.
* G. Lambert, M. Ledoux, C. Webb, *Quantitative normal approximation of linear statistics of
  β-ensembles*, Annals of Probability 47 (2019), 2619–2685.
-/

public section

noncomputable section

open Complex Filter Finset Matrix MeasureTheory Polynomial ProbabilityTheory
open Polynomial.Chebyshev (S)
open scoped RealInnerProductSpace Topology

namespace TauCeti.Probability

/-- The coefficient `aₖ` of `cos kθ` in `p(2 cos θ) = a₀ + ∑ aₖ cos kθ`. -/
private abbrev cosCoeff (p : ℝ[X]) (k : ℕ) : ℝ := chebyshevCoeff (fun x ↦ p.eval (2 * x)) k

/-- The centred linear statistic `tr p(H) - E tr p(H)` on the space of the Gaussian coordinates. -/
private def centred (β n : ℕ) (p : ℝ[X]) (g : Fin n × Fin n → ℝ) : ℝ :=
  (aeval (gaussianEnsemble β n g) p).trace.re -
    ∫ g', (aeval (gaussianEnsemble β n g') p).trace.re ∂(Measure.pi fun _ ↦ gaussianReal 0 1)

variable {β n : ℕ}

private theorem hasTemperateGrowth_centred (p : ℝ[X]) : (centred β n p).HasTemperateGrowth :=
  (hasTemperateGrowth_re_trace_aeval_gaussianEnsemble p).fun_sub (.const _)

private theorem fderiv_centred_apply (p : ℝ[X]) (g v : Fin n × Fin n → ℝ) :
    fderiv ℝ (centred β n p) g v =
      (aeval (gaussianEnsemble β n g) (derivative p) * gaussianEnsemble β n v).trace.re := by
  rw [← fderiv_re_trace_aeval_gaussianEnsemble_apply]
  exact congr($(fderiv_sub_const _) v)

private theorem ofReal_centred (p : ℝ[X]) (g : Fin n × Fin n → ℝ) :
    (centred β n p g : ℂ) = (aeval (gaussianEnsemble β n g) p).trace -
      ∫ g', (aeval (gaussianEnsemble β n g') p).trace ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  simp only [centred, Complex.ofReal_sub, ← integral_complex_ofReal,
    ofReal_re_trace_aeval_gaussianEnsemble]

/-- The centred statistic is linear in the polynomial, and constant polynomials do not contribute
to it. -/
private theorem centred_C_add_sum_smul {κ : Type*} (s : Finset κ) (a : ℝ) (f : κ → ℝ[X])
    (t : κ → ℝ) (g : Fin n × Fin n → ℝ) :
    centred β n (Polynomial.C a + ∑ i ∈ s, t i • f i) g = ∑ i ∈ s, t i * centred β n (f i) g := by
  have hint (i : κ) := ((hasTemperateGrowth_re_trace_aeval_gaussianEnsemble (β := β) (n := n)
    (f i)).integrable_of_isGaussian (Measure.pi fun _ ↦ gaussianReal 0 1)).const_mul (t i)
  simp only [centred, map_add, aeval_C, map_sum, map_smul, trace_add, trace_sum, trace_smul,
    Complex.add_re, Complex.re_sum, Complex.smul_re, smul_eq_mul, mul_sub, sum_sub_distrib]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ ↦ hint i),
    integral_finsetSum _ fun i _ ↦ hint i]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, add_sub_add_left_eq_sub]

/-- The centred statistic of `p` is a combination of those of the polynomials `Cₖ`. -/
private theorem ofReal_centred_eq_sum (p : ℝ[X]) {d : ℕ} (hd : p.natDegree ≤ d)
    (g : Fin n × Fin n → ℝ) :
    (centred β n p g : ℂ) = ∑ k ∈ range d, ((cosCoeff p (k + 1) / 2 : ℝ) : ℂ) *
      ((aeval (gaussianEnsemble β n g) (Chebyshev.C ℝ (k + 1 : ℕ))).trace -
        ∫ g', (aeval (gaussianEnsemble β n g') (Chebyshev.C ℝ (k + 1 : ℕ))).trace
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
  conv_lhs => rw [eq_C_add_sum_chebyshevC p hd, centred_C_add_sum_smul]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, ofReal_centred]

/-- The derivative term of the loop equations for the test function `exp (i t (F - E F))`, where
`F = tr p(H)`, is again an expectation of a linear statistic. -/
private theorem integral_sum_fderiv_cexp_centred (p q : ℝ[X]) (t : ℝ) :
    ∫ g, ∑ ab, fderiv ℝ (fun g ↦ cexp (t * centred β n p g * I)) g (Pi.single ab 1) *
        (gaussianEnsemble β n (Pi.single ab 1) * aeval (gaussianEnsemble β n g) q).trace
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      t * I * ((if β = 1 then 2 else 1 : ℝ) *
        ∫ g, cexp (t * centred β n p g * I) *
          ((n : ℂ)⁻¹ * (aeval (gaussianEnsemble β n g) (derivative p * q)).trace)
            ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  have h := congrArg (fun x : ℝ ↦ (x : ℂ))
    (sum_re_trace_aeval_mul_gaussianEnsemble_single (β := β) g (derivative p) q)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ofReal_re_trace_aeval_gaussianEnsemble] at h
  have hd := (hasTemperateGrowth_centred (β := β) (n := n) p).1.differentiable (by simp) g
  simp only [hd.fderiv_cexp_mul_I_apply, fderiv_centred_apply]
  rw [mul_left_comm ((if β = 1 then 2 else 1 : ℝ) : ℂ), ← h, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun ab _ ↦ ?_
  rw [trace_mul_comm (gaussianEnsemble β n (Pi.single ab 1)),
    ← ofReal_re_trace_aeval_mul_gaussianEnsemble g _ q, Complex.ofReal_re]
  ring

/-- The approximate Stein equation for the centred statistic `Z = tr p(H) - E tr p(H)`:
`E[Z exp (i t Z)] - i t v E[exp (i t Z)] → 0` with `v = κ ∑ k (aₖ / 2)²`. -/
private theorem tendsto_integral_cexp_mul_centred_sub (β : ℕ) (p : ℝ[X]) {d : ℕ}
    (hd : p.natDegree ≤ d) (t : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ g, cexp (t * centred β (n + 1) p g * I) * centred β (n + 1) p g
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) -
        t * ((if β = 1 then 2 else 1) * ∑ k ∈ range d, (k + 1) * (cosCoeff p (k + 1) / 2) ^ 2 : ℝ) *
          I * ∫ g, cexp (t * centred β (n + 1) p g * I) ∂(Measure.pi fun _ ↦ gaussianReal 0 1))
      atTop (𝓝 0) := by
  have hφ (n : ℕ) := (hasTemperateGrowth_centred (β := β) (n := n + 1) p).cexp_mul_I t
  have hφ1 (n : ℕ) : ∀ᵐ g ∂(Measure.pi fun _ : Fin (n + 1) × Fin (n + 1) ↦ gaussianReal 0 1),
      ‖cexp (t * centred β (n + 1) p g * I)‖ ≤ 1 :=
    .of_forall fun g ↦ by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h := tendsto_finsetSum (range d) fun k _ ↦
    ((tendsto_integral_mul_trace_aeval_chebyshevC_sub β k hφ hφ1).add
      ((tendsto_integral_mul_inv_mul_trace_aeval_sub β (derivative p * S ℝ k)
        (fun n ↦ (hφ n).1.continuous.aestronglyMeasurable) hφ1).const_mul
          (t * I * (if β = 1 then 2 else 1 : ℝ)))).const_mul ((cosCoeff p (k + 1) / 2 : ℝ) : ℂ)
  simp only [mul_zero, add_zero, sum_const_zero] at h
  refine h.congr fun n ↦ ?_
  have hint (k : ℕ) : Integrable (fun g ↦ cexp (t * centred β (n + 1) p g * I) *
      ((aeval (gaussianEnsemble β (n + 1) g) (Chebyshev.C ℝ (k + 1 : ℕ))).trace -
        ∫ g', (aeval (gaussianEnsemble β (n + 1) g') (Chebyshev.C ℝ (k + 1 : ℕ))).trace
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1))) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    ((hφ n).fun_mul ((hasTemperateGrowth_trace_aeval_gaussianEnsemble _).fun_sub
      (.const _))).integrable_of_isGaussian _
  have hZ : ∫ g, cexp (t * centred β (n + 1) p g * I) * centred β (n + 1) p g
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = ∑ k ∈ range d, ((cosCoeff p (k + 1) / 2 : ℝ) : ℂ) *
        ∫ g, cexp (t * centred β (n + 1) p g * I) *
          ((aeval (gaussianEnsemble β (n + 1) g) (Chebyshev.C ℝ (k + 1 : ℕ))).trace -
            ∫ g', (aeval (gaussianEnsemble β (n + 1) g') (Chebyshev.C ℝ (k + 1 : ℕ))).trace
              ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ ↦ (hint k).const_mul _]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    simp only [mul_left_comm _ (cexp _), ← Finset.mul_sum, ← ofReal_centred_eq_sum p hd]
  rw [hZ, Complex.ofReal_mul, Complex.ofReal_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [integral_sum_fderiv_cexp_centred, eval_mul,
    integral_eval_derivative_mul_eval_S_semicircleReal]
  push_cast
  ring

/-- The central limit theorem on the space of the Gaussian coordinates, with a common bound `d` for
the degrees that enter. -/
private theorem tendstoInDistribution_centred (hβ : β = 1 ∨ β = 2) (p : ℝ[X]) {d : ℕ}
    (hd : p.natDegree ≤ d) :
    TendstoInDistribution (fun n : ℕ ↦ centred β (n + 1) p) atTop id
      (fun n ↦ Measure.pi fun _ : Fin (n + 1) × Fin (n + 1) ↦ gaussianReal 0 1)
      (gaussianReal 0 (Real.toNNReal
        ((2 * β : ℝ)⁻¹ * ∑ k ∈ Icc 1 d, (k : ℝ) * cosCoeff p k ^ 2))) := by
  obtain ⟨B, hB⟩ := exists_forall_integral_abs_re_trace_aeval_gaussianEnsemble_sub_le β p
  have hv : (if β = 1 then 2 else 1 : ℝ) *
      ∑ k ∈ range d, (k + 1) * (cosCoeff p (k + 1) / 2) ^ 2 =
        (2 * β : ℝ)⁻¹ * ∑ k ∈ Icc 1 d, (k : ℝ) * cosCoeff p k ^ 2 := by
    rw [Finset.sum_Icc_one_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rcases hβ with rfl | rfl
    · rw [ite_eq_left rfl]
      push_cast
      ring
    · rw [ite_eq_right (by norm_num)]
      push_cast
      ring
  have hv0 : 0 ≤ (2 * β : ℝ)⁻¹ * ∑ k ∈ Icc 1 d, (k : ℝ) * cosCoeff p k ^ 2 := by positivity
  refine tendstoInDistribution_of_tendsto_integral_cexp_mul_sub (M := B)
    (fun n ↦ (hasTemperateGrowth_centred p).integrable_of_isGaussian _) hB (fun t ↦ ?_) .id
  rw [Real.coe_toNNReal _ hv0, ← hv]
  exact tendsto_integral_cexp_mul_centred_sub β p hd t

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {G : ∀ n : ℕ, Ω n → Fin (n + 1) × Fin (n + 1) → ℝ}

private theorem sum_eval_eigenvalues_sub_integral_eq
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) (p : ℝ[X]) (n : ℕ)
    (ω : Ω n) :
    ∑ i, p.eval ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i) -
        ∫ ω', ∑ i, p.eval ((isHermitian_gaussianEnsemble β (n + 1) (G n ω')).eigenvalues i) ∂P n =
      centred β (n + 1) p (G n ω) := by
  rw [centred, ← (hG n).integral_comp (hasTemperateGrowth_re_trace_aeval_gaussianEnsemble
    p).1.continuous.aestronglyMeasurable]
  simp only [Function.comp_apply, trace_aeval_gaussianEnsemble, Complex.ofReal_re]

/-- The central limit theorem for a single polynomial, with a common bound `d` for the degrees that
enter. -/
private theorem tendstoInDistribution_sum_eval_eigenvalues [∀ n, IsProbabilityMeasure (P n)]
    (hβ : β = 1 ∨ β = 2)
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) (p : ℝ[X]) {d : ℕ}
    (hd : p.natDegree ≤ d) :
    TendstoInDistribution (fun n ω ↦ centred β (n + 1) p (G n ω)) atTop id P
      (gaussianReal 0 (Real.toNNReal
        ((2 * β : ℝ)⁻¹ * ∑ k ∈ Icc 1 d, (k : ℝ) * cosCoeff p k ^ 2))) := by
  have h := tendstoInDistribution_centred hβ p hd
  have hl (n : ℕ) := (hasLaw_map (h.forall_aemeasurable n)).fun_comp (hG n)
  exact h.congr_map (fun n ↦ (hl n).aemeasurable) aemeasurable_id
    (.of_forall fun n ↦ (hl n).map_eq.symm) rfl

/-- **The central limit theorem for polynomial linear statistics** of the Gaussian orthogonal and
unitary ensembles. Let `β ∈ {1, 2}` and let `f` be a real polynomial, and write
`f(2 cos θ) = a₀ + ∑ aₖ cos kθ` with `aₖ = (2 / π) ∫₀^π f(2 cos θ) cos kθ dθ`. If `Hₙ` is the matrix
of the Gaussian ensemble of dimension `n + 1`, with entries of variance of order `(n + 1)⁻¹`, then
`tr f(Hₙ) - E tr f(Hₙ)` converges in distribution, without any normalization, to the centred normal
law with variance `(2β)⁻¹ ∑ k aₖ²`. -/
theorem gaussianEnsemble_linear_statistic_clt (β : ℕ) (hβ : β = 1 ∨ β = 2) (f : ℝ[X])
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (G : ∀ n : ℕ, Ω n → Fin (n + 1) × Fin (n + 1) → ℝ)
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) :
    TendstoInDistribution
      (fun n ω ↦ ∑ i, f.eval ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i) -
        ∫ ω', ∑ i, f.eval ((isHermitian_gaussianEnsemble β (n + 1) (G n ω')).eigenvalues i) ∂P n)
      atTop id P
      (gaussianReal 0 (Real.toNNReal ((2 * β : ℝ)⁻¹ * ∑ k ∈ Icc 1 f.natDegree,
        (k : ℝ) * ((2 / Real.pi) *
          ∫ θ in (0 : ℝ)..Real.pi, f.eval (2 * Real.cos θ) * Real.cos (k * θ)) ^ 2))) := by
  have hcoeff : ∑ k ∈ Icc 1 f.natDegree, (k : ℝ) * ((2 / Real.pi) *
      ∫ θ in (0 : ℝ)..Real.pi, f.eval (2 * Real.cos θ) * Real.cos (k * θ)) ^ 2 =
        ∑ k ∈ Icc 1 f.natDegree, (k : ℝ) * cosCoeff f k ^ 2 := by
    refine sum_congr rfl fun k hk ↦ ?_
    rw [cosCoeff, chebyshevCoeff_of_ne_zero _ (by grind)]
    simp only [smul_eq_mul, mul_comm (Real.cos (k * _))]
  simp only [sum_eval_eigenvalues_sub_integral_eq hG, hcoeff]
  exact tendstoInDistribution_sum_eval_eigenvalues hβ hG f le_rfl

section Joint

/-- The matrix `(2β)⁻¹ ∑ k aₖ(i) aₖ(j)`, with `aₖ(i)` the coefficient of `cos kθ` in
`f i (2 cos θ)`, is positive semidefinite. It is the limiting covariance matrix in
`TauCeti.Probability.gaussianEnsemble_linear_statistic_joint_clt`. -/
theorem posSemidef_sum_chebyshevCoeff_mul_chebyshevCoeff {ι : Type*} (β : ℕ) (f : ι → ℝ[X])
    (d : ℕ) :
    (Matrix.of fun i j ↦ (2 * β : ℝ)⁻¹ * ∑ k ∈ Icc 1 d,
      (k : ℝ) * (chebyshevCoeff (fun x ↦ (f i).eval (2 * x)) k *
        chebyshevCoeff (fun x ↦ (f j).eval (2 * x)) k)).PosSemidef := by
  have hβ : 0 ≤ (2 * β : ℝ)⁻¹ := by positivity
  have h := (posSemidef_sum (Icc 1 d) fun k _ ↦ (posSemidef_vecMulVec_self_star
    fun i ↦ cosCoeff (f i) k).smul (Nat.cast_nonneg (α := ℝ) k)).smul hβ
  convert h using 1
  ext i j
  simp [Matrix.sum_apply, vecMulVec_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic form at `t` of the limiting covariance matrix of
`TauCeti.Probability.gaussianEnsemble_linear_statistic_joint_clt` is the limiting variance
`(2β)⁻¹ ∑ k aₖ²` for the single polynomial `∑ t i f i`. -/
theorem inner_toEuclideanLin_sum_chebyshevCoeff_mul_chebyshevCoeff (β : ℕ) (f : ι → ℝ[X]) (d : ℕ)
    (t : EuclideanSpace ℝ ι) :
    ⟪t, (Matrix.of fun i j ↦ (2 * β : ℝ)⁻¹ * ∑ k ∈ Icc 1 d,
      (k : ℝ) * (chebyshevCoeff (fun x ↦ (f i).eval (2 * x)) k *
        chebyshevCoeff (fun x ↦ (f j).eval (2 * x)) k)).toEuclideanLin t⟫ =
      (2 * β : ℝ)⁻¹ * ∑ k ∈ Icc 1 d,
        (k : ℝ) * chebyshevCoeff (fun x ↦ (∑ i, t i • f i).eval (2 * x)) k ^ 2 := by
  simp only [chebyshevCoeff_eval_two_mul_sum_smul, PiLp.inner_apply, toLpLin_apply, mulVec,
    dotProduct, of_apply, RCLike.inner_apply, conj_trivial, sq, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm' (t' := univ) (s' := fun _ ↦ Icc 1 d) (by simp)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  ring

/-- **The joint central limit theorem for polynomial linear statistics** of the Gaussian orthogonal
and unitary ensembles. Let `β ∈ {1, 2}`, let `f i` be finitely many real polynomials of degree at
most `d`, and write `f i (2 cos θ) = a₀(i) + ∑ aₖ(i) cos kθ`; the coefficient `aₖ(i)` is the
Chebyshev coefficient of index `k` of the function `x ↦ f i (2 x)`. If `Hₙ` is the matrix of the
Gaussian ensemble of dimension `n + 1`, the vector of the centred statistics
`tr f i (Hₙ) - E tr f i (Hₙ)` converges in distribution to the centred normal law with covariance
matrix `(2β)⁻¹ ∑ k aₖ(i) aₖ(j)`. -/
theorem gaussianEnsemble_linear_statistic_joint_clt (β : ℕ) (hβ : β = 1 ∨ β = 2) (f : ι → ℝ[X])
    {d : ℕ} (hd : ∀ i, (f i).natDegree ≤ d) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (G : ∀ n : ℕ, Ω n → Fin (n + 1) × Fin (n + 1) → ℝ)
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) :
    TendstoInDistribution
      (fun n ω ↦ WithLp.toLp 2 fun i ↦
        ∑ j, (f i).eval ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues j) -
          ∫ ω', ∑ j, (f i).eval
            ((isHermitian_gaussianEnsemble β (n + 1) (G n ω')).eigenvalues j) ∂P n)
      atTop id P
      (multivariateGaussian 0 (Matrix.of fun i j ↦ (2 * β : ℝ)⁻¹ * ∑ k ∈ Icc 1 d,
        (k : ℝ) * (chebyshevCoeff (fun x ↦ (f i).eval (2 * x)) k *
          chebyshevCoeff (fun x ↦ (f j).eval (2 * x)) k))) := by
  simp only [sum_eval_eigenvalues_sub_integral_eq hG]
  refine tendstoInDistribution_iff_tendstoInDistribution_inner_dep.2 fun t ↦ ?_
  have hp : (∑ i, t i • f i).natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_smul_le _ _).trans (hd i)
  have hlim := (HasLaw.id (μ := multivariateGaussian 0 (Matrix.of fun i j ↦ (2 * β : ℝ)⁻¹ *
    ∑ k ∈ Icc 1 d, (k : ℝ) * (cosCoeff (f i) k * cosCoeff (f j) k))))
      |>.inner_multivariateGaussian_toEuclideanLin
        (posSemidef_sum_chebyshevCoeff_mul_chebyshevCoeff β f d) t
  rw [inner_zero_right, inner_toEuclideanLin_sum_chebyshevCoeff_mul_chebyshevCoeff] at hlim
  have h := tendstoInDistribution_sum_eval_eigenvalues hβ hG _ hp
  have hX (n : ℕ) (ω : Ω n) : ⟪WithLp.toLp 2 fun i ↦ centred β (n + 1) (f i) (G n ω), t⟫ =
      centred β (n + 1) (∑ i, t i • f i) (G n ω) := by
    have hlin := centred_C_add_sum_smul (β := β) univ 0 f t (G n ω)
    rw [map_zero, zero_add] at hlin
    simp [hlin, PiLp.inner_apply]
  simp only [hX]
  refine h.congr_map h.forall_aemeasurable (by fun_prop) (.of_forall fun n ↦ rfl) ?_
  simpa only [real_inner_comm t, Measure.map_id] using hlim.map_eq.symm

/-- **The Chebyshev polynomials diagonalize the fluctuations of the Gaussian ensembles.** For
`β ∈ {1, 2}` and distinct indices `m i`, the centred statistics `tr Cₘ(Hₙ) - E tr Cₘ(Hₙ)`, for
`m = m i`, of the rescaled Chebyshev polynomials `Cₘ(2 cos θ) = 2 cos mθ` converge jointly in
distribution to independent centred normal variables with variances `2 m / β`. -/
theorem tendstoInDistribution_sum_eval_chebyshevC_eigenvalues (β : ℕ) (hβ : β = 1 ∨ β = 2)
    {m : ι → ℕ} (hm : Function.Injective m) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (G : ∀ n : ℕ, Ω n → Fin (n + 1) × Fin (n + 1) → ℝ)
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) :
    TendstoInDistribution
      (fun n ω ↦ WithLp.toLp 2 fun i ↦
        ∑ j, (Chebyshev.C ℝ (m i)).eval
            ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues j) -
          ∫ ω', ∑ j, (Chebyshev.C ℝ (m i)).eval
            ((isHermitian_gaussianEnsemble β (n + 1) (G n ω')).eigenvalues j) ∂P n)
      atTop id P (multivariateGaussian 0 (diagonal fun i ↦ (2 * m i / β : ℝ))) := by
  have hdeg (i : ι) : (Chebyshev.C ℝ (m i)).natDegree ≤ univ.sup m := by
    rw [← dickson_one_one_eq_chebyshev_C]
    exact (natDegree_dickson_le 1 1 (m i)).trans (le_sup (mem_univ i))
  convert gaussianEnsemble_linear_statistic_joint_clt β hβ (fun i ↦ Chebyshev.C ℝ (m i)) hdeg P G hG
    using 2
  ext i j
  simp only [chebyshevCoeff_eval_two_mul_chebyshevC, of_apply, diagonal_apply]
  rw [sum_eq_single (m i) (fun k _ hk ↦ by simp [hk]) fun hi ↦ ?_]
  · rw [ite_eq_left rfl]
    simp only [hm.eq_iff]
    split_ifs <;> ring
  · have hle := le_sup (f := m) (mem_univ i)
    have h0 : m i = 0 := by grind
    simp [h0]

end Joint

end TauCeti.Probability
