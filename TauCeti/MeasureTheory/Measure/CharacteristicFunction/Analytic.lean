/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Probability.Moments.ComplexMGF
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.Complex.Taylor.CauchyEstimate
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Moments
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Characteristic functions with a holomorphic extension

Let `μ` be a finite measure on `ℝ` whose characteristic function agrees on the interval `(-R, R)`
with a function `f` holomorphic on the disc `‖z‖ < R`. This file shows that `μ` then has
exponential moments `∫ e^{a|x|} dμ < ∞` of every order `a < R`, and that `f` is the function
`z ↦ ∫ e^{i z x} dμ` on the whole disc.

The proof follows Bryc. The characteristic function is smooth near `0`, so `μ` has moments of
every order (`ContDiffAt.memLp_id_of_charFun`), and the `n`-th derivative of `f` at `0` is
`iⁿ ∫ xⁿ dμ` (`TauCeti.iteratedDeriv_eq_integral_pow_of_charFun_eqOn`). For `a < A < R`, the
Cauchy estimates on the circle of radius `A` bound the even moments by
`∫ x²ᵏ dμ ≤ (2k)! M / A²ᵏ`, where `M` bounds `‖f‖` on that circle. Integrating the series
`cosh (a x) = ∑ (a x)²ᵏ / (2k)!` termwise gives `∫ cosh (a x) dμ ≤ M ∑ (a / A)²ᵏ < ∞`, and
`e^{a|x|} ≤ 2 cosh (a x)`. The exponential moments make `z ↦ ∫ e^{i z x} dμ`, a complex moment
generating function, holomorphic on the strip `|Im z| < R`; it agrees with `f` on the real
segment, hence on the disc by the identity theorem.

## Main statements

* `TauCeti.memLp_id_of_charFun_eqOn`: `μ` has moments of every order.
* `TauCeti.iteratedDeriv_eq_integral_pow_of_charFun_eqOn`: the derivatives of `f` at `0` are
  `iⁿ` times the moments of `μ`.
* `TauCeti.integrable_exp_mul_abs_of_charFun_eqOn`: `e^{a|x|}` is `μ`-integrable for every
  `a < R`.
* `TauCeti.eq_integral_cexp_of_charFun_eqOn`: `f z = ∫ e^{i z x} dμ` for `‖z‖ < R`.

## References

* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics 100, Springer, 1995; revised online version of 29 October 2008 from the author's
  page (homepages.uc.edu/~brycwz), Thm 2.3.5 and Cor 2.3.6, p. 28.
-/

public section

open MeasureTheory ProbabilityTheory Filter Complex Metric Set
open scoped ENNReal Topology Nat

namespace TauCeti

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ} {f : ℂ → ℂ}

omit [IsFiniteMeasure μ] in
/-- Near `0`, the characteristic function agrees with the restriction of `f` to the real line. -/
private theorem charFun_eventuallyEq_of_charFun_eqOn
    (hφ : ∀ t : ℝ, |t| < R → charFun μ t = f t) (hR : 0 < R) :
    charFun μ =ᶠ[𝓝 0] fun t : ℝ ↦ f t := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with t ht
  exact hφ t (by simpa using ht)

/-- If the characteristic function of a finite measure `μ` on `ℝ` agrees on `(-R, R)` with a
function holomorphic on the disc of radius `R > 0`, then `μ` has moments of every order. -/
theorem memLp_id_of_charFun_eqOn (hφ : ∀ t : ℝ, |t| < R → charFun μ t = f t)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hR : 0 < R) (n : ℕ) :
    MemLp id n μ := by
  -- The characteristic function is smooth at `0`, so `μ` has every even moment.
  have hsmooth (m : ℕ) : ContDiffAt ℝ m (charFun μ) 0 := by
    have hf' : ContDiffAt ℝ m f ((0 : ℝ) : ℂ) := by
      rw [ofReal_zero]
      exact ((hf.contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds 0 hR)).restrict_scalars ℝ
    exact (hf'.comp 0 ofRealCLM.contDiff.contDiffAt).congr_of_eventuallyEq
      (charFun_eventuallyEq_of_charFun_eqOn hφ hR)
  exact ((hsmooth (2 * n)).memLp_id_of_charFun).mono_exponent (by norm_cast; omega)

/-- If the characteristic function of a finite measure `μ` on `ℝ` agrees on `(-R, R)` with a
function `f` holomorphic on the disc of radius `R > 0`, then the `n`-th derivative of `f` at `0`
is `iⁿ ∫ xⁿ dμ`. -/
theorem iteratedDeriv_eq_integral_pow_of_charFun_eqOn
    (hφ : ∀ t : ℝ, |t| < R → charFun μ t = f t) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hR : 0 < R) (n : ℕ) :
    iteratedDeriv n f 0 = I ^ n * ∫ x, x ^ n ∂μ := by
  rw [← iteratedDeriv_charFun_zero (memLp_id_of_charFun_eqOn hφ hf hR n),
    (charFun_eventuallyEq_of_charFun_eqOn hφ hR).iteratedDeriv_eq,
    hf.iteratedDeriv_comp_ofReal isOpen_ball n (by simpa using hR), ofReal_zero]

/-- **Exponential moments from an analytic characteristic function.** If the characteristic
function of a finite measure `μ` on `ℝ` agrees on `(-R, R)` with a function holomorphic on the
disc of radius `R`, then `e^{a|x|}` is `μ`-integrable for every `a < R`. -/
theorem integrable_exp_mul_abs_of_charFun_eqOn (hφ : ∀ t : ℝ, |t| < R → charFun μ t = f t)
    (hf : DifferentiableOn ℂ f (ball 0 R)) {a : ℝ} (haR : a < R) :
    Integrable (fun x ↦ Real.exp (a * |x|)) μ := by
  rcases lt_or_ge a 0 with ha | ha
  · -- A negative rate is integrable for the statistic `|x| ≥ 0`.
    exact integrable_exp_mul_of_ge a 0 ha.le (by fun_prop) (ae_of_all _ fun x ↦ abs_nonneg x)
  -- Cauchy estimates on the circle of radius `A ∈ (a, R)` bound the even moments.
  obtain ⟨A, haA, hAR⟩ := exists_between haR
  have hA : 0 < A := ha.trans_lt haA
  have hR : 0 < R := hA.trans hAR
  obtain ⟨M, hM⟩ := hf.exists_norm_iteratedDeriv_div_factorial_le hA hAR
  have hmom (k : ℕ) :
      ∫⁻ x, ENNReal.ofReal (x ^ (2 * k)) ∂μ ≤ ENNReal.ofReal ((2 * k)! * (M / A ^ (2 * k))) := by
    have hint : Integrable (fun x : ℝ ↦ x ^ (2 * k)) μ := by
      simpa [Real.norm_eq_abs, (even_two_mul k).pow_abs] using
        (memLp_id_of_charFun_eqOn hφ hf hR (2 * k)).integrable_norm_pow'
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ (even_two_mul k).pow_nonneg x)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hM (2 * k)
    simp only [iteratedDeriv_eq_integral_pow_of_charFun_eqOn hφ hf hR, norm_mul, norm_pow,
      norm_I, one_pow, one_mul, norm_real] at h
    rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ (even_two_mul k).pow_nonneg x),
      div_le_iff₀ (by positivity)] at h
    linarith
  -- Summing the `cosh` series termwise against these bounds gives a convergent geometric series.
  have hr : (a / A) ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_div, abs_of_nonneg ha, abs_of_pos hA, div_lt_one hA]
    exact haA
  have hM0 : 0 ≤ M := by
    have h0 := hM 0
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero] at h0
    exact (norm_nonneg _).trans h0
  have hsum : Summable fun k : ℕ ↦ M * ((a / A) ^ 2) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hr).mul_left M
  refine integrable_exp_mul_abs_of_lintegral_cosh_ne_top
    (ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' k : ℕ, M * ((a / A) ^ 2) ^ k))
      ENNReal.ofReal_ne_top ?_)
  rw [lintegral_ofReal_cosh_mul_eq_tsum,
    ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]
  refine tsum_le_tsum fun k ↦ ?_
  refine (mul_le_mul_right (hmom k) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← pow_mul, div_pow]
  field_simp

/-- **The holomorphic extension of a characteristic function.** If the characteristic function
of a finite measure `μ` on `ℝ` agrees on `(-R, R)` with a function `f` holomorphic on the disc of
radius `R`, then `f z = ∫ e^{i z x} dμ` on that disc. -/
theorem eq_integral_cexp_of_charFun_eqOn (hφ : ∀ t : ℝ, |t| < R → charFun μ t = f t)
    (hf : DifferentiableOn ℂ f (ball 0 R)) {z : ℂ} (hz : ‖z‖ < R) :
    f z = ∫ x, cexp (I * z * x) ∂μ := by
  have hR : 0 < R := (norm_nonneg z).trans_lt hz
  -- The extension `w ↦ ∫ e^{i w x} dμ` is a complex moment generating function, analytic on the
  -- strip `|Im w| < R` by the exponential moments.
  have hstrip : MapsTo (fun w ↦ w * I) (ball 0 R)
      {w | w.re ∈ interior (integrableExpSet id μ)} := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    obtain ⟨s, hws, hsR⟩ := exists_between hw
    have hs : Integrable (fun x ↦ Real.exp (s * |x|)) μ :=
      integrable_exp_mul_abs_of_charFun_eqOn hφ hf hsR
    -- Every rate `c ∈ (-s, s)` is integrable, since `c x ≤ |c| |x| ≤ s |x|`.
    have hint : Ioo (-s) s ⊆ integrableExpSet id μ := fun c hc ↦
      hs.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, id]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_lt.2 hc).le (abs_nonneg x))
    refine isOpen_Ioo.subset_interior_iff.2 hint ?_
    have him := abs_lt.1 ((abs_im_le_norm w).trans_lt hws)
    rw [mem_ofPred_eq, mul_I_re]
    exact ⟨neg_lt_neg him.2, neg_lt.1 him.1⟩
  have hg : AnalyticOnNhd ℂ (fun w ↦ complexMGF id μ (w * I)) (ball 0 R) :=
    analyticOnNhd_complexMGF.comp (analyticOnNhd_id.mul analyticOnNhd_const) hstrip
  -- The two functions agree on the real segment, hence on the disc.
  have hreal : ∀ᶠ t : ℝ in 𝓝[≠] 0, f t = complexMGF id μ (t * I) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hR)] with t ht
    rw [complexMGF_id_mul_I, hφ t (by simpa using ht)]
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f w = complexMGF id μ (w * I) := by
    have htend : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
      simpa using continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        (x := (0 : ℝ)) (fun _ ↦ by simp_all)
    exact htend.frequently hreal.frequently
  have heq := (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq hg
    (convex_ball 0 R).isPreconnected (mem_ball_self hR) hfreq
  rw [heq (mem_ball_zero_iff.2 hz)]
  simp only [complexMGF, id]
  congr 1 with x
  ring_nf

end TauCeti
