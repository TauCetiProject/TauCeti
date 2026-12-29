/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.PDE.HopfLax.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Concentration.Poincare.LogSobolev

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.PDE.HopfLax.Integrable
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# The Otto–Villani theorem

Let `μ` be a probability measure on a finite-dimensional real normed space `E` satisfying the
logarithmic Sobolev inequality `Ent_μ(f²) ≤ 2 C ∫ ‖∇f‖² dμ` with `C > 0`
(`MeasureTheory.Measure.LogSobolevInequality`). Then `μ` satisfies the quadratic transport
inequality

`W₂(ν, μ)² ≤ 2 C KL(ν ‖ μ)` for every probability measure `ν`.

This is the theorem of Otto and Villani, proved here by the Hamilton–Jacobi argument of Bobkov,
Gentil and Ledoux. For a bounded continuous `g` let
`Q_t g x = inf_y (g y + ‖x - y‖² / t)` be its Hopf–Lax evolution for the Lagrangian `‖·‖ ^ 2`
(`TauCeti.hopfLax`), a subsolution of `∂ₜ u + ‖∇u‖² / 4 = 0`. The logarithmic Sobolev inequality
for `exp (t Q_t g / (2 C))` says that `t ↦ (1 / t) log ∫ exp (t Q_t g / (2 C)) dμ` is nonincreasing.
Comparing time `2 C` with the limit `t → 0` gives the exponential bound
`log ∫ exp (Q_{2C} g) dμ ≤ ∫ g dμ`, which is dual to the transport inequality by Kantorovich duality
and the Donsker–Varadhan inequality.

The function `Q_t g` is in general not differentiable, and `μ` may charge the set where it is not.
The logarithmic Sobolev inequality is therefore applied to the mollifications of `Q_t g` in space
and time, which are smooth subsolutions of the same equation. For this reason `μ` need not be
absolutely continuous.

## Main results

* `MeasureTheory.Measure.LogSobolevInequality.antitoneOn_log_integral_exp_hopfLax_div`: the
  function `t ↦ (1 / t) log ∫ exp (t Q_t g / (2 C)) dμ` is nonincreasing on `t > 0`.
* `MeasureTheory.Measure.LogSobolevInequality.log_integral_exp_hopfLax_le`: the dual form
  `log ∫ exp (Q_{2C} g) dμ ≤ ∫ g dμ` of the transport inequality.
* `MeasureTheory.Measure.LogSobolevInequality.wassersteinEDist_sq_le_klDiv`: the Otto–Villani
  theorem.

## References

* F. Otto and C. Villani, *Generalization of an inequality by Talagrand and links with the
  logarithmic Sobolev inequality*, J. Funct. Anal. 173 (2000), 361–400.
* S. G. Bobkov, I. Gentil and M. Ledoux, *Hypercontractivity of Hamilton–Jacobi equations*,
  J. Math. Pures Appl. 80 (2001), 669–696.
* N. Gozlan and C. Léonard, *Transport inequalities. A survey*, arXiv:1003.3852v1, Theorem 8.12.
-/

public section

open ContinuousLinearMap Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped BoundedContinuousFunction ContDiff Convolution ENNReal Topology

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The convex conjugate of `‖·‖ ^ 2` is `‖·‖ ^ 2 / 4`, as a bound: an affine function below
`‖·‖ ^ 2` with slope `D` has constant term at most `-‖D‖ ^ 2 / 4`. -/
private theorem add_sq_opNorm_div_four_nonpos {D : E →L[ℝ] ℝ} {a : ℝ}
    (h : ∀ w, a + D w ≤ ‖w‖ ^ 2) : a + ‖D‖ ^ 2 / 4 ≤ 0 := by
  have ha : a ≤ 0 := by simpa using h 0
  have hD : ‖D‖ ≤ 2 * √(-a) := by
    refine D.opNorm_le_bound (by positivity) fun w ↦ ?_
    have hdisc := discrim_le_zero (a := ‖w‖ ^ 2) (b := -D w) (c := -a) fun r ↦ by
      have := h (r • w)
      rw [map_smul, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at this
      linarith
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (neg_nonneg.2 ha)]
    rw [discrim] at hdisc
    linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg D) hD 2
  rw [mul_pow, sq_sqrt (neg_nonneg.2 ha)] at hsq
  linarith

section Smooth

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {U : ℝ × E → ℝ} {M M' : ℝ}

omit [NormedSpace ℝ E] in
/-- The exponential of a multiple of a time slice of a bounded continuous function is integrable. -/
private theorem integrable_exp_mul_slice [IsFiniteMeasure μ]
    (hU : Continuous U) (hUM : ∀ q, |U q| ≤ M) (r t : ℝ) :
    Integrable (fun x ↦ exp (r * U (t, x))) μ :=
  integrable_exp_mul_of_mem_Icc (by fun_prop : Continuous _).aemeasurable
    (.of_forall fun x ↦ abs_le.1 (hUM (t, x)))

/-- Differentiation in time of the exponential integral `∫ exp (c t U (t, x)) dμ` of a bounded
smooth function `U` with bounded derivative, with the integrability of the derivative. -/
private theorem hasDerivAt_integral_exp_mul [IsFiniteMeasure μ]
    (hU : ContDiff ℝ ∞ U) (hUM : ∀ q, |U q| ≤ M) (hDU : ∀ q, ‖fderiv ℝ U q‖ ≤ M') (c t : ℝ) :
    Integrable (fun x ↦ exp (c * t * U (t, x)) *
      (c * U (t, x) + c * t * fderiv ℝ U (t, x) (1, 0))) μ ∧
    HasDerivAt (fun s ↦ ∫ x, exp (c * s * U (s, x)) ∂μ)
      (∫ x, exp (c * t * U (t, x)) * (c * U (t, x) + c * t * fderiv ℝ U (t, x) (1, 0)) ∂μ) t := by
  have hUc : Continuous U := hU.continuous
  have hDUc : Continuous (fderiv ℝ U) := hU.continuous_fderiv (by simp)
  set A := |c| * (|t| + 1)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun s x ↦ exp (c * s * U (s, x)) *
      (c * U (s, x) + c * s * fderiv ℝ U (s, x) (1, 0)))
    (bound := fun _ ↦ exp (A * M) * (|c| * M + A * M')) (Metric.ball_mem_nhds t one_pos)
    (.of_forall fun s ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (integrable_exp_mul_slice hUc hUM _ t)
    (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun x s hs ↦ ?_)
    (integrable_const _) (.of_forall fun x s _ ↦ ?_)
  · have hs' : |c * s| ≤ A := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
      rw [Metric.mem_ball, Real.dist_eq] at hs
      linarith [abs_sub_abs_le_abs_sub s t]
    have hD : |fderiv ℝ U (s, x) (1, 0)| ≤ M' :=
      ((fderiv ℝ U (s, x)).le_opNorm _).trans (by simpa [Prod.norm_def] using hDU (s, x))
    rw [norm_mul, norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    refine mul_le_mul (exp_le_exp.2 ?_) ?_ (abs_nonneg _) (exp_pos _).le
    · refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hs' (hUM _) (abs_nonneg _) (by positivity)
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        gcongr
        exact hUM _
      · rw [abs_mul]
        exact mul_le_mul hs' hD (abs_nonneg _) (by positivity)
  · have h1 : HasDerivAt (fun r : ℝ ↦ U (r, x)) (fderiv ℝ U (s, x) (1, 0)) s :=
      ((hU.differentiable (by simp) (s, x)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s x)))
    simpa using ((((hasDerivAt_id s).const_mul c).mul h1).exp)

/-- The logarithmic Sobolev inequality for `exp (t U (t, ·) / (2 C))`, where `U` is a subsolution of
`∂ₜ U + ‖∇U‖² / 4 = 0` at time `t`. The integral on the left is the derivative at `t` of the
integral `F` on the right, so this is the differential inequality `t F' ≤ F log F`. -/
private theorem LogSobolevInequality.mul_integral_le_mul_log [IsFiniteMeasure μ] {C : ℝ}
    (h : LogSobolevInequality μ C) (hC : 0 < C) (hU : ContDiff ℝ ∞ U) (hUM : ∀ q, |U q| ≤ M)
    (hDU : ∀ q, ‖fderiv ℝ U q‖ ≤ M') {t : ℝ}
    (hsub : ∀ x w, fderiv ℝ U (t, x) (1, w) ≤ ‖w‖ ^ 2) :
    t * ∫ x, exp ((2 * C)⁻¹ * t * U (t, x)) *
        ((2 * C)⁻¹ * U (t, x) + (2 * C)⁻¹ * t * fderiv ℝ U (t, x) (1, 0)) ∂μ ≤
      (∫ x, exp ((2 * C)⁻¹ * t * U (t, x)) ∂μ) * log (∫ x, exp ((2 * C)⁻¹ * t * U (t, x)) ∂μ) := by
  have hF' := (hasDerivAt_integral_exp_mul (μ := μ) hU hUM hDU (2 * C)⁻¹ t).1
  have hexp := integrable_exp_mul_slice (μ := μ) hU.continuous hUM ((2 * C)⁻¹ * t) t
  set c := (2 * C)⁻¹ with hc
  set F := ∫ x, exp (c * t * U (t, x)) ∂μ
  set F' := ∫ x, exp (c * t * U (t, x)) * (c * U (t, x) + c * t * fderiv ℝ U (t, x) (1, 0)) ∂μ
  set G : E → ℝ := fun x ↦ c * t * U (t, x)
  set D : E → E →L[ℝ] ℝ := fun x ↦ (fderiv ℝ U (t, x)).comp (.inr ℝ ℝ E)
  have hG : ContDiff ℝ ∞ G := contDiff_const.mul (hU.comp (contDiff_prodMk_right t))
  have hdG (x : E) : fderiv ℝ G x = (c * t) • D x :=
    (((hU.differentiable (by simp) (t, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)).const_mul (c * t)).fderiv
  have hDM (x : E) : ‖D x‖ ≤ M' :=
    ((fderiv ℝ U (t, x)).opNorm_comp_le _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (norm_inr_le_one ℝ ℝ E)).trans (hDU _))
  have hGexp : Integrable (fun x ↦ G x * exp (G x)) μ :=
    hexp.bdd_mul hG.continuous.aestronglyMeasurable (c := |c * t| * M)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hUM _) (abs_nonneg _))
  have hdGexp : Integrable (fun x ↦ ‖fderiv ℝ G x‖ ^ 2 * exp (G x)) μ :=
    hexp.bdd_mul ((hG.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable
      (c := (|c * t| * M') ^ 2) (.of_forall fun x ↦ by
        rw [norm_pow, norm_norm, hdG, norm_smul, Real.norm_eq_abs]
        gcongr
        exact hDM x)
  have hLSI := h.entropy_exp_le hG hexp hGexp hdGexp
  simp only [entropy_def, log_exp, mul_comm (exp _) (G _)] at hLSI
  -- Pointwise, the subsolution inequality bounds `t` times the integrand on the left.
  have hpt (x : E) : t * (exp (c * t * U (t, x)) *
      (c * U (t, x) + c * t * fderiv ℝ U (t, x) (1, 0))) ≤
        G x * exp (G x) - C / 2 * (‖fderiv ℝ G x‖ ^ 2 * exp (G x)) := by
    have hD := add_sq_opNorm_div_four_nonpos (D := D x) (a := fderiv ℝ U (t, x) (1, 0)) fun w ↦ by
      have := hsub x w
      rwa [show ((1 : ℝ), w) = (1, 0) + (0, w) by simp, map_add] at this
    have hcC : C / 2 * c ^ 2 = c / 4 := by
      rw [hc]
      field_simp
      norm_num
    have hc0 : 0 ≤ c * t ^ 2 * exp (G x) := by positivity
    have := mul_le_mul_of_nonneg_left (le_neg_iff_add_nonpos_right.2 hD) hc0
    rw [hdG, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linear_combination this + t ^ 2 * ‖D x‖ ^ 2 * exp (G x) * hcC
  calc t * F' ≤ ∫ x, (G x * exp (G x) - C / 2 * (‖fderiv ℝ G x‖ ^ 2 * exp (G x))) ∂μ :=
        (integral_const_mul t _).symm.trans_le <|
          integral_mono (hF'.const_mul t) (hGexp.sub (hdGexp.const_mul _)) hpt
    _ = ∫ x, G x * exp (G x) ∂μ - C / 2 * ∫ x, ‖fderiv ℝ G x‖ ^ 2 * exp (G x) ∂μ := by
        rw [integral_sub hGexp (hdGexp.const_mul _), integral_const_mul]
    _ ≤ F * log F := by linarith

/-- The monotonicity behind the Otto–Villani theorem for a smooth subsolution: if `U` is a bounded
smooth subsolution of `∂ₜ U + ‖∇U‖² / 4 = 0` with bounded derivative, then
`t ↦ (1 / t) log ∫ exp (t U (t, x) / (2 C)) dμ` is nonincreasing. -/
private theorem LogSobolevInequality.antitoneOn_log_integral_exp_div_of_fderiv_le
    [IsProbabilityMeasure μ] {C : ℝ} (h : LogSobolevInequality μ C) (hC : 0 < C)
    (hU : ContDiff ℝ ∞ U) (hUM : ∀ q, |U q| ≤ M) (hDU : ∀ q, ‖fderiv ℝ U q‖ ≤ M')
    {a b : ℝ} (ha : 0 < a) (hsub : ∀ t ∈ Ioo a b, ∀ x w, fderiv ℝ U (t, x) (1, w) ≤ ‖w‖ ^ 2) :
    AntitoneOn (fun t ↦ log (∫ x, exp ((2 * C)⁻¹ * t * U (t, x)) ∂μ) / t) (Icc a b) := by
  set c := (2 * C)⁻¹
  set F : ℝ → ℝ := fun t ↦ ∫ x, exp (c * t * U (t, x)) ∂μ
  set F' : ℝ → ℝ := fun t ↦
    ∫ x, exp (c * t * U (t, x)) * (c * U (t, x) + c * t * fderiv ℝ U (t, x) (1, 0)) ∂μ
  have hF (t : ℝ) : 0 < F t :=
    integral_exp_pos (integrable_exp_mul_slice hU.continuous hUM (c * t) t)
  have hderiv {t : ℝ} (ht : t ≠ 0) :
      HasDerivAt (fun t ↦ log (F t) / t) ((F' t / F t * t - log (F t) * 1) / t ^ 2) t :=
    ((hasDerivAt_integral_exp_mul hU hUM hDU c t).2.log (hF t).ne').div (hasDerivAt_id t) ht
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht ↦ (hderiv (ha.trans_le ht.1).ne').continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv (ha.trans_le (interior_subset ht).1).ne').differentiableAt
      |>.differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hderiv (ha.trans ht.1).ne').deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  rw [mul_one, div_mul_eq_mul_div, sub_nonpos, div_le_iff₀ (hF t), mul_comm (F' t),
    mul_comm (log _)]
  exact h.mul_integral_le_mul_log hC hU hUM hDU (hsub t ht)

end Smooth

section HopfLax

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [IsProbabilityMeasure μ] {C : ℝ}

/-- The monotonicity behind the Otto–Villani theorem for a bounded continuous subsolution `u` in
difference form. No differentiability of `u` is assumed: the logarithmic Sobolev inequality is
applied to its space-time mollifications. -/
private theorem LogSobolevInequality.log_integral_exp_div_le_of_add_smul_le
    (h : LogSobolevInequality μ C) (hC : 0 < C) {u : ℝ × E → ℝ} {M : ℝ} (huc : Continuous u)
    (huM : ∀ q, ‖u q‖ ≤ M) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsub : ∀ q : ℝ × E, a / 2 < q.1 → ∀ δ > 0, ∀ w, u (q + δ • (1, w)) ≤ u q + δ * ‖w‖ ^ 2) :
    log (∫ x, exp ((2 * C)⁻¹ * b * u (b, x)) ∂μ) / b ≤
      log (∫ x, exp ((2 * C)⁻¹ * a * u (a, x)) ∂μ) / a := by
  -- Mollify `u` in space and time by normalized bumps of radius `a / 2 / (n + 2) < a / 2`.
  let m : Measure (ℝ × E) := Measure.addHaar
  have hloc : LocallyIntegrable u m := huc.locallyIntegrable
  let β (n : ℕ) : ContDiffBump (0 : ℝ × E) :=
    ⟨a / 2 / (n + 2) / 2, a / 2 / (n + 2), by positivity, half_lt_self (by positivity)⟩
  have hβ : Tendsto (fun n ↦ (β n).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hβs (n : ℕ) : (β n).rOut < a / 2 :=
    div_lt_self (half_pos ha) (by linarith [n.cast_nonneg (α := ℝ)])
  let U (n : ℕ) : ℝ × E → ℝ := (β n).normed m ⋆[lsmul ℝ ℝ, m] u
  have hU (n : ℕ) : ContDiff ℝ ∞ (U n) :=
    (β n).hasCompactSupport_normed.contDiff_convolution_left _ (β n).contDiff_normed hloc
  have hUM (n : ℕ) (q : ℝ × E) : |U n q| ≤ M :=
    norm_convolution_lsmul_le_of_forall_norm_le (β n).support_normed_eq.subset (β n).nonneg_normed
      (β n).integral_normed fun q _ ↦ huM q
  -- Each mollification is a smooth subsolution, so its exponential integrals are monotone.
  have hanti (n : ℕ) := h.antitoneOn_log_integral_exp_div_of_fderiv_le hC (hU n) (hUM n)
    ((β n).hasCompactSupport_normed.norm_fderiv_convolution_left_le (β n).contDiff_normed hloc huM)
    ha (b := b) fun r hr x w ↦ by
      refine (β n).hasCompactSupport_normed.fderiv_convolution_left_apply_le (β n).contDiff_normed
        (β n).nonneg_normed (β n).integral_normed hloc ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ) z hz
      rw [(β n).support_normed_eq, mem_ball_zero_iff] at hz
      have hz1 : z.1 < a / 2 :=
        ((le_abs_self _).trans (norm_fst_le z)).trans_lt (hz.trans (hβs n))
      exact hsub _ (by simpa using by linarith [hr.1]) δ hδ w
  -- Dominated convergence removes the mollification.
  have hlim {r : ℝ} (hr0 : 0 < r) :
      Tendsto (fun n ↦ log (∫ x, exp ((2 * C)⁻¹ * r * U n (r, x)) ∂μ) / r) atTop
        (𝓝 (log (∫ x, exp ((2 * C)⁻¹ * r * u (r, x)) ∂μ) / r)) := by
    have hint := integrable_exp_mul_slice (μ := μ) huc huM ((2 * C)⁻¹ * r) r
    refine (Tendsto.log ?_ (integral_exp_pos hint).ne').div_const r
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ exp ((2 * C)⁻¹ * r * M))
      (fun n ↦ (integrable_exp_mul_slice (hU n).continuous (hUM n) _ r).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [norm_of_nonneg (exp_pos _).le]
      gcongr
      exact (le_abs_self _).trans (hUM n _)
    · exact ((ContDiffBump.convolution_tendsto_right_of_continuous hβ huc (r, x)).const_mul _).rexp
  exact le_of_tendsto_of_tendsto' (hlim (ha.trans_le hab)) (hlim ha) fun n ↦
    hanti n (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

/-- **Monotonicity along the Hopf–Lax evolution.** Let `μ` satisfy the logarithmic Sobolev
inequality with constant `C > 0`, let `g` be bounded and continuous, and let
`Q_t g x = inf_y (g y + ‖x - y‖² / t)` be its Hopf–Lax evolution. Then
`t ↦ (1 / t) log ∫ exp (t Q_t g / (2 C)) dμ` is nonincreasing on `t > 0`. -/
theorem LogSobolevInequality.antitoneOn_log_integral_exp_hopfLax_div
    (h : LogSobolevInequality μ C) (hC : 0 < C) (g : E →ᵇ ℝ) :
    AntitoneOn (fun t ↦ log (∫ x, exp ((2 * C)⁻¹ * t * hopfLax (‖·‖ ^ (2 : ℝ)) g t x) ∂μ) / t)
      (Ioi 0) := by
  intro s (hs : 0 < s) t _ hst
  have hgM (x : E) : |g x| ≤ ‖g‖ := g.norm_coe_le_norm x
  have hgb : BddBelow (range g) := ⟨-‖g‖, forall_mem_range.2 fun x ↦ (abs_le.1 (hgM x)).1⟩
  -- Freezing the time below `s / 2` extends the evolution to a bounded continuous function `u`.
  set u : ℝ × E → ℝ := fun q ↦ hopfLax (‖·‖ ^ (2 : ℝ)) g (max q.1 (s / 2)) q.2
  have huc : Continuous u :=
    (continuousOn_hopfLax_norm_rpow one_le_two g.continuous hgb).comp_continuous
      (f := fun q : ℝ × E ↦ (max q.1 (s / 2), q.2)) (by fun_prop)
      fun q ↦ lt_max_of_lt_right (half_pos hs)
  have huM (q : ℝ × E) : ‖u q‖ ≤ ‖g‖ :=
    abs_hopfLax_norm_rpow_le two_ne_zero hgM (le_max_of_le_right (half_pos hs).le) _
  have hu {r : ℝ} (hr : s ≤ r) (x : E) : u (r, x) = hopfLax (‖·‖ ^ (2 : ℝ)) g r x := by
    simp only [u, max_eq_left (by linarith : s / 2 ≤ r)]
  have key := h.log_integral_exp_div_le_of_add_smul_le hC huc huM hs hst fun q hq δ hδ w ↦ by
    have := hopfLax_norm_rpow_add_add_smul_le (φ := g) one_le_two hgb
      ((half_pos hs).trans hq) hδ.le q.2 w
    simpa [u, max_eq_left hq.le, max_eq_left (by linarith : s / 2 ≤ q.1 + δ)] using this
  simpa only [hu hst, hu le_rfl] using key

/-- **The dual form of the Otto–Villani theorem.** If `μ` satisfies the logarithmic Sobolev
inequality with constant `C > 0` and `g` is bounded and continuous, then
`log ∫ exp (Q g) dμ ≤ ∫ g dμ`, where `Q g x = inf_y (g y + ‖x - y‖² / (2 C))` is the Hopf–Lax
evolution of `g` at time `2 C`. -/
theorem LogSobolevInequality.log_integral_exp_hopfLax_le
    (h : LogSobolevInequality μ C) (hC : 0 < C) (g : E →ᵇ ℝ) :
    log (∫ x, exp (hopfLax (‖·‖ ^ (2 : ℝ)) g (2 * C) x) ∂μ) ≤ ∫ x, g x ∂μ := by
  have h2C : 0 < 2 * C := by positivity
  have hgM (x : E) : |g x| ≤ ‖g‖ := g.norm_coe_le_norm x
  have hgb : BddBelow (range g) := ⟨-‖g‖, forall_mem_range.2 fun x ↦ (abs_le.1 (hgM x)).1⟩
  have hexpSet : integrableExpSet g μ = univ :=
    integrableExpSet_eq_univ_of_mem_Icc g.continuous.aemeasurable
      (.of_forall fun x ↦ abs_le.1 (hgM x))
  -- The slope of the cumulant generating function of `g` at `0` is the mean of `g`.
  have hcgf : HasDerivAt (cgf g μ) (∫ x, g x ∂μ) 0 := by
    have h0 : (0 : ℝ) ∈ interior (integrableExpSet g μ) := by simp [hexpSet]
    simpa [deriv_cgf_zero h0] using (analyticAt_cgf h0).differentiableAt.hasDerivAt
  have hslope : Tendsto (fun t ↦ cgf g μ ((2 * C)⁻¹ * t) / t) (𝓝[>] 0)
      (𝓝 ((2 * C)⁻¹ * ∫ x, g x ∂μ)) := by
    have hd : HasDerivAt (fun t ↦ cgf g μ ((2 * C)⁻¹ * t)) ((2 * C)⁻¹ * ∫ x, g x ∂μ) 0 := by
      have := HasDerivAt.comp (0 : ℝ) (h₂ := cgf g μ) (by simpa using hcgf)
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * C)⁻¹)
      simpa [mul_comm, Function.comp_def] using this
    simpa [div_eq_inv_mul] using hd.tendsto_slope_zero_right
  -- Compare time `2 C` with small times, at which `Q_t g ≤ g`.
  have key : log (∫ x, exp (hopfLax (‖·‖ ^ (2 : ℝ)) g (2 * C) x) ∂μ) / (2 * C) ≤
      (2 * C)⁻¹ * ∫ x, g x ∂μ := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT h2C] with t ht
    have hle := h.antitoneOn_log_integral_exp_hopfLax_div hC g (mem_Ioi.2 ht.1) (mem_Ioi.2 h2C)
      ht.2.le
    dsimp only at hle
    rw [inv_mul_cancel₀ h2C.ne'] at hle
    simp only [one_mul] at hle
    refine hle.trans (div_le_div_of_nonneg_right ?_ ht.1.le)
    have hc : 0 ≤ (2 * C)⁻¹ * t := mul_nonneg (inv_nonneg.2 h2C.le) ht.1.le
    have hQ := integrable_exp_mul_of_mem_Icc (t := (2 * C)⁻¹ * t)
      (integrable_hopfLax_norm_rpow two_pos hgM ht.1 μ).aemeasurable
      (.of_forall fun x ↦ abs_le.1 (abs_hopfLax_norm_rpow_le two_ne_zero hgM ht.1.le x))
    refine log_le_log (integral_exp_pos hQ) (integral_mono hQ ?_ fun x ↦ ?_)
    · exact hexpSet.symm.subset (mem_univ ((2 * C)⁻¹ * t))
    · dsimp only
      gcongr
      exact hopfLax_norm_rpow_le_self two_ne_zero hgb ht.1.le x
  rw [div_eq_inv_mul] at key
  exact le_of_mul_le_mul_left key (inv_pos.2 h2C)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
/-- The exponential of a multiple of a bounded continuous function is integrable. -/
private theorem integrable_exp_div_boundedContinuous (φ : E →ᵇ ℝ) (r : ℝ) :
    Integrable (fun y ↦ exp (φ y / r)) μ :=
  integrable_exp_of_ae_abs_le (φ.continuous.div_const r).aemeasurable (C := ‖φ‖ / |r|)
    (.of_forall fun y ↦ by
      rw [abs_div]
      gcongr
      exact φ.norm_coe_le_norm y)

/-- The dual form of the Otto–Villani theorem for a pair `(φ, ψ)` of bounded continuous potentials
feasible for the quadratic cost. -/
private theorem LogSobolevInequality.log_integral_exp_div_le_of_add_le
    (h : LogSobolevInequality μ C) (hC : 0 < C) (φ ψ : E →ᵇ ℝ)
    (hφψ : ∀ x y, ψ x + φ y ≤ ‖x - y‖ ^ (2 : ℝ)) :
    log (∫ y, exp (φ y / (2 * C)) ∂μ) ≤ -(∫ x, ψ x ∂μ) / (2 * C) := by
  have h2C : 0 < 2 * C := by positivity
  -- The Hopf–Lax evolution of `g = -ψ / (2 C)` at time `2 C` lies above `φ / (2 C)`.
  set g : E →ᵇ ℝ := -((2 * C)⁻¹ • ψ)
  have hg : ⇑g = fun x ↦ -ψ x / (2 * C) := by
    ext x
    simp [g, div_eq_inv_mul]
  have hφ (y : E) : φ y / (2 * C) ≤ hopfLax (‖·‖ ^ (2 : ℝ)) g (2 * C) y := by
    simpa only [hg, show (2 : ℝ) - 1 = 1 by norm_num, rpow_one] using
      le_hopfLax_norm_rpow_neg_div (φ := ψ) h2C hφψ y
  have hexp := integrable_exp_div_boundedContinuous (μ := μ) φ (2 * C)
  have hexpQ : Integrable (fun y ↦ exp (hopfLax (‖·‖ ^ (2 : ℝ)) g (2 * C) y)) μ :=
    integrable_exp_of_ae_abs_le
      (integrable_hopfLax_norm_rpow two_pos g.norm_coe_le_norm h2C μ).aemeasurable
      (.of_forall (abs_hopfLax_norm_rpow_le two_ne_zero g.norm_coe_le_norm h2C.le))
  calc _ ≤ log (∫ y, exp (hopfLax (‖·‖ ^ (2 : ℝ)) g (2 * C) y) ∂μ) :=
        log_le_log (integral_exp_pos hexp)
          (integral_mono hexp hexpQ fun y ↦ exp_le_exp.2 (hφ y))
    _ ≤ ∫ x, g x ∂μ := h.log_integral_exp_hopfLax_le hC g
    _ = _ := by rw [hg, integral_div, integral_neg]

/-- **The Otto–Villani theorem.** A probability measure `μ` on a finite-dimensional real normed
space that satisfies the logarithmic Sobolev inequality `Ent_μ(f²) ≤ 2 C ∫ ‖∇f‖² dμ` with `C > 0`
satisfies the quadratic transport inequality `W₂(ν, μ)² ≤ 2 C KL(ν ‖ μ)` for every probability
measure `ν`.

The hypothesis `0 < C` cannot be weakened to `0 ≤ C`: a Dirac mass satisfies the inequality with
`C = 0`, while in `ℝ≥0∞` the right side is `0 * ∞ = 0` for every other `ν`. -/
theorem LogSobolevInequality.wassersteinEDist_sq_le_klDiv
    (h : LogSobolevInequality μ C) (hC : 0 < C) (ν : Measure E) [IsProbabilityMeasure ν] :
    wassersteinEDist 2 ν μ ^ 2 ≤ ENNReal.ofReal (2 * C) * klDiv ν μ := by
  have h2C : 0 < 2 * C := by positivity
  have hcost := wassersteinEDist_rpow_eq_transportCost (p := 2) measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top ν μ
  rw [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hcost
  rw [hcost]
  -- By Kantorovich duality it is enough to bound the dual value of a feasible pair `(φ, ψ)`.
  refine (isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
    (ENNReal.continuous_rpow_const.comp continuous_edist).lowerSemicontinuous
    (c := fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))).2 ?_
  rintro r ⟨φ, ψ, hfeas, rfl⟩
  have hφψ (x y : E) : ψ x + φ y ≤ ‖x - y‖ ^ (2 : ℝ) := by
    have hxy := hfeas.ofReal_add_le y x
    rwa [edist_comm, eDist_eq_eNorm_sub, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg
      (norm_nonneg _) zero_le_two, ENNReal.ofReal_le_ofReal_iff (by positivity), add_comm] at hxy
  have hexp : Integrable (fun y ↦ exp (φ y / (2 * C))) μ :=
    integrable_exp_div_boundedContinuous φ (2 * C)
  have hlog := h.log_integral_exp_div_le_of_add_le hC φ ψ hφψ
  -- The Donsker–Varadhan inequality for `φ / (2 C)`.
  calc ENNReal.ofReal (kantorovichDualValue ν μ φ ψ)
      ≤ ENNReal.ofReal (2 * C * (∫ y, φ y / (2 * C) ∂ν - log (∫ y, exp (φ y / (2 * C)) ∂μ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [kantorovichDualValue_def, integral_div, ← div_le_iff₀' h2C, add_div]
        rw [neg_div] at hlog
        linarith
    _ = ENNReal.ofReal (2 * C) *
          ENNReal.ofReal (∫ y, φ y / (2 * C) ∂ν - log (∫ y, exp (φ y / (2 * C)) ∂μ)) :=
        ENNReal.ofReal_mul h2C.le
    _ ≤ _ := by
        gcongr
        exact ofReal_integral_sub_log_integral_exp_le_klDiv ((φ.integrable ν).div_const _) hexp

end HopfLax

end MeasureTheory.Measure
