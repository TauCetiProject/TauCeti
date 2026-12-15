/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.HigherPole.Smoothed.Boundary
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Hat
import TauCeti.Dynamics.Flow.Translation
import TauCeti.NumberTheory.LSeries.HigherPole.SmoothedModel
import TauCeti.Probability.Distributions.Polya

/-!
# Bounded bandwidths do not suffice for monotone unsmoothing

In the Tauberian argument of H. Delange, *Généralisation du théorème de Ikehara* (1954),
§3.4, the bandwidth of the squared-sinc kernel can be taken arbitrarily large.
`exists_not_tendsto_of_bounded_bandwidth` shows why this matters. For any prescribed
`L > 0`, even knowing the same positive smoothed limit for every `0 < λ ≤ L` does not
force a limit of the normalized counting function.

Take `α(t) = (C + δ cos (ω t)) exp (a t) t^k`. A small positive amplitude preserves
monotonicity, while a frequency `ω ≥ 2L` lies outside the region where the Fourier
transform of any of these kernels is nonzero. The full-line average of the cosine
therefore vanishes. Restricting to positive time and inserting `delangeWeight k t * t^k`
changes this average by at most the missing mass in the smoothing of Delange's model,
which tends to zero.
-/

public section

open Filter MeasureTheory Set Real
open scoped Topology

namespace TauCeti.HigherPoleTauberian

variable {ell ω a C : ℝ}

/-- A cosine at or above the cutoff frequency has zero average against every translate
of the squared-sinc kernel. -/
theorem integral_cos_mul_squaredSinc_sub_eq_zero (hell : 0 < ell) (hω : 2 * ell ≤ |ω|)
    (T : ℝ) : ∫ t : ℝ, cos (ω * t) * squaredSinc ell (t - T) = 0 := by
  have hL : 0 < 2 * ell := by positivity
  have := Probability.isProbabilityMeasure_polyaMeasure hL
  have h := integral_cos_mul_sub_eq_re_exp_mul_charFun
    (μ := Probability.polyaMeasure (2 * ell)) (-T) ω
  rw [Probability.charFun_polyaMeasure hL, max_zero_one_sub_abs_div_eq_zero_of_le hL hω,
    Probability.integral_polyaMeasure_eq hL.le] at h
  rw [← integral_add_right_eq_self _ T]
  simpa only [smul_eq_mul, mul_comm (squaredSinc _ _), mul_div_cancel_left₀ ell two_ne_zero,
    sub_neg_eq_add, add_sub_cancel_right, Complex.ofReal_zero, mul_zero, Complex.zero_re] using h

/-- The cosine still averages to zero in the limit when the kernel is restricted to
positive time and multiplied by the normalized Delange weight. -/
theorem tendsto_integral_cos_mul_delangeWeight_mul_pow_mul_squaredSinc (k : ℕ)
    (hell : 0 < ell) (hω : 2 * ell ≤ |ω|) :
    Tendsto (fun T : ℝ ↦ ∫ t in Ioi 0,
      cos (ω * t) * (delangeWeight k t * t ^ k * squaredSinc ell (t - T))) atTop (𝓝 0) := by
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_integral_delangeWeight_mul_pow_mul_squaredSinc k hell)
  rw [sub_self] at hlim
  refine squeeze_zero_norm (fun T ↦ ?_) hlim
  let K := fun t ↦ squaredSinc ell (t - T)
  let W := (Ioi (0 : ℝ)).indicator (fun t ↦ delangeWeight k t * t ^ k * K t)
  have hK : Integrable K := (integrable_squaredSinc ell).comp_sub_right T
  have hW : Integrable W :=
    (integrableOn_delangeWeight_mul_pow_mul_squaredSinc k ell T).integrable_indicator
      measurableSet_Ioi
  have hle : W ≤ K := by
    refine Set.indicator_le' (fun t ht ↦ ?_) (fun t _ ↦ squaredSinc_nonneg hell.le _)
    exact mul_le_of_le_one_left (squaredSinc_nonneg hell.le _)
      (delangeWeight_mul_pow_lt_one ht.le).le
  have hc : Continuous (fun t ↦ cos (ω * t)) := by fun_prop
  have hb : ∀ᵐ t ∂volume, ‖cos (ω * t)‖ ≤ 1 :=
    .of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact abs_cos_le_one _
  -- The positive difference K - W controls the error even after modulation.
  have h := norm_integral_le_of_norm_le
    (f := fun t ↦ cos (ω * t) * K t - cos (ω * t) * W t) (hK.sub' hW) (by
      filter_upwards [hb] with t ht
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hle t))]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (hle t)) ht)
  rw [integral_sub (hK.bdd_mul hc.aestronglyMeasurable hb)
    (hW.bdd_mul hc.aestronglyMeasurable hb), integral_sub hK hW] at h
  simp only [K, W, ← indicator_mul_right _ (fun t ↦ cos (ω * t)),
    integral_indicator measurableSet_Ioi,
    integral_cos_mul_squaredSinc_sub_eq_zero hell hω, zero_sub, norm_neg,
    integral_sub_right_eq_self (squaredSinc ell) T, squaredSinc_mass hell] at h
  exact h

/-- Smoothing the oscillating model leaves only the constant term in the limit. -/
private theorem smoothed_oscillating_model (k : ℕ) (hell : 0 < ell) (hω : 2 * ell ≤ |ω|)
    (a C δ : ℝ) :
    let α := fun t ↦ (C + δ * cos (ω * t)) * exp (a * t) * t ^ k
    (∀ T : ℝ, IntegrableOn (fun t ↦
      delangeWeight k t * exp (-a * t) * α t * squaredSinc ell (t - T)) (Ioi 0)) ∧
    Tendsto (fun T : ℝ ↦ ∫ t in Ioi 0,
      delangeWeight k t * exp (-a * t) * α t * squaredSinc ell (t - T)) atTop (𝓝 C) := by
  intro α
  let m := fun T t ↦ delangeWeight k t * t ^ k * squaredSinc ell (t - T)
  have hm (T : ℝ) : IntegrableOn (m T) (Ioi 0) :=
    integrableOn_delangeWeight_mul_pow_mul_squaredSinc k ell T
  have hc (T : ℝ) : IntegrableOn (fun t ↦ cos (ω * t) * m T t) (Ioi 0) := by
    refine (hm T).bdd_mul (c := 1) (by fun_prop) (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_cos_le_one _
  have heq (T t : ℝ) :
      delangeWeight k t * exp (-a * t) * α t * squaredSinc ell (t - T) =
        C * m T t + δ * (cos (ω * t) * m T t) := by
    dsimp only [α, m]
    rw [neg_mul, exp_neg]
    field_simp
  simp_rw [heq]
  refine ⟨fun T ↦ ((hm T).const_mul C).fun_add ((hc T).const_mul δ), ?_⟩
  have h := ((tendsto_integral_delangeWeight_mul_pow_mul_squaredSinc k hell).const_mul C).add
    ((tendsto_integral_cos_mul_delangeWeight_mul_pow_mul_squaredSinc k hell hω).const_mul δ)
  rw [mul_one, mul_zero, add_zero] at h
  refine h.congr fun T ↦ ?_
  rw [integral_add ((hm T).const_mul C) ((hc T).const_mul δ), integral_const_mul,
    integral_const_mul]

/-- **Bounded bandwidths do not suffice for monotone unsmoothing.** For every positive
abscissa, positive limit, natural exponent and positive bandwidth bound `L`, a single
function, nonnegative and nondecreasing on `[0, ∞)`, has the prescribed smoothed limit
for all bandwidths in `(0, L]`, but its normalized values have no limit at infinity.
In particular this happens for any one prescribed positive bandwidth. -/
theorem exists_not_tendsto_of_bounded_bandwidth (k : ℕ) (ha : 0 < a) (hC : 0 < C)
    {L : ℝ} (hL : 0 < L) :
    ∃ α : ℝ → ℝ, MonotoneOn α (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), 0 ≤ α t) ∧
      (∀ ell ∈ Ioc (0 : ℝ) L,
        (∀ T : ℝ, IntegrableOn (fun t ↦
          delangeWeight k t * exp (-a * t) * α t * squaredSinc ell (t - T)) (Ioi 0)) ∧
        Tendsto (fun T : ℝ ↦ ∫ t in Ioi 0,
          delangeWeight k t * exp (-a * t) * α t * squaredSinc ell (t - T)) atTop (𝓝 C)) ∧
      ∀ b : ℝ, ¬Tendsto (fun t ↦ α t / (exp (a * t) * t ^ k)) atTop (𝓝 b) := by
  let ω := 2 * L
  have hω : 0 < ω := by unfold ω; positivity
  let δ := a * C / (a + ω)
  have hδ : 0 < δ := by unfold δ; positivity
  have hbal : δ * (a + ω) = a * C := div_mul_cancel₀ _ (by positivity)
  let f := fun t ↦ C + δ * cos (ω * t)
  have hf (t : ℝ) : 0 ≤ f t := by
    have hδC : δ ≤ C := (div_le_iff₀ (by positivity)).2 (by nlinarith)
    unfold f
    nlinarith [neg_one_le_cos (ω * t)]
  -- The exponential growth compensates for the downward slope of the cosine.
  have hm : Monotone (fun t ↦ f t * exp (a * t)) := by
    refine monotone_of_hasDerivAt_nonneg
      (f' := fun t ↦ (a * f t - δ * ω * sin (ω * t)) * exp (a * t)) ?_ ?_
    · intro t
      exact (((((hasDerivAt_id' t).const_mul ω).cos.const_mul δ).const_add C).mul
        ((hasDerivAt_id' t).const_mul a).exp).congr_deriv (by unfold f; ring)
    · intro t
      refine mul_nonneg (sub_nonneg.mpr ?_) (exp_pos _).le
      unfold f
      nlinarith [mul_le_mul_of_nonneg_left (sin_le_one (ω * t)) (mul_pos hδ hω).le,
        mul_le_mul_of_nonneg_left (neg_one_le_cos (ω * t)) (mul_pos ha hδ).le]
  refine ⟨fun t ↦ f t * exp (a * t) * t ^ k, ?_, ?_, ?_, ?_⟩
  · intro x hx y _ hxy
    exact mul_le_mul (hm hxy) (pow_le_pow_left₀ hx hxy k) (pow_nonneg hx k)
      (mul_nonneg (hf y) (exp_pos _).le)
  · exact fun t ht ↦ mul_nonneg (mul_nonneg (hf t) (exp_pos _).le) (pow_nonneg ht _)
  · intro ell hell
    exact smoothed_oscillating_model k hell.1
      ((mul_le_mul_of_nonneg_left hell.2 two_pos.le).trans (le_abs_self ω)) a C δ
  · intro b hb
    have hlim : Tendsto f atTop (𝓝 b) := hb.congr' <| by
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
    have hp : Function.Periodic f (ω⁻¹ * (2 * π)) :=
      (cos_periodic.const_mul ω).comp (fun x ↦ C + δ * x)
    have he (z : ℝ) := hp.eq_of_tendsto_of_tendsto_add_nsmul hlim (z := z)
      (tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_nsmul_const (by positivity)))
    have h := (he 0).trans (he (π / ω)).symm
    simp only [f, mul_zero, cos_zero, mul_div_cancel₀ _ hω.ne', cos_pi] at h
    linarith

end TauCeti.HigherPoleTauberian
