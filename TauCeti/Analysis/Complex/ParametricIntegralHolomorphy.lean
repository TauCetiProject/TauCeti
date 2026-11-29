/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Liouville

/-!
# Holomorphic dependence of integrals on parameters

An integral `x ↦ ∫ a, F x a ∂μ` whose integrand is holomorphic in the parameter `x` and locally
bounded by an integrable function of `a` is holomorphic in `x`. No bound on the derivatives of the
integrand is needed: on a disc, the Cauchy estimates bound the derivative by the integrand itself.

## Main results

* `TauCeti.hasDerivAt_integral_of_dominated_of_differentiableOn`: for a complex parameter, the
  integral is differentiable with derivative the integral of the derivatives.
* `TauCeti.analyticOnNhd_integral_of_dominated`: for a parameter in a finite-dimensional complex
  normed space, the integral is analytic.
* `TauCeti.analyticOnNhd_intervalIntegral_of_continuousOn`: an interval integral of a jointly
  continuous integrand that is holomorphic in the parameter is analytic.
* `TauCeti.differentiableOn_integral_mul_cpow`: `s ↦ ∫ F(x) a(x) ^ s dν` is holomorphic on every
  half-plane `α < re s` on which `‖F‖ a ^ σ` is integrable for all `σ > α`.

## Implementation notes

The several-variable statement follows from the one-variable one by Osgood's lemma
`ContinuousOn.analyticAt_of_differentiableAt_update`, with continuity from the dominated
convergence theorem. The integrand need not be jointly measurable or differentiable in the
integration variable, and the bounds may be singular in it, as for Euler's integral at the ends
of `[0, 1]`.

The results are adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMFMathlib/Analysis/Complex/ParametricHolomorphy.lean`, with a new proof by Osgood's lemma;
`analyticOnNhd_intervalIntegral_of_continuousOn` is its
`differentiableOn_intervalIntegral_of_continuousOn`, strengthened to analyticity.
-/

public section

open Filter Function MeasureTheory Metric Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Differentiation under the integral sign for a holomorphic integrand.** If `F w a` is
complex differentiable in `w` on an open set `U` for almost every `a`, and bounded there by an
integrable function of `a`, then at every point of `U` the integral `w ↦ ∫ a, F w a ∂μ` has
derivative the integral of the derivatives. -/
theorem hasDerivAt_integral_of_dominated_of_differentiableOn {F : ℂ → α → E} {U : Set ℂ}
    {w₀ : ℂ} {bound : α → ℝ} (hU : IsOpen U) (hw₀ : w₀ ∈ U)
    (hF_meas : ∀ w ∈ U, AEStronglyMeasurable (F w) μ)
    (h_bound : ∀ᵐ a ∂μ, ∀ w ∈ U, ‖F w a‖ ≤ bound a) (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ a ∂μ, DifferentiableOn ℂ (F · a) U) :
    HasDerivAt (fun w ↦ ∫ a, F w a ∂μ) (∫ a, deriv (F · a) w₀ ∂μ) w₀ := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU w₀ hw₀
  have hr2 : 0 < r / 2 := half_pos hr
  -- Closed discs of radius `r / 2` around points of `ball w₀ (r / 2)` lie in `U`.
  have hsub : ∀ w ∈ ball w₀ (r / 2), closedBall w (r / 2) ⊆ U := fun w hw ζ hζ ↦ by
    rw [mem_ball] at hw
    rw [mem_closedBall] at hζ
    exact hrU (mem_ball.mpr (by linarith [dist_triangle ζ w w₀]))
  -- The derivative at `w₀` is an almost everywhere limit of measurable difference quotients.
  have hF'_meas : AEStronglyMeasurable (fun a ↦ deriv (F · a) w₀) μ := by
    set v : ℕ → ℂ := fun n ↦ w₀ + ((r / 2 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hpos (n : ℕ) : 0 < r / 2 / ((n : ℝ) + 1) := by positivity
    have hv (n : ℕ) : v n ∈ U := hrU <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (hpos n).le]
      exact (div_le_self hr2.le (by simp)).trans_lt (half_lt_self hr)
    have hvt : Tendsto v atTop (𝓝[≠] w₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h : Tendsto (fun n : ℕ ↦ r / 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa only [mul_zero, mul_one_div] using
            tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r / 2)
        have h' : Tendsto v atTop (𝓝 (w₀ + ((0 : ℝ) : ℂ))) :=
          tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp h)
        rwa [Complex.ofReal_zero, add_zero] at h'
      · exact fun heq ↦ (hpos n).ne'
          (Complex.ofReal_eq_zero.mp (add_left_cancel (heq.trans (add_zero w₀).symm)))
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n a ↦ slope (F · a) w₀ (v n)) (fun n ↦ ?_) ?_
    · simp only [slope_def_module]
      exact ((hF_meas _ (hv n)).sub (hF_meas w₀ hw₀)).const_smul _
    · filter_upwards [h_diff] with a ha
      exact (hasDerivAt_iff_tendsto_slope.mp
        ((ha w₀ hw₀).differentiableAt (hU.mem_nhds hw₀)).hasDerivAt).comp hvt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₀ hr2)
    (F' := fun w a ↦ deriv (F · a) w) (bound := fun a ↦ bound a / (r / 2))
    (eventually_of_mem (hU.mem_nhds hw₀) hF_meas)
    (bound_integrable.mono' (hF_meas w₀ hw₀) (h_bound.mono fun a ha ↦ ha w₀ hw₀))
    hF'_meas ?_ (bound_integrable.div_const _) ?_).2
  · filter_upwards [h_bound, h_diff] with a hb hd w hw
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2
      (hd.diffContOnCl_ball (hsub w hw)) fun ζ hζ ↦ hb ζ (hsub w hw (sphere_subset_closedBall hζ))
  · filter_upwards [h_diff] with a hd w hw
    exact (hd.differentiableAt (hU.mem_nhds (hsub w hw (mem_closedBall_self hr2.le)))).hasDerivAt

/-- **Analytic dependence of an integral on parameters.** Let `F x a` be complex differentiable
in `x` on an open subset `s` of a finite-dimensional complex normed space, for almost every `a`,
and let every point of `s` have a neighbourhood on which `F` is bounded by an integrable function
of `a`. Then `x ↦ ∫ a, F x a ∂μ` is analytic on `s`. -/
theorem analyticOnNhd_integral_of_dominated {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {F : V → α → E} {s : Set V} (hs : IsOpen s)
    (hF_meas : ∀ x ∈ s, AEStronglyMeasurable (F x) μ)
    (h_bound : ∀ x ∈ s, ∃ t ∈ 𝓝 x, ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᵐ a ∂μ, ∀ y ∈ t, ‖F y a‖ ≤ bound a)
    (h_diff : ∀ᵐ a ∂μ, DifferentiableOn ℂ (F · a) s) :
    AnalyticOnNhd ℂ (fun x ↦ ∫ a, F x a ∂μ) s := by
  by_cases hE : CompleteSpace E; swap
  · simp only [integral_of_not_completeSpace hE]
    exact analyticOnNhd_const
  intro x hx
  obtain ⟨t, ht, bound, hbi, hbt⟩ := h_bound x hx
  -- Transport to `Fin n → ℂ` along a basis, where Osgood's lemma applies.
  let e := (Module.finBasis ℂ V).equivFunL
  set u := e.symm ⁻¹' (interior t ∩ s)
  have hu : IsOpen u := (isOpen_interior.inter hs).preimage e.symm.continuous
  have hus : ∀ y ∈ u, e.symm y ∈ s := fun y hy ↦ hy.2
  have hut : ∀ᵐ a ∂μ, ∀ y ∈ u, ‖F (e.symm y) a‖ ≤ bound a :=
    hbt.mono fun a ha y hy ↦ ha _ (interior_subset hy.1)
  have hud : ∀ᵐ a ∂μ, DifferentiableOn ℂ (fun y ↦ F (e.symm y) a) u :=
    h_diff.mono fun a ha ↦ ha.comp e.symm.differentiableOn fun y hy ↦ hus y hy
  have h : AnalyticAt ℂ (fun y ↦ ∫ a, F (e.symm y) a ∂μ) (e x) := by
    refine ContinuousOn.analyticAt_of_differentiableAt_update ?_
      (hu.mem_nhds (by simpa [u] using ⟨mem_interior_iff_mem_nhds.mpr ht, hx⟩)) ?_
    · exact continuousOn_of_dominated (fun y hy ↦ hF_meas _ (hus y hy))
        (fun y hy ↦ hut.mono fun a ha ↦ ha y hy) hbi (hud.mono fun a ha ↦ ha.continuousOn)
    · intro y hy i
      -- The slice through `y` in coordinate `i` is open and contains `y i`.
      have hcont : Continuous (update y i) := continuous_const.update i continuous_id
      refine (hasDerivAt_integral_of_dominated_of_differentiableOn (hu.preimage hcont)
        (by simpa using hy) (fun w hw ↦ hF_meas _ (hus _ hw))
        (hut.mono fun a ha w hw ↦ ha _ hw) hbi ?_).differentiableAt
      exact hud.mono fun a ha ↦ ha.comp (fun w _ ↦
        (hasFDerivAt_update (𝕜 := ℂ) y w).differentiableAt.differentiableWithinAt) fun w hw ↦ hw
  simpa [Function.comp_def] using h.comp (e.analyticAt x)

/-- **Holomorphy on a half-plane of absolute convergence.** Let `a` be a positive measurable
function and `F` an almost everywhere strongly measurable function on a measure space, such that
`‖F‖ a ^ σ` is integrable for every `σ > α`. Then `s ↦ ∫ F(x) a(x) ^ s dν` is holomorphic on the
half-plane `α < re s`. -/
theorem differentiableOn_integral_mul_cpow {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {F : X → ℂ} {a : X → ℝ} (ha : ∀ x, 0 < a x) (hF : AEStronglyMeasurable F ν)
    (ham : Measurable a) {α : ℝ}
    (hint : ∀ σ : ℝ, α < σ → Integrable (fun x ↦ ‖F x‖ * a x ^ σ) ν) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ x, F x * (a x : ℂ) ^ s ∂ν) {s | α < s.re} := by
  have hU : IsOpen {s : ℂ | α < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (analyticOnNhd_integral_of_dominated (F := fun s x ↦ F x * (a x : ℂ) ^ s) hU
    (fun s _ ↦ hF.mul ((Complex.measurable_ofReal.comp ham).pow_const s).aestronglyMeasurable) ?_
    (ae_of_all _ fun x s _ ↦ ?_)).differentiableOn
  · intro s (hs : α < s.re)
    obtain ⟨δ, hδ, hδα⟩ : ∃ δ : ℝ, 0 < δ ∧ α < s.re - δ :=
      ⟨(s.re - α) / 2, by linarith, by linarith⟩
    refine ⟨{w | s.re - δ < w.re ∧ w.re < s.re + δ},
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
        ⟨show s.re - δ < s.re by linarith, show s.re < s.re + δ by linarith⟩,
      fun x ↦ ‖F x‖ * a x ^ (s.re - δ) + ‖F x‖ * a x ^ (s.re + δ),
      (hint _ hδα).add (hint _ (by linarith)), ae_of_all _ fun x w hw ↦ ?_⟩
    dsimp only
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ha x), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rcases le_total (a x) 1 with h1 | h1
    · exact (Real.rpow_le_rpow_of_exponent_ge (ha x) h1 hw.1.le).trans
        (le_add_of_nonneg_right (Real.rpow_pos_of_pos (ha x) _).le)
    · exact (Real.rpow_le_rpow_of_exponent_le h1 hw.2.le).trans
        (le_add_of_nonneg_left (Real.rpow_pos_of_pos (ha x) _).le)
  · exact ((differentiableAt_id.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.2 (ha x).ne'))).const_mul (F x)).differentiableWithinAt

open scoped Interval in
/-- **Holomorphy of an interval integral with a continuous integrand.** Let `Φ z t` be jointly
continuous on `U ×ˢ [[a, b]]`, for an open subset `U` of a finite-dimensional complex normed
space, and complex differentiable in `z` on `U` for every `t ∈ Ι a b`. Then
`z ↦ ∫ t in a..b, Φ z t ∂ν` is analytic on `U`, for every measure `ν` that is finite on compact
sets. -/
theorem analyticOnNhd_intervalIntegral_of_continuousOn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {Φ : V → ℝ → E} {U : Set V} (hU : IsOpen U)
    {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν] {a b : ℝ}
    (hc : ContinuousOn (fun p : V × ℝ ↦ Φ p.1 p.2) (U ×ˢ [[a, b]]))
    (hd : ∀ t ∈ Ι a b, DifferentiableOn ℂ (Φ · t) U) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ t in a..b, Φ z t ∂ν) U := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  -- the integral over `Ι a b` is analytic, by local domination from compactness
  have hI : AnalyticOnNhd ℂ (fun z ↦ ∫ t in Ι a b, Φ z t ∂ν) U := by
    refine analyticOnNhd_integral_of_dominated hU (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      ((ae_restrict_mem measurableSet_uIoc).mono hd)
    · exact ((hc.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hz, ht⟩).mono
        uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
      obtain ⟨M, hM⟩ := ((isCompact_closedBall z (r / 2)).prod
        isCompact_uIcc).exists_bound_of_continuousOn (hc.mono
          (prod_mono ((closedBall_subset_ball (half_lt_self hr)).trans hball) le_rfl))
      refine ⟨closedBall z (r / 2), closedBall_mem_nhds z (half_pos hr), fun _ ↦ M,
        integrableOn_const ((measure_mono uIoc_subset_uIcc).trans_lt
          isCompact_uIcc.measure_lt_top).ne, ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht y hy
      exact hM (y, t) ⟨hy, uIoc_subset_uIcc ht⟩
  rcases le_total a b with hab | hab
  · simpa only [intervalIntegral.integral_of_le hab, uIoc_of_le hab] using hI
  · simp only [intervalIntegral.integral_of_ge hab, uIoc_of_ge hab] at hI ⊢
    exact fun z hz ↦ (hI z hz).neg

end TauCeti
