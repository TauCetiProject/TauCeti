/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Complex.HolomorphicFunctions.NormalFamilies
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Holomorphic dependence of integrals on parameters

An integral `x ↦ ∫ a, F x a ∂μ` whose integrand is holomorphic in the parameter `x` and locally
bounded by an integrable function of `a` is holomorphic in `x`. No bound on the derivatives of the
integrand is needed: on a disc, the Cauchy estimates bound the derivative by the integrand itself.

## Main results

* `TauCeti.hasDerivAt_integral_of_dominated_of_differentiableOn`: for a complex parameter, the
  integral is differentiable with derivative the integral of the derivatives.
* `TauCeti.iteratedDeriv_integral_of_dominated`: the iterated derivatives of the integral in a
  complex parameter are the integrals of the iterated derivatives.
* `TauCeti.analyticOnNhd_integral_of_dominated`: for a parameter in a finite-dimensional complex
  normed space, the integral is analytic.
* `TauCeti.differentiableOn_integral_mul_cpow`: `s ↦ ∫ F(x) a(x) ^ s dν` is holomorphic on every
  half-plane `α < re s` on which `‖F‖ a ^ σ` is integrable for all `σ > α`;
  `TauCeti.differentiableOn_integral_mul_cpow_of_forall_integrable` assumes this for `F a ^ σ`.
* `TauCeti.integrable_mul_cpow_of_lt_re`: if `∫ F(x) a(x) ^ σ dν` converges absolutely for all real
  `σ > α`, then `∫ F(x) a(x) ^ s dν` converges absolutely for `α < re s`.
* `TauCeti.integrable_mul_cpow_of_re_mem_Icc`,
  `TauCeti.differentiableOn_integral_mul_cpow_of_integrable`,
  `TauCeti.continuousOn_integral_mul_cpow_of_integrable`: if the integral `∫ F(x) a(x) ^ s dν`
  converges absolutely at `s = σ₁` and at `s = σ₂`, then it does so on the closed strip between
  them, where it is continuous in `s`, and it is holomorphic on the open strip.
* `TauCeti.integrable_and_differentiable_integral_mul_cpow`: if it converges absolutely at
  arbitrarily large and arbitrarily small real `s`, it converges at every `s` and is entire;
  `TauCeti.integrable_and_analyticOnNhd_integral_mul_rpow` is the statement on the real line.

## Implementation notes

The several-variable statement follows from the one-variable one by Osgood's lemma
`ContinuousOn.analyticAt_of_lineDifferentiableAt`, with continuity from the dominated
convergence theorem. The integrand need not be jointly measurable or differentiable in the
integration variable, and the bounds may be singular in it, as for Euler's integral at the ends
of `[0, 1]`.

The results are adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMFMathlib/Analysis/Complex/ParametricHolomorphy.lean`, with a new proof by Osgood's lemma.

The results on a strip and on the real line are adapted from `New.analyticOnNhd_integral_mul_rpow`
in `src/Lib/General/Analysis/HolomorphicIntegrals.lean` and
`New.Exchange.analyticOnNhd_integral_mul_rpow_univ` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of the community Riemann Hypothesis repository
(<https://github.com/leanprover-community/riemann-hypothesis>, commit `bc0e48a9c6`, Apache 2.0; it
descends from <https://github.com/lsernau/grh-lean>), which treat real exponents. There the integral
over the real line is assumed to converge at `x` and `1 - x` for all `x > 1`.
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
  have hF_near : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) μ :=
    eventually_of_mem (hU.mem_nhds hw₀) hF_meas
  have hF'_meas : AEStronglyMeasurable (fun a ↦ deriv (F · a) w₀) μ :=
    aestronglyMeasurable_deriv_of_ae_differentiableAt
      (hF_near.filter_mono nhdsWithin_le_nhds).frequently
      (h_diff.mono fun _ ha ↦ (ha w₀ hw₀).differentiableAt (hU.mem_nhds hw₀))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₀ hr2)
    (F' := fun w a ↦ deriv (F · a) w) (bound := fun a ↦ bound a / (r - r / 2))
    hF_near (bound_integrable.mono' (hF_meas w₀ hw₀) (h_bound.mono fun a ha ↦ ha w₀ hw₀))
    hF'_meas ?_ (bound_integrable.div_const _) ?_).2
  · filter_upwards [h_bound, h_diff] with a hb hd w hw
    exact norm_deriv_le_of_forall_mem_ball_norm_le (hd.mono hrU) (half_lt_self hr)
      (fun w hw ↦ hb w (hrU hw)) hw
  · filter_upwards [h_diff] with a hd w hw
    exact (hd.differentiableAt (hU.mem_nhds (hrU (ball_subset_ball (by linarith) hw)))).hasDerivAt

/-- **Iterated derivatives under the integral sign for a holomorphic integrand.** Let `F w a` be
complex differentiable in `w` on an open set `U` for almost every `a`, and let every point of `U`
have a neighbourhood on which `F` is bounded by an integrable function of `a`. Then on `U` the
`j`-th derivative of `w ↦ ∫ a, F w a ∂μ` is the integral of the `j`-th derivatives. No bounds on
the derivatives of `F` are needed. -/
theorem iteratedDeriv_integral_of_dominated {F : ℂ → α → E} {U : Set ℂ} (hU : IsOpen U)
    (hF_meas : ∀ w ∈ U, AEStronglyMeasurable (F w) μ)
    (h_bound : ∀ w ∈ U, ∃ t ∈ 𝓝 w, ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᵐ a ∂μ, ∀ y ∈ t, ‖F y a‖ ≤ bound a)
    (h_diff : ∀ᵐ a ∂μ, DifferentiableOn ℂ (F · a) U) (j : ℕ) {w : ℂ} (hw : w ∈ U) :
    iteratedDeriv j (fun w ↦ ∫ a, F w a ∂μ) w = ∫ a, iteratedDeriv j (F · a) w ∂μ := by
  by_cases hE : CompleteSpace E; swap
  · simp [integral_of_not_completeSpace hE]
  induction j generalizing F w with
  | zero => simp
  | succ j ih =>
    -- The first derivative at the points of `U`, by the case of one derivative near each point.
    have hderiv : ∀ y ∈ U, deriv (fun w ↦ ∫ a, F w a ∂μ) y = ∫ a, deriv (F · a) y ∂μ := by
      intro y hy
      obtain ⟨t, ht, bound, hbound, hFt⟩ := h_bound y hy
      exact (hasDerivAt_integral_of_dominated_of_differentiableOn (hU.inter isOpen_interior)
        ⟨hy, mem_interior_iff_mem_nhds.2 ht⟩ (fun w hw ↦ hF_meas w hw.1)
        (hFt.mono fun a ha w hw ↦ ha w (interior_subset hw.2)) hbound
        (h_diff.mono fun a ha ↦ ha.mono inter_subset_left)).deriv
    simp only [iteratedDeriv_succ']
    rw [(eventuallyEq_of_mem (hU.mem_nhds hw) hderiv).iteratedDeriv_eq j]
    refine ih (fun y hy ↦ ?_) (fun y hy ↦ ?_) (h_diff.mono fun a ha ↦ ha.deriv hU) hw
    · exact aestronglyMeasurable_deriv_of_ae_differentiableAt
        ((eventually_of_mem (hU.mem_nhds hy) hF_meas).filter_mono nhdsWithin_le_nhds).frequently
        (h_diff.mono fun _ ha ↦ (ha y hy).differentiableAt (hU.mem_nhds hy))
    · -- Cauchy's estimate on discs of a fixed radius bounds the derivatives near `y`.
      obtain ⟨t, ht, bound, hbound, hFt⟩ := h_bound y hy
      obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hy) ht)
      refine ⟨ball y (r / 2), ball_mem_nhds y (half_pos hr), fun a ↦ bound a / (r - r / 2),
        hbound.div_const _, ?_⟩
      filter_upwards [hFt, h_diff] with a hb hd z hz
      exact norm_deriv_le_of_forall_mem_ball_norm_le (hd.mono (hrU.trans inter_subset_left))
        (half_lt_self hr) (fun w hw ↦ hb w (hrU hw).2) hz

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
  set u := interior t ∩ s
  have hu : IsOpen u := isOpen_interior.inter hs
  have hut : ∀ᵐ a ∂μ, ∀ y ∈ u, ‖F y a‖ ≤ bound a :=
    hbt.mono fun a ha y hy ↦ ha _ (interior_subset hy.1)
  refine ContinuousOn.analyticAt_of_lineDifferentiableAt ?_
    (hu.mem_nhds ⟨mem_interior_iff_mem_nhds.mpr ht, hx⟩) fun y hy v ↦ ?_
  · exact continuousOn_of_dominated (fun y hy ↦ hF_meas _ hy.2)
      (fun y hy ↦ hut.mono fun a ha ↦ ha y hy) hbi
      (h_diff.mono fun a ha ↦ (ha.mono inter_subset_right).continuousOn)
  -- The complex line through `y` in direction `v` meets `u` in an open set containing `0`.
  have hℓ : Differentiable ℂ fun w : ℂ ↦ y + w • v := by fun_prop
  refine (hasDerivAt_integral_of_dominated_of_differentiableOn (hu.preimage hℓ.continuous)
    (by simpa using hy) (fun w hw ↦ hF_meas _ hw.2) (hut.mono fun a ha w hw ↦ ha _ hw) hbi
    ?_).differentiableAt
  exact h_diff.mono fun a ha ↦ ha.comp hℓ.differentiableOn fun w hw ↦ hw.2

/-- For `t > 0` and `σ₁ ≤ re s ≤ σ₂`, `‖z t ^ s‖ ≤ ‖z t ^ σ₁‖ + ‖z t ^ σ₂‖`. -/
private theorem norm_mul_cpow_le_add {t : ℝ} (ht : 0 < t) (z : ℂ) {σ₁ σ₂ : ℝ} {s : ℂ}
    (hs : s.re ∈ Icc σ₁ σ₂) :
    ‖z * (t : ℂ) ^ s‖ ≤ ‖z * (t ^ σ₁ : ℝ)‖ + ‖z * (t ^ σ₂ : ℝ)‖ := by
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), ← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_add_rpow_of_mem_Icc ht hs) (norm_nonneg z)

/-- If `f a ^ σ₁` and `f a ^ σ₂` are a.e. measurable for some `σ₁ < σ₂`, then the positive function
`a` agrees with an a.e. measurable function where `f` does not vanish. -/
private theorem exists_aemeasurable_eq_of_mul_rpow {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f a : X → ℝ} (ha : ∀ x, 0 < a x) {σ₁ σ₂ : ℝ} (hσ : σ₁ < σ₂)
    (h₁ : AEMeasurable (fun x ↦ f x * a x ^ σ₁) ν) (h₂ : AEMeasurable (fun x ↦ f x * a x ^ σ₂) ν) :
    ∃ b : X → ℝ, AEMeasurable b ν ∧ ∀ x, f x ≠ 0 → b x = a x :=
  ⟨fun x ↦ (f x * a x ^ σ₂ / (f x * a x ^ σ₁)) ^ (σ₂ - σ₁)⁻¹, (h₂.div h₁).pow_const _,
    fun x hf ↦ by
      dsimp only
      rw [mul_div_mul_left _ _ hf, ← Real.rpow_sub (ha x),
        Real.rpow_rpow_inv (ha x).le (sub_pos.2 hσ).ne']⟩

/-- If `F a ^ s` is a.e. strongly measurable and `a` agrees with an a.e. measurable function `b`
where `F` does not vanish, then `F a ^ w` is a.e. strongly measurable for every `w`. -/
private theorem aestronglyMeasurable_mul_cpow {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {F : X → ℂ} {a b : X → ℝ} (ha : ∀ x, 0 < a x) (hb : AEMeasurable b ν)
    (hba : ∀ x, ‖F x‖ ≠ 0 → b x = a x) {s : ℂ}
    (h : AEStronglyMeasurable (fun x ↦ F x * (a x : ℂ) ^ s) ν) (w : ℂ) :
    AEStronglyMeasurable (fun x ↦ F x * (a x : ℂ) ^ w) ν := by
  refine (h.mul ((Complex.measurable_ofReal.comp_aemeasurable hb).pow_const
    (w - s)).aestronglyMeasurable).congr (ae_of_all _ fun x ↦ ?_)
  rcases eq_or_ne (F x) 0 with hF | hF
  · simp [hF]
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [hba x (norm_ne_zero_iff.2 hF), mul_assoc,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (ha x).ne'), add_sub_cancel]

/-- **Convergence of a Mellin-type integral between two exponents.** Let `a` be a positive
function on a measure space and let `σ₁ < σ₂`. If `F a ^ σ₁` and `F a ^ σ₂` are integrable, then so
is `F a ^ s` for every complex `s` with `σ₁ ≤ re s ≤ σ₂`. -/
theorem integrable_mul_cpow_of_re_mem_Icc {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {F : X → ℂ} {a : X → ℝ} (ha : ∀ x, 0 < a x) {σ₁ σ₂ : ℝ} (hσ : σ₁ < σ₂)
    (h₁ : Integrable (fun x ↦ F x * (a x ^ σ₁ : ℝ)) ν)
    (h₂ : Integrable (fun x ↦ F x * (a x ^ σ₂ : ℝ)) ν) {s : ℂ} (hs : s.re ∈ Icc σ₁ σ₂) :
    Integrable (fun x ↦ F x * (a x : ℂ) ^ s) ν := by
  have h_norm (σ : ℝ) (x : X) : ‖F x * (a x ^ σ : ℝ)‖ = ‖F x‖ * a x ^ σ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (ha x).le σ)]
  obtain ⟨b, hb, hba⟩ := exists_aemeasurable_eq_of_mul_rpow ha hσ
    (h₁.norm.aemeasurable.congr (ae_of_all _ (h_norm σ₁)))
    (h₂.norm.aemeasurable.congr (ae_of_all _ (h_norm σ₂)))
  refine (h₁.norm.add h₂.norm).mono' (aestronglyMeasurable_mul_cpow ha hb hba (s := σ₁) ?_ s)
    (ae_of_all _ fun x ↦ norm_mul_cpow_le_add (ha x) (F x) hs)
  simpa only [Complex.ofReal_cpow (ha _).le] using h₁.aestronglyMeasurable

/-- If `∫ F x * a x ^ σ` converges absolutely for every real `σ > α`, then `∫ F x * a x ^ s`
converges absolutely for every complex `s` with `α < re s`. -/
theorem integrable_mul_cpow_of_lt_re {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {F : X → ℂ} {a : X → ℝ} (ha : ∀ x, 0 < a x) {α : ℝ}
    (hint : ∀ σ : ℝ, α < σ → Integrable (fun x ↦ F x * (a x ^ σ : ℝ)) ν) {s : ℂ} (hs : α < s.re) :
    Integrable (fun x ↦ F x * (a x : ℂ) ^ s) ν := by
  obtain ⟨σ, hα, hσ⟩ := exists_between hs
  exact integrable_mul_cpow_of_re_mem_Icc ha (hσ.trans (lt_add_one _)) (hint σ hα)
    (hint (s.re + 1) (hs.trans (lt_add_one _))) ⟨hσ.le, (lt_add_one _).le⟩

/-- **Holomorphy of a Mellin-type integral on a strip.** Let `a` be a positive function on a
measure space. If `F a ^ σ₁` and `F a ^ σ₂` are integrable, then
`s ↦ ∫ F(x) a(x) ^ s dν` is holomorphic on the open strip `σ₁ < re s < σ₂`. -/
theorem differentiableOn_integral_mul_cpow_of_integrable {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {F : X → ℂ} {a : X → ℝ} (ha : ∀ x, 0 < a x) {σ₁ σ₂ : ℝ}
    (h₁ : Integrable (fun x ↦ F x * (a x ^ σ₁ : ℝ)) ν)
    (h₂ : Integrable (fun x ↦ F x * (a x ^ σ₂ : ℝ)) ν) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ x, F x * (a x : ℂ) ^ s ∂ν) (Complex.re ⁻¹' Ioo σ₁ σ₂) := by
  have hU : IsOpen (Complex.re ⁻¹' Ioo σ₁ σ₂) := isOpen_Ioo.preimage Complex.continuous_re
  refine (analyticOnNhd_integral_of_dominated (F := fun s x ↦ F x * (a x : ℂ) ^ s) hU
    (fun s hs ↦ (integrable_mul_cpow_of_re_mem_Icc ha (hs.1.trans hs.2) h₁ h₂
      (Ioo_subset_Icc_self hs)).aestronglyMeasurable)
    (fun s hs ↦ ⟨_, hU.mem_nhds hs, _, h₁.norm.add h₂.norm, ae_of_all _ fun x w hw ↦
      norm_mul_cpow_le_add (ha x) (F x) (Ioo_subset_Icc_self hw)⟩)
    (ae_of_all _ fun x s _ ↦ ?_)).differentiableOn
  exact ((differentiableAt_id.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.2 (ha x).ne'))).const_mul (F x)).differentiableWithinAt

/-- **Continuity of a Mellin-type integral on a closed strip.** Let `a` be a positive
function on a measure space and let `σ₁ < σ₂`. If `F a ^ σ₁` and `F a ^ σ₂` are integrable, then
`s ↦ ∫ F(x) a(x) ^ s dν` is continuous on the closed strip `σ₁ ≤ re s ≤ σ₂`. -/
theorem continuousOn_integral_mul_cpow_of_integrable {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {F : X → ℂ} {a : X → ℝ} (ha : ∀ x, 0 < a x) {σ₁ σ₂ : ℝ} (hσ : σ₁ < σ₂)
    (h₁ : Integrable (fun x ↦ F x * (a x ^ σ₁ : ℝ)) ν)
    (h₂ : Integrable (fun x ↦ F x * (a x ^ σ₂ : ℝ)) ν) :
    ContinuousOn (fun s : ℂ ↦ ∫ x, F x * (a x : ℂ) ^ s ∂ν) (Complex.re ⁻¹' Icc σ₁ σ₂) :=
  continuousOn_of_dominated
    (fun _ hs ↦ (integrable_mul_cpow_of_re_mem_Icc ha hσ h₁ h₂ hs).aestronglyMeasurable)
    (fun _ hs ↦ ae_of_all _ fun x ↦ norm_mul_cpow_le_add (ha x) (F x) hs)
    (h₁.norm.add h₂.norm)
    (ae_of_all _ fun x ↦ (continuous_const.mul (continuous_id.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.2 (ha x).ne')))).continuousOn)

/-- **A Mellin-type integral that converges arbitrarily far to both sides is entire.** Let `a` be a
positive function on a measure space. If `F a ^ σ` is integrable for arbitrarily large and for
arbitrarily small real `σ`, then `F a ^ s` is integrable for every complex `s`, and
`s ↦ ∫ F(x) a(x) ^ s dν` is an entire function. -/
theorem integrable_and_differentiable_integral_mul_cpow {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {F : X → ℂ} {a : X → ℝ} (ha : ∀ x, 0 < a x)
    (h_bot : ∃ᶠ σ : ℝ in atBot, Integrable (fun x ↦ F x * (a x ^ σ : ℝ)) ν)
    (h_top : ∃ᶠ σ : ℝ in atTop, Integrable (fun x ↦ F x * (a x ^ σ : ℝ)) ν) :
    (∀ s : ℂ, Integrable (fun x ↦ F x * (a x : ℂ) ^ s) ν) ∧
      Differentiable ℂ (fun s : ℂ ↦ ∫ x, F x * (a x : ℂ) ^ s ∂ν) := by
  simp only [← forall_and, Differentiable]
  intro s
  obtain ⟨σ₁, h₁, hσ₁⟩ := (h_bot.and_eventually (eventually_lt_atBot s.re)).exists
  obtain ⟨σ₂, h₂, hσ₂⟩ := (h_top.and_eventually (eventually_gt_atTop s.re)).exists
  exact ⟨integrable_mul_cpow_of_re_mem_Icc ha (hσ₁.trans hσ₂) h₁ h₂ ⟨hσ₁.le, hσ₂.le⟩,
    (differentiableOn_integral_mul_cpow_of_integrable ha h₁ h₂).differentiableAt
      ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds ⟨hσ₁, hσ₂⟩)⟩

/-- Let `a` be a positive function on a measure space. If `F a ^ σ` is integrable for arbitrarily
large and for arbitrarily small real `σ`, then it is integrable for every real `σ`, and
`σ ↦ ∫ F(x) a(x) ^ σ dν` is analytic on the real line. -/
theorem integrable_and_analyticOnNhd_integral_mul_rpow {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {F : X → ℂ} {a : X → ℝ} (ha : ∀ x, 0 < a x)
    (h_bot : ∃ᶠ σ : ℝ in atBot, Integrable (fun x ↦ F x * (a x ^ σ : ℝ)) ν)
    (h_top : ∃ᶠ σ : ℝ in atTop, Integrable (fun x ↦ F x * (a x ^ σ : ℝ)) ν) :
    (∀ σ : ℝ, Integrable (fun x ↦ F x * (a x ^ σ : ℝ)) ν) ∧
      AnalyticOnNhd ℝ (fun σ : ℝ ↦ ∫ x, F x * (a x ^ σ : ℝ) ∂ν) univ := by
  obtain ⟨h_int, h_diff⟩ := integrable_and_differentiable_integral_mul_cpow ha h_bot h_top
  simp only [Complex.ofReal_cpow (ha _).le]
  exact ⟨fun σ ↦ h_int σ, fun σ _ ↦
    (h_diff.analyticAt σ).restrictScalars.comp (Complex.ofRealCLM.analyticAt σ)⟩

/-- **Holomorphy of a Mellin-type integral under weighted integrability.** Let `a` be a positive
function and `F` a function on a measure space such that `‖F‖ a ^ σ` is integrable for every
`σ > α`. Then `s ↦ ∫ F(x) a(x) ^ s dν` is holomorphic on the half-plane `α < re s`. If `F` is not
a.e. strongly measurable, no integrand is, and by Mathlib's convention the integral is identically
`0`. -/
theorem differentiableOn_integral_mul_cpow {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {F : X → ℂ} {a : X → ℝ} (ha : ∀ x, 0 < a x) {α : ℝ}
    (hint : ∀ σ : ℝ, α < σ → Integrable (fun x ↦ ‖F x‖ * a x ^ σ) ν) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ x, F x * (a x : ℂ) ^ s ∂ν) {s | α < s.re} := by
  obtain ⟨b, hb, hba⟩ := exists_aemeasurable_eq_of_mul_rpow ha (by linarith : α + 1 < α + 2)
    (hint _ (by linarith)).aemeasurable (hint _ (by linarith)).aemeasurable
  by_cases hF : AEStronglyMeasurable F ν; swap
  · -- If `F` is not a.e. strongly measurable, no integrand `F x * a x ^ s` is, so all the
    -- integrals vanish.
    have h0 : (fun s : ℂ ↦ ∫ x, F x * (a x : ℂ) ^ s ∂ν) = fun _ ↦ 0 := by
      funext s
      refine integral_undef fun hi ↦ hF ?_
      simpa only [Complex.cpow_zero, mul_one] using
        aestronglyMeasurable_mul_cpow ha hb hba hi.aestronglyMeasurable 0
    rw [h0]
    exact differentiableOn_const _
  -- Near `s` the integral is the one on the strip `(α + re s) / 2 < re w < re s + 1`.
  have hint' (σ : ℝ) (hσ : α < σ) : Integrable (fun x ↦ F x * (a x ^ σ : ℝ)) ν := by
    have h_meas := aestronglyMeasurable_mul_cpow ha hb hba (s := 0)
      (by simpa only [Complex.cpow_zero, mul_one] using hF) σ
    simp only [← Complex.ofReal_cpow (ha _).le] at h_meas
    refine (integrable_norm_iff h_meas).1 ((hint σ hσ).congr (ae_of_all _ fun x ↦ ?_))
    simp [abs_of_pos (Real.rpow_pos_of_pos (ha x) σ)]
  intro s (hs : α < s.re)
  have h_mem : s ∈ Complex.re ⁻¹' Ioo ((α + s.re) / 2) (s.re + 1) :=
    ⟨by linarith, by linarith⟩
  exact ((differentiableOn_integral_mul_cpow_of_integrable ha (hint' _ (by linarith))
    (hint' _ (by linarith))).differentiableAt
      ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds h_mem)).differentiableWithinAt

/-- If `∫ F x * a x ^ σ` converges absolutely for every real `σ > α`, then `∫ F x * a x ^ s` is
holomorphic in `s` on `α < re s`. This is `TauCeti.differentiableOn_integral_mul_cpow` with the
hypothesis of `TauCeti.integrable_mul_cpow_of_lt_re`. -/
theorem differentiableOn_integral_mul_cpow_of_forall_integrable {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {F : X → ℂ} {a : X → ℝ} (ha : ∀ x, 0 < a x) {α : ℝ}
    (hint : ∀ σ : ℝ, α < σ → Integrable (fun x ↦ F x * (a x ^ σ : ℝ)) ν) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ x, F x * (a x : ℂ) ^ s ∂ν) {s | α < s.re} :=
  differentiableOn_integral_mul_cpow ν ha fun σ hσ ↦
    (hint σ hσ).norm.congr <| ae_of_all _ fun x ↦ by
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (ha x).le σ)]

end TauCeti
