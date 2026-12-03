/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.LocalLimit.MaximalSpanOne
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Independence.IntInversion
import TauCeti.Probability.LocalLimit.CharFun

/-!
# Gnedenko's local limit theorem for integer laws with a finite variance

Let `X 0, X 1, …` be independent identically distributed integer random variables whose common
law has maximal span one, with mean `m` and finite variance `σ²` (positive, since such a law is
not a point mass), and let
`Sₙ = X 0 + ⋯ + X (n - 1)`. Then the local probabilities of `Sₙ` are uniformly close to the normal
density: uniformly in the integer `k`,

`√n · P(Sₙ = k) - (2πσ²)^(-1/2) exp (-(k - n m)² / (2 n σ²)) → 0`.

The central limit theorem only compares the distribution functions of `(Sₙ - n m) / √n` with the
normal one; the local theorem compares individual probabilities, at the scale `1 / √n` of the
spacing of the lattice `(ℤ - n m) / √n`. The span hypothesis cannot be dropped: a law carried by
a coset `b + hℤ` with `h ≥ 2` puts no mass on most integers.

## Proof

Write `φ` for the characteristic function of `X 0` on the line and `χ(t) = exp (-i t m) φ(t)` for
that of `X 0 - m`. Inversion on the integers and the substitution `t = u / √n` give, with
`x = (k - n m) / √n`,

`√n · P(Sₙ = k) = (2π)⁻¹ ∫_{|u| ≤ π√n} exp (-i u x) χ(u / √n)ⁿ du`,

and Fourier inversion for the Gaussian writes the normal density at `x` as
`(2π)⁻¹ ∫ exp (-i u x) exp (-σ² u² / 2) du`. The difference is therefore bounded, independently
of `k`, by `(2π)⁻¹ ∫ |1_{|u| ≤ π√n} χ(u / √n)ⁿ - exp (-σ² u² / 2)| du`, and this integral tends
to `0`:

* on the window `|u| ≤ δ √n` the integrand tends to `0` pointwise, by the central limit theorem
  for characteristic functions, and is dominated by `exp (-σ² u² / 4) + exp (-σ² u² / 2)`, by the
  bound `|χ(v)| ≤ exp (-σ² v² / 4)` for small `|v|` that comes from the Taylor expansion of `χ`;
* on `δ √n < |u| ≤ π √n` the span hypothesis bounds `|χ|` by some `η < 1`, so this piece is at
  most `2π √n ηⁿ` plus a Gaussian tail.

## Main results

* `TauCeti.Probability.localLimit_lattice_of_memLp`: Gnedenko's local limit theorem for
  independent identically distributed integer summands of maximal span one with a finite second
  moment.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.5.3 (p. 162) and its
  proof (pp. 163–164), in the case of span `1`.
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, 1954.
-/

public section

open MeasureTheory ProbabilityTheory Filter Complex Real
open scoped NNReal Topology

namespace TauCeti.Probability

/-! ### The analytic estimate -/

section Analytic

variable {χ g : ℝ → ℂ} {δ c η : ℝ}

/-- On the window `|u| ≤ δ √n`, a bound `‖χ v‖ ≤ exp (-c v²)` for `|v| ≤ δ` gives
`‖χ (u / √n) ^ n‖ ≤ exp (-c u²)`. -/
private theorem norm_indicator_Icc_pow_sub_le
    (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) {n : ℕ} (hn : n ≠ 0) (u : ℝ) :
    ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u - g u‖ ≤
      Real.exp (-c * u ^ 2) + ‖g u‖ := by
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by positivity)
  by_cases hu : u ∈ Set.Icc (-(δ * √n)) (δ * √n)
  · rw [Set.indicator_of_mem hu, norm_pow]
    have hv : |u / √n| ≤ δ := by
      rw [abs_div, abs_of_pos hsn, div_le_iff₀ hsn]
      exact abs_le.2 hu
    calc ‖χ (u / √n)‖ ^ n ≤ Real.exp (-c * (u / √n) ^ 2) ^ n := by
          gcongr
          exact hsmall _ hv
      _ = Real.exp (-c * u ^ 2) := by
          rw [← Real.exp_natCast_mul, div_pow, Real.sq_sqrt (by positivity)]
          field_simp
  · rw [Set.indicator_of_notMem hu, norm_zero]
    positivity

/-- Dominated convergence on the central window `|u| ≤ δ √n`. -/
private theorem tendsto_integral_norm_indicator_Icc_pow_sub (hχ : Continuous χ)
    (hg : Integrable g) (hlim : ∀ u, Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop (𝓝 (g u)))
    (hδ : 0 < δ) (hc : 0 < c) (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) :
    Tendsto (fun n : ℕ ↦ ∫ u, ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator
      (fun u ↦ χ (u / √n) ^ n) u - g u‖) atTop (𝓝 0) := by
  have hlarge : Tendsto (fun n : ℕ ↦ δ * √(n : ℝ)) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hδ
  have key := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun (n : ℕ) u ↦ ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator
      (fun u ↦ χ (u / √n) ^ n) u - g u‖) (f := fun _ ↦ (0 : ℝ))
    (fun u ↦ Real.exp (-c * u ^ 2) + ‖g u‖)
    (.of_forall fun n ↦ ?_) ((eventually_ne_atTop 0).mono fun n hn ↦ .of_forall fun u ↦ ?_)
    ((integrable_exp_neg_mul_sq hc).add hg.norm) (.of_forall fun u ↦ ?_)
  · simpa using key
  · exact ((((hχ.comp (continuous_id.div_const _)).pow n).aestronglyMeasurable.indicator
      measurableSet_Icc).sub hg.1).norm
  · rw [norm_norm]
    exact norm_indicator_Icc_pow_sub_le hsmall hn u
  · -- Eventually `u` lies in the window, where the integrand tends to `‖g u - g u‖ = 0`.
    have h := ((hlim u).sub_const (g u)).norm
    rw [sub_self, norm_zero] at h
    refine h.congr' ((hlarge.eventually_ge_atTop |u|).mono fun n hn ↦ ?_)
    simp only [Set.indicator_of_mem (show u ∈ Set.Icc _ _ from abs_le.1 hn)]

/-- The pointwise comparison between the windows `|u| ≤ π √n` and `|u| ≤ δ √n`. -/
private theorem norm_indicator_Ioc_pow_sub_le (hδπ : δ < π)
    (hη₀ : 0 ≤ η) (hfar : ∀ v, δ ≤ |v| → |v| ≤ π → ‖χ v‖ ≤ η) {n : ℕ} (hn : n ≠ 0) (u : ℝ) :
    ‖(Set.Ioc (-(π * √n)) (π * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u - g u‖ ≤
      ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u - g u‖ +
        (Set.Ioc (-(π * √n)) (π * √n)).indicator (fun _ ↦ η ^ n) u := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by positivity)
  by_cases hT : u ∈ Set.Ioc (-(π * √n)) (π * √n)
  · by_cases hS : u ∈ Set.Icc (-(δ * √n)) (δ * √n)
    · rw [Set.indicator_of_mem hT, Set.indicator_of_mem hS, Set.indicator_of_mem hT]
      linarith [pow_nonneg hη₀ n]
    · rw [Set.indicator_of_mem hT, Set.indicator_of_notMem hS, Set.indicator_of_mem hT, zero_sub,
        norm_neg]
      have hv : δ ≤ |u / √n| ∧ |u / √n| ≤ π := by
        rw [abs_div, abs_of_pos hsn, le_div_iff₀ hsn, div_le_iff₀ hsn]
        refine ⟨?_, abs_le.2 ⟨hT.1.le, hT.2⟩⟩
        by_contra h
        exact hS (abs_le.1 (not_le.1 h).le)
      calc ‖χ (u / √n) ^ n - g u‖ ≤ ‖χ (u / √n) ^ n‖ + ‖g u‖ := norm_sub_le _ _
        _ ≤ η ^ n + ‖g u‖ := by
          rw [norm_pow]
          gcongr
          exact hfar _ hv.1 hv.2
        _ = ‖g u‖ + η ^ n := add_comm _ _
  · have hS : u ∉ Set.Icc (-(δ * √n)) (δ * √n) := fun hS ↦
      hT ⟨by nlinarith [hS.1], by nlinarith [hS.2]⟩
    rw [Set.indicator_of_notMem hT, Set.indicator_of_notMem hS, Set.indicator_of_notMem hT,
      add_zero]

/-- **The analytic core.** Let `χ` be continuous with `χ(u / √n)ⁿ → g(u)` pointwise, for an
integrable `g`, with `‖χ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ`, and `‖χ(v)‖ ≤ η < 1` for
`δ ≤ |v| ≤ π`. Then `∫ ‖1_{|u| ≤ π√n} χ(u / √n)ⁿ - g(u)‖ du → 0`. -/
private theorem tendsto_integral_norm_indicator_Ioc_pow_sub (hχ : Continuous χ)
    (hg : Integrable g) (hlim : ∀ u, Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop (𝓝 (g u)))
    (hδ : 0 < δ) (hδπ : δ < π) (hc : 0 < c)
    (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) (hη₀ : 0 ≤ η) (hη : η < 1)
    (hfar : ∀ v, δ ≤ |v| → |v| ≤ π → ‖χ v‖ ≤ η) :
    Tendsto (fun n : ℕ ↦ ∫ u, ‖(Set.Ioc (-(π * √n)) (π * √n)).indicator
      (fun u ↦ χ (u / √n) ^ n) u - g u‖) atTop (𝓝 0) := by
  -- The constant `ηⁿ` on the window `|u| ≤ π √n`, of length `2π √n`, has integral `→ 0`.
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ) * η ^ n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
      (tendsto_self_mul_const_pow_of_lt_one hη₀ hη)
    gcongr
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.sqrt_le_self_iff.2 (.inr (by exact_mod_cast hn))
  have hlim₀ : Tendsto (fun n : ℕ ↦ (∫ u, ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator
      (fun u ↦ χ (u / √n) ^ n) u - g u‖) + 2 * π * (√n * η ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_integral_norm_indicator_Icc_pow_sub hχ hg hlim hδ hc hsmall).add
      (hsqrt.const_mul (2 * π))
  refine squeeze_zero' (.of_forall fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    ((eventually_ne_atTop 0).mono fun n hn ↦ ?_) hlim₀
  have hA : Integrable fun u ↦ ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator
      (fun u ↦ χ (u / √n) ^ n) u - g u‖ :=
    ((integrable_exp_neg_mul_sq hc).add hg.norm).mono' ((((hχ.comp
      (continuous_id.div_const _)).pow n).aestronglyMeasurable.indicator
      measurableSet_Icc).sub hg.1).norm
      (.of_forall fun u ↦ by
        rw [norm_norm]
        exact norm_indicator_Icc_pow_sub_le hsmall hn u)
  have hB : Integrable ((Set.Ioc (-(π * √n)) (π * √n)).indicator fun _ ↦ η ^ n) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  calc _ ≤ ∫ u, (‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u - g u‖ +
        (Set.Ioc (-(π * √n)) (π * √n)).indicator (fun _ ↦ η ^ n) u) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hA.add hB)
          (.of_forall (norm_indicator_Ioc_pow_sub_le hδπ hη₀ hfar hn))
    _ = _ := by
        rw [integral_add hA hB, integral_indicator_const _ measurableSet_Ioc,
          Real.volume_real_Ioc_of_le (neg_le_self (by positivity)), smul_eq_mul]
        ring

end Analytic

/-! ### Local probabilities and the normal density -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Centring and scaling:
`charFun (P.map Y) t = exp (i t m) charFun (P.map ((Y - m) / σ)) (σ t)`. -/
private theorem charFun_map_eq_cexp_mul_charFun_map_sub_div {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (m : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    charFun (P.map Y) t = cexp (t * m * I) * charFun (P.map fun ω ↦ (Y ω - m) / σ) (σ * t) := by
  rw [charFun_apply_real, charFun_apply_real, integral_map hY (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  congr 1 with ω
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- Inversion on the integers after the substitution `t = u / √n`: if the characteristic function
of `X 0` is `exp (i t m) χ(t)`, then
`√n · P(Sₙ = k) = (2π)⁻¹ ∫_{-π√n}^{π√n} exp (-i u x) χ(u / √n)ⁿ du` with `x = (k - n m) / √n`. -/
private theorem sqrt_mul_measureReal_sum_eq_integral [IsFiniteMeasure P] {X : ℕ → Ω → ℤ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {m : ℝ} {χ : ℝ → ℂ}
    (hφ : ∀ t, charFun ((P.map (X 0)).map (Int.cast : ℤ → ℝ)) t = cexp (t * m * I) * χ t)
    {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    ((√n * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} : ℝ) : ℂ) = (2 * π : ℂ)⁻¹ *
      ∫ u in -(π * √n)..π * √n, cexp (-(u * ((k - n * m) / √n : ℝ) * I)) * χ (u / √n) ^ n := by
  have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  -- Substitute `t = u / √n` in the inversion formula on the integers.
  have hsub := intervalIntegral.integral_comp_div
    (fun t : ℝ ↦ cexp (-(t * (k - n * m) * I)) * χ t ^ n) (a := -(π * √n)) (b := π * √n) hsn
  rw [neg_div, mul_div_cancel_right₀ _ hsn] at hsub
  rw [Complex.ofReal_mul, hindep.measureReal_sum_range_eq_integral_charFun_pow hident]
  have hint : (∫ u in -(π * √n)..π * √n,
      cexp (-(u * ((k - n * m) / √n : ℝ) * I)) * χ (u / √n) ^ n) =
      ∫ u in -(π * √n)..π * √n, cexp (-(((u / √n : ℝ) : ℂ) * (k - n * m) * I)) *
        χ (u / √n) ^ n := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    push_cast
    ring_nf
  have hφn : (∫ t in -π..π, cexp (-(t * k * I)) *
      charFun ((P.map (X 0)).map (Int.cast : ℤ → ℝ)) t ^ n) =
      ∫ t in -π..π, cexp (-(t * (k - n * m) * I)) * χ t ^ n := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hφ, mul_pow, ← Complex.exp_natCast_mul, ← mul_assoc, ← Complex.exp_add]
    ring_nf
  rw [hint, hsub, hφn, real_smul]
  ring

/-- The standardized variable `(Y - P[Y]) / √Var[Y]` has mean `0` and second moment `1`. -/
private theorem integral_standardized_eq_zero_and_sq_eq_one [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : MemLp Y 2 P) (hV : Var[Y; P] ≠ 0) :
    P[fun ω ↦ (Y ω - P[Y]) / √Var[Y; P]] = 0 ∧
      P[(fun ω ↦ (Y ω - P[Y]) / √Var[Y; P]) ^ 2] = 1 := by
  constructor
  · rw [integral_div, integral_sub (hY.integrable one_le_two) (integrable_const _)]
    simp
  · simp only [Pi.pow_apply, div_pow]
    rw [integral_div, ← variance_eq_integral hY.aestronglyMeasurable.aemeasurable,
      Real.sq_sqrt (variance_nonneg _ _), div_self hV]

/-- The error of the local approximation at `k` is bounded, independently of `k`, by
`(2π)⁻¹ ∫ ‖1_{|u| ≤ π√n} χ(u / √n)ⁿ - charFun (gaussianReal 0 v) u‖ du`. -/
private theorem abs_sqrt_mul_measureReal_sum_sub_gaussianPDFReal_le [IsFiniteMeasure P]
    {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {m : ℝ} {χ : ℝ → ℂ} (hχ : Continuous χ)
    (hφ : ∀ t, charFun ((P.map (X 0)).map (Int.cast : ℤ → ℝ)) t = cexp (t * m * I) * χ t)
    {v : ℝ≥0} (hv : v ≠ 0) {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    |√n * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        gaussianPDFReal 0 v ((k - n * m) / √n)| ≤
      (2 * π)⁻¹ * ∫ u, ‖(Set.Ioc (-(π * √n)) (π * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u -
        charFun (gaussianReal 0 v) u‖ := by
  set x : ℝ := (k - n * m) / √n
  set T := Set.Ioc (-(π * √n)) (π * √n)
  have hT : IntegrableOn (fun u : ℝ ↦ cexp (-(u * x * I)) * χ (u / √n) ^ n) T :=
    (by fun_prop : Continuous fun u : ℝ ↦ cexp (-(u * x * I)) * χ (u / √n) ^ n).integrableOn_Ioc
  have hG : Integrable fun u : ℝ ↦ cexp (-(u * x * I)) * charFun (gaussianReal 0 v) u :=
    (integrable_charFun_gaussianReal 0 hv).norm.mono'
      ((by fun_prop : Continuous fun u : ℝ ↦ cexp (-(u * x * I))).aestronglyMeasurable.mul
        stronglyMeasurable_charFun.aestronglyMeasurable)
      (.of_forall fun u ↦ by simp [Complex.norm_exp])
  have h := sqrt_mul_measureReal_sum_eq_integral hindep hident hφ hn k
  rw [intervalIntegral.integral_of_le (neg_le_self (by positivity)),
    ← integral_indicator measurableSet_Ioc] at h
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, h,
    gaussianPDFReal_eq_integral_cexp_mul_charFun, ← mul_sub,
    ← integral_sub (hT.integrable_indicator measurableSet_Ioc) hG, norm_mul]
  have h2π : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [h2π]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun u ↦ ?_))
  simp only [Set.indicator_mul_right _ (fun u : ℝ ↦ cexp (-(u * x * I))), ← mul_sub, norm_mul]
  simp [Complex.norm_exp]

/-- The characteristic function `ψ` of a standardized variable, rescaled by `σ > 0`, satisfies
`‖ψ(σ v)‖ ≤ exp (-(σ² / 4) v²)` on a window `|v| ≤ δ` with `0 < δ < π`. -/
private theorem exists_norm_charFun_mul_le_exp [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : AEMeasurable Z P) (h0 : P[Z] = 0) (h1 : P[Z ^ 2] = 1) {σ : ℝ} (hσ : 0 < σ) :
    ∃ δ, 0 < δ ∧ δ < π ∧ ∀ v, |v| ≤ δ →
      ‖charFun (P.map Z) (σ * v)‖ ≤ Real.exp (-(σ ^ 2 / 4) * v ^ 2) := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_norm_charFun_le_exp_neg_sq_div_four hZ h0 h1)
  refine ⟨min (ε / (2 * σ)) (π / 2), by positivity,
    (min_le_right _ _).trans_lt (by linarith [pi_pos]),
    fun v hv ↦ ?_⟩
  have hσv : dist (σ * v) 0 < ε := by
    rw [Real.dist_0_eq_abs, abs_mul, abs_of_pos hσ]
    calc σ * |v| ≤ σ * (ε / (2 * σ)) := by gcongr; exact hv.trans (min_le_left _ _)
      _ < ε := by field_simp; linarith
  refine (hball hσv).trans_eq ?_
  ring_nf

/-- The central limit theorem for characteristic functions, rescaled: `ψ(σ u / √n)ⁿ` tends to the
characteristic function `exp (-σ² u² / 2)` of the centred normal law of variance `σ²`. -/
private theorem tendsto_charFun_mul_div_sqrt_pow [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : AEMeasurable Z P) (h0 : P[Z] = 0) (h1 : P[Z ^ 2] = 1) {σ : ℝ} (u : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (P.map Z) (σ * (u / √n)) ^ n) atTop
      (𝓝 (charFun (gaussianReal 0 (σ ^ 2).toNNReal) u)) := by
  rw [charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ)]
  convert tendsto_charFun_inv_sqrt_mul_pow hZ h0 h1 (σ * u) using 3 with n
  · ring_nf
  · push_cast
    ring_nf

/-- **Gnedenko's local limit theorem for integer laws with a finite variance.** Let `X 0, X 1, …`
be independent, identically distributed and integer valued, with the law of `X 0` of maximal span
one and `X 0` square integrable, of mean `m` and variance `σ²`. Then, uniformly in `k : ℤ`,
`√n · P(X 0 + ⋯ + X (n - 1) = k) - (2πσ²)^(-1/2) exp (-(k - n m)² / (2 n σ²)) → 0`; the second
term is the normal density with mean `0` and variance `σ²` at `(k - n m) / √n`. -/
theorem localLimit_lattice_of_memLp [IsProbabilityMeasure P] (X : ℕ → Ω → ℤ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hspan : (P.map (X 0)).HasMaximalSpanOne) (hX : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |√(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
          gaussianPDFReal 0 (Var[fun ω ↦ (X 0 ω : ℝ); P]).toNNReal
            ((k - n * P[fun ω ↦ (X 0 ω : ℝ)]) / √(n : ℝ))| ≤ ε := by
  intro ε hε
  have hV := hspan.variance_pos hX
  set V := Var[fun ω ↦ (X 0 ω : ℝ); P]
  set m := P[fun ω ↦ (X 0 ω : ℝ)]
  have hσ : 0 < √V := Real.sqrt_pos.2 hV
  have hY : AEMeasurable (fun ω ↦ (X 0 ω : ℝ)) P :=
    (measurable_of_countable _).comp_aemeasurable (hident 0).aemeasurable_fst
  -- `Z = (X 0 - m) / σ` is standardized, with characteristic function `ψ`, and `χ(t) = ψ(σ t)`.
  set Z := fun ω ↦ ((X 0 ω : ℝ) - m) / √V
  obtain ⟨hZ0, hZ1⟩ := integral_standardized_eq_zero_and_sq_eq_one hX hV.ne'
  have hZ : AEMeasurable Z P := by fun_prop
  set χ : ℝ → ℂ := fun t ↦ charFun (P.map Z) (√V * t)
  have hχ : Continuous χ := continuous_charFun.comp (continuous_const.mul continuous_id)
  have hφ (t : ℝ) : charFun ((P.map (X 0)).map (Int.cast : ℤ → ℝ)) t =
      cexp (t * m * I) * χ t := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_of_countable _).aemeasurable
      (hident 0).aemeasurable_fst]
    exact charFun_map_eq_cexp_mul_charFun_map_sub_div hY m hσ.ne' t
  have hv : V.toNNReal ≠ 0 := by simpa using hV
  have hlim (u : ℝ) := tendsto_charFun_mul_div_sqrt_pow hZ hZ0 hZ1 (σ := √V) u
  rw [Real.sq_sqrt hV.le] at hlim
  obtain ⟨δ, hδ, hδπ, hsmall⟩ := exists_norm_charFun_mul_le_exp hZ hZ0 hZ1 hσ
  -- Away from the origin, `|χ| = |φ|` is bounded away from one by the span condition.
  obtain ⟨η, hη, hfar⟩ := hspan.exists_lt_one_forall_norm_charFun_le_of_le_abs hδ
  have hfar' (v : ℝ) (h₁ : δ ≤ |v|) (h₂ : |v| ≤ π) : ‖χ v‖ ≤ max η 0 := by
    refine le_max_of_le_left ((hfar v h₁ h₂).trans_eq' ?_)
    rw [hφ, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hcore := tendsto_integral_norm_indicator_Ioc_pow_sub hχ
    (integrable_charFun_gaussianReal 0 hv) hlim hδ hδπ (by positivity) hsmall (le_max_right _ _)
    (max_lt hη one_pos) hfar'
  filter_upwards [(hcore.const_mul (2 * π)⁻¹).eventually (ge_mem_nhds (by simpa using hε)),
    eventually_ne_atTop 0] with n hn hn₀ k
  exact (abs_sqrt_mul_measureReal_sum_sub_gaussianPDFReal_le hindep hident hχ hφ hv hn₀ k).trans hn

end TauCeti.Probability
