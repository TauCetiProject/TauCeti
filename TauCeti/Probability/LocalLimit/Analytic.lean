/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Analytic estimates for local limit theorems

Fourier-analytic proofs of local limit theorems, for lattice laws as well as for densities,
compare `χ(u / √n)ⁿ`, where `χ` is the characteristic function of a centred summand, with the
characteristic function `g` of the limiting normal law. On the central window `|u| ≤ δ √n` a
Gaussian bound `‖χ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ` dominates the powers by `exp (-c u²)`, so
dominated convergence gives

`∫ ‖1_{|u| ≤ δ√n} χ(u / √n)ⁿ - g(u)‖ du → 0`

as soon as `χ(u / √n)ⁿ → g(u)` pointwise. The frequencies outside the window are handled
separately, by bounds specific to the lattice or density case. When `χ` is moreover bounded by
some `η < 1` on `δ ≤ |v| ≤ T`, as for a lattice law of maximal span one with `T = π`, the same
holds on the wider window `|u| ≤ T √n`, since the extra piece contributes at most
`2 T √n ηⁿ → 0`. Both statements are proved for functions `χᵢ` and exponents `Nᵢ → ∞` that vary
along a filter, as needed for the rows of a triangular array.

When the summands have an infinite second moment there is no Gaussian limit to compare with, and
`‖χ(v)‖² ≤ 1 - M v²` holds near `0` for every `M`. Then
`√n ∫_{-T}^{T} ‖χ‖ⁿ ≤ √(2π / M) + 2 T √n ηⁿ`, which is as small as we like for large `n`: this
is how the local probabilities `√n · P(Sₙ = k)` are shown to tend to `0` uniformly in that case.

## Main results

* `TauCeti.Probability.integrable_norm_indicator_Icc_pow_sub`: the integrand above is
  integrable for each `n`.
* `TauCeti.Probability.tendsto_integral_norm_indicator_Icc_pow_sub`: its integral tends to `0`.
* `TauCeti.Probability.tendsto_integral_norm_indicator_Ioc_pow_sub`: the same on the window
  `|u| ≤ T √n`, given a bound `‖χ‖ ≤ η < 1` on `δ ≤ |v| ≤ T`.
* `TauCeti.Probability.integral_norm_pow_le_sqrt_add`: if instead `‖χ(v)‖² ≤ 1 - M v²` for
  `|v| < δ`, then `∫_{-T}^{T} ‖χ‖ⁿ ≤ √(2π / (n M)) + 2 T ηⁿ`.
* `TauCeti.Probability.inv_two_pi_mul_sqrt_mul_sqrt_eq`: for `M = 2 / (π ε²)`, the Gaussian part
  `(2π)⁻¹ √n √(2π / (n M))` of these bounds is `ε / 2`.
* `TauCeti.Probability.integrable_pow_comp_div_sqrt`: `χ(t / √n)ⁿ` is integrable for `n ≥ ν`
  when `‖χ‖ ≤ 1` and `‖χ‖^ν` is integrable.
* `TauCeti.Probability.integrable_of_tendsto_pow_comp_div_sqrt`: the pointwise limit `g` of
  `χ(u / √n)ⁿ` is integrable under the Gaussian bound near `0`.
* `TauCeti.Probability.tendsto_integral_norm_pow_sub`: `∫ ‖χ(u / √n)ⁿ - g(u)‖ du → 0` on the whole
  line, given in addition a bound `‖χ‖ ≤ η < 1` on `δ ≤ |v|` and an integrable power `‖χ‖^ν`.
* `TauCeti.Probability.integral_norm_pow_le_sqrt_add_pow_sub_mul`: the bound of
  `TauCeti.Probability.integral_norm_pow_le_sqrt_add` on the whole line,
  `∫ ‖χ‖ⁿ ≤ √(2π / (n M)) + 2 δ ηⁿ + η^(n - ν) ∫ ‖χ‖^ν`.
* `TauCeti.Probability.integral_norm_pow_le_two_mul_add_pow_mul`: if `‖χ v‖ ≤ 1` for `|v| ≤ δ`, and
  `‖χ v‖ᵐ ≤ q` for `ρ < |v| ≤ δ`, then
  `∫_{-δ}^{δ} ‖χ‖ⁿ ≤ 2 ρ + qᵏ ∫_{-δ}^{δ} ‖χ‖ᵐ` for `n ≥ (k + 1) m`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, the proof of Theorem 3.5.3.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace TauCeti.Probability

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {χ g : ℝ → ℂ} {δ c η T : ℝ}

/-- On the window `|u| ≤ δ √n`, a bound `‖χ v‖ ≤ exp (-c v²)` for `|v| ≤ δ` gives
`‖χ (u / √n) ^ n‖ ≤ exp (-c u²)`. -/
private theorem norm_indicator_Icc_pow_le
    (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) (n : ℕ) (u : ℝ) :
    ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u‖ ≤
      Real.exp (-c * u ^ 2) := by
  by_cases hu : u ∈ Set.Icc (-(δ * √n)) (δ * √n)
  swap
  · rw [Set.indicator_of_notMem hu, norm_zero]
    positivity
  rw [Set.indicator_of_mem hu, norm_pow]
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨h₁, h₂⟩ := hu
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, neg_zero] at h₁ h₂
    simp [le_antisymm h₂ h₁]
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hv : |u / √n| ≤ δ := by
    rw [abs_div, abs_of_pos hsn, div_le_iff₀ hsn]
    exact abs_le.2 hu
  calc ‖χ (u / √n)‖ ^ n ≤ Real.exp (-c * (u / √n) ^ 2) ^ n := by
        gcongr
        exact hsmall _ hv
    _ = Real.exp (-c * u ^ 2) := by
        rw [← Real.exp_natCast_mul, div_pow, Real.sq_sqrt (by positivity)]
        field_simp

/-- The pointwise domination of the central-window integrand by `exp (-c u²) + ‖g u‖`. -/
private theorem norm_indicator_Icc_pow_sub_le
    (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) (n : ℕ) (u : ℝ) :
    ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u - g u‖ ≤
      Real.exp (-c * u ^ 2) + ‖g u‖ :=
  (norm_sub_le _ _).trans (add_le_add_left (norm_indicator_Icc_pow_le hsmall n u) _)

/-- If `χ` is almost everywhere measurable, then so is `u ↦ χ(u / √n)ⁿ` for every `n`. -/
private theorem aemeasurable_pow_comp_div_sqrt (hχ : AEMeasurable χ) (n : ℕ) :
    AEMeasurable fun u : ℝ ↦ χ (u / √n) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hsn : (√(n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
  simpa only [Function.comp_def, smul_eq_mul, inv_mul_eq_div] using
    (hχ.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hsn)).pow_const n

/-- If `χ` is almost everywhere measurable with `‖χ v‖ ≤ exp (-c v²)` for `|v| ≤ δ`, where `c > 0`,
and `g` is integrable, then `u ↦ ‖1_{|u| ≤ δ√n} χ(u / √n)ⁿ - g(u)‖` is integrable. -/
theorem integrable_norm_indicator_Icc_pow_sub (hχ : AEMeasurable χ) (hg : Integrable g)
    (hc : 0 < c) (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) (n : ℕ) :
    Integrable fun u ↦ ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator
      (fun u ↦ χ (u / √n) ^ n) u - g u‖ :=
  ((integrable_exp_neg_mul_sq hc).add hg.norm).mono'
    (((aemeasurable_pow_comp_div_sqrt hχ n).aestronglyMeasurable.indicator
      measurableSet_Icc).sub hg.1).norm
    (.of_forall fun u ↦ by
      rw [norm_norm]
      exact norm_indicator_Icc_pow_sub_le hsmall n u)

/-- **Dominated convergence on the central window.** Let `χ i` be functions, eventually almost
everywhere measurable, and `N i → ∞` along a countably generated filter, with
`χᵢ(u / √Nᵢ)^Nᵢ → g(u)` for almost every `u`, for an integrable `g`, and eventually
`‖χᵢ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ`, where `δ, c > 0`. Then
`∫ ‖1_{|u| ≤ δ√Nᵢ} χᵢ(u / √Nᵢ)^Nᵢ - g(u)‖ du → 0`. The case of one function `χ` is `χ i = χ`,
`N = id`. -/
theorem tendsto_integral_norm_indicator_Icc_pow_sub [l.IsCountablyGenerated] {χ : ι → ℝ → ℂ}
    (hN : Tendsto N l atTop) (hχ : ∀ᶠ i in l, AEMeasurable (χ i)) (hg : Integrable g)
    (hlim : ∀ᵐ u, Tendsto (fun i ↦ χ i (u / √(N i)) ^ N i) l (𝓝 (g u))) (hδ : 0 < δ) (hc : 0 < c)
    (hsmall : ∀ᶠ i in l, ∀ v, |v| ≤ δ → ‖χ i v‖ ≤ Real.exp (-c * v ^ 2)) :
    Tendsto (fun i ↦ ∫ u, ‖(Set.Icc (-(δ * √(N i))) (δ * √(N i))).indicator
      (fun u ↦ χ i (u / √(N i)) ^ N i) u - g u‖) l (𝓝 0) := by
  have hlarge : Tendsto (fun i ↦ δ * √(N i : ℝ)) l atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)).const_mul_atTop hδ
  have key := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := l)
    (F := fun i u ↦ ‖(Set.Icc (-(δ * √(N i))) (δ * √(N i))).indicator
      (fun u ↦ χ i (u / √(N i)) ^ N i) u - g u‖) (f := fun _ ↦ (0 : ℝ))
    (fun u ↦ Real.exp (-c * u ^ 2) + ‖g u‖)
    ((hχ.and hsmall).mono fun i hi ↦
      (integrable_norm_indicator_Icc_pow_sub hi.1 hg hc hi.2 (N i)).1)
    (hsmall.mono fun i hi ↦ .of_forall fun u ↦ ?_)
    ((integrable_exp_neg_mul_sq hc).add hg.norm) (hlim.mono fun u hu ↦ ?_)
  · simpa using key
  · rw [norm_norm]
    exact norm_indicator_Icc_pow_sub_le hi (N i) u
  · -- Eventually `u` lies in the window, where the integrand tends to `‖g u - g u‖ = 0`.
    have h := (hu.sub_const (g u)).norm
    rw [sub_self, norm_zero] at h
    refine h.congr' ((hlarge.eventually_ge_atTop |u|).mono fun i hi ↦ ?_)
    simp only [Set.indicator_of_mem (show u ∈ Set.Icc _ _ from abs_le.1 hi)]

/-- The pointwise comparison between the windows `|u| ≤ T √n` and `|u| ≤ δ √n`. -/
private theorem norm_indicator_Ioc_pow_sub_le (hδT : δ < T)
    (hη₀ : 0 ≤ η) (hfar : ∀ v, δ ≤ |v| → |v| ≤ T → ‖χ v‖ ≤ η) {n : ℕ} (hn : n ≠ 0) (u : ℝ) :
    ‖(Set.Ioc (-(T * √n)) (T * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u - g u‖ ≤
      ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u - g u‖ +
        (Set.Ioc (-(T * √n)) (T * √n)).indicator (fun _ ↦ η ^ n) u := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by positivity)
  by_cases hT : u ∈ Set.Ioc (-(T * √n)) (T * √n)
  · by_cases hS : u ∈ Set.Icc (-(δ * √n)) (δ * √n)
    · rw [Set.indicator_of_mem hT, Set.indicator_of_mem hS, Set.indicator_of_mem hT]
      linarith [pow_nonneg hη₀ n]
    · rw [Set.indicator_of_mem hT, Set.indicator_of_notMem hS, Set.indicator_of_mem hT, zero_sub,
        norm_neg]
      have hv : δ ≤ |u / √n| ∧ |u / √n| ≤ T := by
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

/-- **Dominated convergence on a lattice window.** Let `χ i` be functions, eventually almost
everywhere measurable, and `N i → ∞` along a countably generated filter, with
`χᵢ(u / √Nᵢ)^Nᵢ → g(u)` for almost every `u`, for an integrable `g`, and eventually
`‖χᵢ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ`, and `‖χᵢ(v)‖ ≤ η < 1` for `δ ≤ |v| ≤ T`, where
`0 < δ < T` and `c > 0`. Then
`∫ ‖1_{|u| ≤ T√Nᵢ} χᵢ(u / √Nᵢ)^Nᵢ - g(u)‖ du → 0`. The case of one function `χ` is `χ i = χ`,
`N = id`. -/
theorem tendsto_integral_norm_indicator_Ioc_pow_sub [l.IsCountablyGenerated] {χ : ι → ℝ → ℂ}
    (hN : Tendsto N l atTop) (hχ : ∀ᶠ i in l, AEMeasurable (χ i)) (hg : Integrable g)
    (hlim : ∀ᵐ u, Tendsto (fun i ↦ χ i (u / √(N i)) ^ N i) l (𝓝 (g u)))
    (hδ : 0 < δ) (hδT : δ < T) (hc : 0 < c)
    (hsmall : ∀ᶠ i in l, ∀ v, |v| ≤ δ → ‖χ i v‖ ≤ Real.exp (-c * v ^ 2)) (hη : η < 1)
    (hfar : ∀ᶠ i in l, ∀ v, δ ≤ |v| → |v| ≤ T → ‖χ i v‖ ≤ η) :
    Tendsto (fun i ↦ ∫ u, ‖(Set.Ioc (-(T * √(N i))) (T * √(N i))).indicator
      (fun u ↦ χ i (u / √(N i)) ^ N i) u - g u‖) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hη₀ : 0 ≤ η := by
    obtain ⟨i, hi⟩ := hfar.exists
    exact (norm_nonneg _).trans (hi δ (abs_of_pos hδ).ge ((abs_of_pos hδ).trans_le hδT.le))
  -- The constant `η^N` on the window `|u| ≤ T √N`, of length `2T √N`, has integral `→ 0`.
  have hsqrt := (tendsto_sqrt_mul_pow_of_lt_one hη₀ hη).comp hN
  have hlim₀ : Tendsto (fun i ↦ (∫ u, ‖(Set.Icc (-(δ * √(N i))) (δ * √(N i))).indicator
      (fun u ↦ χ i (u / √(N i)) ^ N i) u - g u‖) + 2 * T * (√(N i) * η ^ N i)) l (𝓝 0) := by
    simpa using (tendsto_integral_norm_indicator_Icc_pow_sub hN hχ hg hlim hδ hc
      hsmall).add (hsqrt.const_mul (2 * T))
  refine squeeze_zero' (.of_forall fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_ hlim₀
  filter_upwards [hN.eventually_ne_atTop 0, hχ, hsmall, hfar] with i hn hχi hsi hfi
  have hA := integrable_norm_indicator_Icc_pow_sub hχi hg hc hsi (N i)
  have hB : Integrable ((Set.Ioc (-(T * √(N i))) (T * √(N i))).indicator fun _ ↦ η ^ N i) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  calc _ ≤ ∫ u, (‖(Set.Icc (-(δ * √(N i))) (δ * √(N i))).indicator
          (fun u ↦ χ i (u / √(N i)) ^ N i) u - g u‖ +
        (Set.Ioc (-(T * √(N i))) (T * √(N i))).indicator (fun _ ↦ η ^ N i) u) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hA.add hB)
          (.of_forall (norm_indicator_Ioc_pow_sub_le hδT hη₀ hfi hn))
    _ = _ := by
        rw [integral_add hA hB, integral_indicator_const _ measurableSet_Ioc,
          Real.volume_real_Ioc_of_le (neg_le_self (by nlinarith [Real.sqrt_nonneg (N i : ℝ)])),
          smul_eq_mul]
        ring

/-- **The bound behind the local limit theorem with an infinite second moment.** Let `χ` be
measurable, with `‖χ v‖ ^ 2 ≤ 1 - M v²` for `|v| < δ` and `‖χ v‖ ≤ η` for `δ ≤ |v| ≤ T`, where
`M > 0` and `η ≥ 0`. Then for `n ≥ 1`, `∫_{-T}^{T} ‖χ v‖ⁿ dv ≤ √(2π / (n M)) + 2 T ηⁿ`. -/
theorem integral_norm_pow_le_sqrt_add {M : ℝ} (hχ : Measurable χ) (hM : 0 < M) (hT : 0 ≤ T)
    (hη : 0 ≤ η) (hsmall : ∀ v, |v| < δ → M * v ^ 2 ≤ 1 - ‖χ v‖ ^ 2)
    (hfar : ∀ v, δ ≤ |v| → |v| ≤ T → ‖χ v‖ ≤ η) {n : ℕ} (hn : n ≠ 0) :
    ∫ v in -T..T, ‖χ v‖ ^ n ≤ √(2 * Real.pi / (n * M)) + 2 * T * η ^ n := by
  have hb : 0 < n * M / 2 := by positivity
  -- Pointwise, `‖χ v‖ⁿ ≤ exp (-(n M / 2) v²)` near `0`, as `1 - x ≤ exp (-x)`, and `≤ ηⁿ` away.
  have hpt (v : ℝ) (hv : |v| ≤ T) : ‖χ v‖ ^ n ≤ Real.exp (-(n * M / 2) * v ^ 2) + η ^ n := by
    rcases lt_or_ge |v| δ with hvδ | hvδ
    · have h1 : ‖χ v‖ ≤ Real.exp (-(M / 2) * v ^ 2) := by
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 ?_
        rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (-(M / 2) * v ^ 2) = -(M * v ^ 2) by
          push_cast; ring]
        linarith [Real.add_one_le_exp (-(M * v ^ 2)), hsmall v hvδ]
      calc _ ≤ Real.exp (-(M / 2) * v ^ 2) ^ n := pow_le_pow_left₀ (norm_nonneg _) h1 n
        _ = Real.exp (-(n * M / 2) * v ^ 2) := by rw [← Real.exp_natCast_mul]; ring_nf
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · exact (pow_le_pow_left₀ (norm_nonneg _) (hfar v hvδ hv) n).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hexp : Continuous fun v : ℝ ↦ Real.exp (-(n * M / 2) * v ^ 2) := by fun_prop
  have hg := (hexp.add (continuous_const (y := η ^ n))).intervalIntegrable (μ := volume) (-T) T
  have hf : IntervalIntegrable (fun v ↦ ‖χ v‖ ^ n) volume (-T) T := by
    refine hg.mono_fun' (by fun_prop) ((ae_restrict_iff' measurableSet_uIoc).2
      (.of_forall fun v hv ↦ ?_))
    rw [Set.uIoc_of_le (neg_le_self hT)] at hv
    simp only [Pi.add_apply, norm_pow, norm_norm]
    exact hpt v (abs_le.2 ⟨hv.1.le, hv.2⟩)
  calc ∫ v in -T..T, ‖χ v‖ ^ n
      ≤ ∫ v in -T..T, (Real.exp (-(n * M / 2) * v ^ 2) + η ^ n) :=
        intervalIntegral.integral_mono_on (neg_le_self hT) hf hg
          fun v hv ↦ hpt v (abs_le.2 hv)
    _ = (∫ v in -T..T, Real.exp (-(n * M / 2) * v ^ 2)) + 2 * T * η ^ n := by
        rw [intervalIntegral.integral_add (hexp.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ ≤ √(2 * Real.pi / (n * M)) + 2 * T * η ^ n := by
        gcongr
        rw [intervalIntegral.integral_of_le (neg_le_self hT),
          show 2 * Real.pi / (n * M) = Real.pi / (n * M / 2) by field_simp, ← integral_gaussian]
        exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)

/-- The Gaussian part of the bound with an infinite second moment: for `M = 2 / (π ε²)`,
`(2π)⁻¹ √n √(2π / (n M)) = ε / 2`. -/
theorem inv_two_pi_mul_sqrt_mul_sqrt_eq {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : n ≠ 0) :
    (2 * Real.pi)⁻¹ * (√(n : ℝ) * √(2 * Real.pi / (n * (2 / (Real.pi * ε ^ 2))))) = ε / 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [← Real.sqrt_mul (Nat.cast_nonneg _),
    show (n : ℝ) * (2 * Real.pi / (n * (2 / (Real.pi * ε ^ 2)))) = (Real.pi * ε) ^ 2 by
      field_simp,
    Real.sqrt_sq (by positivity)]
  field_simp

/-! ### Estimates on the whole line -/

/-- For `ν ≤ n`, the powers `χ(t / √n)ⁿ` are integrable when `‖χ‖ ≤ 1` and `‖χ‖^ν` is
integrable. -/
theorem integrable_pow_comp_div_sqrt (hχ : Measurable χ) (hχ1 : ∀ v, ‖χ v‖ ≤ 1) {ν n : ℕ}
    (hν : Integrable fun v ↦ ‖χ v‖ ^ ν) (hνn : ν ≤ n) :
    Integrable fun t ↦ χ (t / √(n : ℝ)) ^ n := by
  have hn : √(n : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (Nat.cast_pos.2 ((Nat.pos_of_ne_zero
      (ne_zero_of_integrable_norm_pow Real.volume_univ hν)).trans_le hνn))).ne'
  refine (hν.comp_div hn).mono'
    ((hχ.comp (measurable_id.div_const _)).pow_const n).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) (hχ1 _) hνn

/-- Outside a window, `‖z‖ ≤ η` gives `‖z‖ⁿ ≤ η^(n - ν) ‖z‖^ν` for `ν ≤ n`. -/
private theorem norm_pow_le_pow_sub_mul {z : ℂ} (hz : ‖z‖ ≤ η) {ν n : ℕ} (hνn : ν ≤ n) :
    ‖z‖ ^ n ≤ η ^ (n - ν) * ‖z‖ ^ ν := by
  calc ‖z‖ ^ n = ‖z‖ ^ (n - ν) * ‖z‖ ^ ν := by rw [← pow_add, Nat.sub_add_cancel hνn]
    _ ≤ η ^ (n - ν) * ‖z‖ ^ ν := by gcongr

/-- The pointwise comparison between the whole line and the window `|u| ≤ δ √n`. -/
private theorem norm_pow_sub_le_indicator (hη : 0 ≤ η) (hfar : ∀ v, δ ≤ |v| → ‖χ v‖ ≤ η)
    {ν n : ℕ} (hνn : ν ≤ n) (hsn : 0 < √(n : ℝ)) (u : ℝ) :
    ‖χ (u / √n) ^ n - g u‖ ≤
      ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u - g u‖ +
        η ^ (n - ν) * ‖χ (u / √n)‖ ^ ν := by
  by_cases hu : u ∈ Set.Icc (-(δ * √n)) (δ * √n)
  · rw [Set.indicator_of_mem hu]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hη _) (by positivity))
  have hv : δ ≤ |u / √n| := by
    rw [abs_div, abs_of_pos hsn, le_div_iff₀ hsn]
    by_contra h
    exact hu (abs_le.1 (not_le.1 h).le)
  rw [Set.indicator_of_notMem hu, zero_sub, norm_neg, add_comm]
  calc ‖χ (u / √n) ^ n - g u‖ ≤ ‖χ (u / √n) ^ n‖ + ‖g u‖ := norm_sub_le _ _
    _ ≤ η ^ (n - ν) * ‖χ (u / √n)‖ ^ ν + ‖g u‖ := by
        rw [norm_pow]
        exact add_le_add_left (norm_pow_le_pow_sub_mul (hfar _ hv) hνn) _

/-- If `χ` is measurable with `‖χ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ`, where `δ, c > 0`, and
`χ(u / √n)ⁿ → g(u)` pointwise, then `‖g(u)‖ ≤ exp (-c u²)`, so `g` is integrable. -/
theorem integrable_of_tendsto_pow_comp_div_sqrt (hχ : Measurable χ)
    (hlim : ∀ u, Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop (𝓝 (g u))) (hδ : 0 < δ)
    (hc : 0 < c) (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) : Integrable g := by
  have hlarge : Tendsto (fun n : ℕ ↦ δ * √(n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hδ
  refine (integrable_exp_neg_mul_sq hc).mono'
    (aestronglyMeasurable_of_tendsto_ae (f := fun (n : ℕ) u ↦ χ (u / √n) ^ n) atTop
      (fun n ↦ ((hχ.comp (measurable_id.div_const _)).pow_const n).aestronglyMeasurable)
      (.of_forall hlim))
    (.of_forall fun u ↦ le_of_tendsto (hlim u).norm ?_)
  filter_upwards [hlarge.eventually_ge_atTop |u|] with n hn
  have h := norm_indicator_Icc_pow_le hsmall n u
  rwa [Set.indicator_of_mem (abs_le.1 hn)] at h

/-- The case `δ > 0` and `g` integrable of `tendsto_integral_norm_pow_sub`. -/
private theorem tendsto_integral_norm_pow_sub_of_pos {ν : ℕ} (hχ : Measurable χ)
    (hν : Integrable fun v ↦ ‖χ v‖ ^ ν) (hg : Integrable g)
    (hlim : ∀ u, Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop (𝓝 (g u))) (hδ : 0 < δ)
    (hc : 0 < c) (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) (hη : η < 1)
    (hfar : ∀ v, δ ≤ |v| → ‖χ v‖ ≤ η) :
    Tendsto (fun n : ℕ ↦ ∫ u, ‖χ (u / √n) ^ n - g u‖) atTop (𝓝 0) := by
  wlog hη₀ : 0 < η generalizing η
  · exact this (η := max η (1 / 2)) (max_lt hη (by norm_num))
      (fun v hv ↦ (hfar v hv).trans (le_max_left _ _)) (by positivity)
  set C := ∫ v, ‖χ v‖ ^ ν
  -- `√n η^(n - ν) C = (η^ν)⁻¹ √n ηⁿ C → 0`.
  have htail : Tendsto (fun n : ℕ ↦ (η ^ ν)⁻¹ * (√(n : ℝ) * η ^ n) * C) atTop (𝓝 0) := by
    simpa using ((tendsto_sqrt_mul_pow_of_lt_one hη₀.le hη).const_mul (η ^ ν)⁻¹).mul_const C
  have hmain := (tendsto_integral_norm_indicator_Icc_pow_sub (χ := fun _ ↦ χ) tendsto_id
    (.of_forall fun _ ↦ hχ.aemeasurable) hg (.of_forall hlim) hδ hc
    (.of_forall fun _ ↦ hsmall)).add htail
  rw [zero_add] at hmain
  refine squeeze_zero' (.of_forall fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (max ν 1)).mono fun n hn ↦ ?_) hmain
  have hνn : ν ≤ n := (le_max_left _ _).trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hA := integrable_norm_indicator_Icc_pow_sub hχ.aemeasurable hg hc hsmall n
  have hB : Integrable fun u ↦ η ^ (n - ν) * ‖χ (u / √n)‖ ^ ν :=
    (hν.comp_div hsn.ne').const_mul _
  calc ∫ u, ‖χ (u / √n) ^ n - g u‖
      ≤ ∫ u, (‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u - g u‖ +
          η ^ (n - ν) * ‖χ (u / √n)‖ ^ ν) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hA.add hB)
          (.of_forall (norm_pow_sub_le_indicator hη₀.le hfar hνn hsn))
    _ = (∫ u, ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u - g u‖) +
          (η ^ ν)⁻¹ * (√n * η ^ n) * C := by
        rw [integral_add hA hB, integral_const_mul,
          Measure.integral_comp_div (fun v ↦ ‖χ v‖ ^ ν), abs_of_pos hsn, smul_eq_mul,
          pow_sub₀ _ hη₀.ne' hνn]
        ring

/-- **Dominated convergence on the whole line.** Let `χ` be measurable with
`χ(u / √n)ⁿ → g(u)` pointwise, `‖χ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ`, where `c > 0`, and
`‖χ(v)‖ ≤ η < 1` for `δ ≤ |v|`, and let `‖χ‖^ν` be integrable for some `ν`. Then
`∫ ‖χ(u / √n)ⁿ - g(u)‖ du → 0`. -/
theorem tendsto_integral_norm_pow_sub {ν : ℕ} (hχ : Measurable χ)
    (hν : Integrable fun v ↦ ‖χ v‖ ^ ν)
    (hlim : ∀ u, Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop (𝓝 (g u))) (hc : 0 < c)
    (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) (hη : η < 1)
    (hfar : ∀ v, δ ≤ |v| → ‖χ v‖ ≤ η) :
    Tendsto (fun n : ℕ ↦ ∫ u, ‖χ (u / √n) ^ n - g u‖) atTop (𝓝 0) := by
  rcases lt_or_ge 0 δ with hδ | hδ
  · exact tendsto_integral_norm_pow_sub_of_pos hχ hν
      (integrable_of_tendsto_pow_comp_div_sqrt hχ hlim hδ hc hsmall) hlim hδ hc hsmall hη hfar
  -- For `δ ≤ 0`, `‖χ‖ ≤ m := max η (1 / 2)` everywhere, which gives the Gaussian bound on
  -- `|v| ≤ 1` with `c' = -log m`.
  set m := max η (1 / 2)
  have hm : 0 < m := lt_max_of_lt_right (by norm_num)
  have hm1 : m < 1 := max_lt hη (by norm_num)
  have hle (v : ℝ) : ‖χ v‖ ≤ m :=
    (hfar v (hδ.trans (abs_nonneg v))).trans (le_max_left _ _)
  have hc' : 0 < -Real.log m := neg_pos.2 (Real.log_neg hm hm1)
  have hsmall' (v : ℝ) (hv : |v| ≤ 1) : ‖χ v‖ ≤ Real.exp (-(-Real.log m) * v ^ 2) := by
    have hv2 : v ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one v).2 hv
    refine (hle v).trans ((Real.exp_log hm).symm.le.trans (Real.exp_le_exp.2 ?_))
    nlinarith [Real.log_neg hm hm1]
  exact tendsto_integral_norm_pow_sub_of_pos hχ hν
    (integrable_of_tendsto_pow_comp_div_sqrt hχ hlim one_pos hc' hsmall') hlim one_pos hc'
    hsmall' hm1 fun v _ ↦ hle v

/-- **The bound with an infinite second moment.** Let `χ` be measurable with
`‖χ v‖² ≤ 1 - M v²` for `|v| < δ`, `‖χ v‖ ≤ η` for `δ ≤ |v|`, and `‖χ‖^ν` integrable. Then for
`ν ≤ n`,
`∫ ‖χ‖ⁿ ≤ √(2π / (n M)) + 2 δ ηⁿ + η^(n - ν) ∫ ‖χ‖^ν`. -/
theorem integral_norm_pow_le_sqrt_add_pow_sub_mul {M : ℝ} {ν n : ℕ} (hχ : Measurable χ)
    (hM : 0 < M) (hδ : 0 ≤ δ)
    (hsmall : ∀ v, |v| < δ → M * v ^ 2 ≤ 1 - ‖χ v‖ ^ 2) (hfar : ∀ v, δ ≤ |v| → ‖χ v‖ ≤ η)
    (hν : Integrable fun v ↦ ‖χ v‖ ^ ν) (hνn : ν ≤ n) :
    ∫ v, ‖χ v‖ ^ n ≤
      √(2 * Real.pi / (n * M)) + 2 * δ * η ^ n + η ^ (n - ν) * ∫ v, ‖χ v‖ ^ ν := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (hfar δ (le_abs_self δ))
  by_cases hn' : Integrable fun v ↦ ‖χ v‖ ^ n
  swap
  · rw [integral_undef hn']
    exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hδ)
      (pow_nonneg hη n))) (mul_nonneg (pow_nonneg hη _) (integral_nonneg fun _ ↦ by positivity))
  have hn : n ≠ 0 := ne_zero_of_integrable_norm_pow Real.volume_univ hn'
  have hA : Integrable ((Set.Ioc (-δ) δ).indicator fun v ↦ ‖χ v‖ ^ n) :=
    hn'.indicator measurableSet_Ioc
  have hB : Integrable fun v ↦ η ^ (n - ν) * ‖χ v‖ ^ ν := hν.const_mul _
  have hpt (v : ℝ) : ‖χ v‖ ^ n ≤
      (Set.Ioc (-δ) δ).indicator (fun v ↦ ‖χ v‖ ^ n) v + η ^ (n - ν) * ‖χ v‖ ^ ν := by
    by_cases hv : v ∈ Set.Ioc (-δ) δ
    · rw [Set.indicator_of_mem hv]
      exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hη _) (by positivity))
    rw [Set.indicator_of_notMem hv, zero_add]
    refine norm_pow_le_pow_sub_mul (hfar v ?_) hνn
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
    rcases hv with h | h
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · exact h.le.trans (le_abs_self v)
  calc ∫ v, ‖χ v‖ ^ n
      ≤ ∫ v, ((Set.Ioc (-δ) δ).indicator (fun v ↦ ‖χ v‖ ^ n) v + η ^ (n - ν) * ‖χ v‖ ^ ν) :=
        integral_mono hn' (hA.add hB) hpt
    _ = (∫ v in -δ..δ, ‖χ v‖ ^ n) + η ^ (n - ν) * ∫ v, ‖χ v‖ ^ ν := by
        rw [integral_add hA hB, integral_indicator measurableSet_Ioc, integral_const_mul,
          intervalIntegral.integral_of_le (neg_le_self hδ)]
    _ ≤ _ := add_le_add_left (integral_norm_pow_le_sqrt_add hχ hM hδ hη hsmall
        (fun v h₁ _ ↦ hfar v h₁) hn) _

/-- The pointwise bound behind `integral_norm_pow_le_two_mul_add_pow_mul`: for `|v| ≤ δ`, `‖χ v‖ⁿ`
is at most `1` if `|v| ≤ ρ`, and at most `qᵏ ‖χ v‖ᵐ` if not. -/
private theorem norm_pow_le_indicator_add_pow_mul {ρ q : ℝ} {k m n : ℕ}
    (hχ1 : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ 1) (hq : 0 ≤ q) (hkn : (k + 1) * m ≤ n)
    (hle : ∀ v, |v| ≤ δ → ρ < |v| → ‖χ v‖ ^ m ≤ q) {v : ℝ} (hv : |v| ≤ δ) :
    ‖χ v‖ ^ n ≤ (Set.Icc (-ρ) ρ).indicator 1 v + q ^ k * ‖χ v‖ ^ m := by
  by_cases hv' : v ∈ Set.Icc (-ρ) ρ
  · rw [Set.indicator_of_mem hv', Pi.one_apply]
    exact (pow_le_one₀ (norm_nonneg _) (hχ1 v hv)).trans (le_add_of_nonneg_right (by positivity))
  · rw [Set.indicator_of_notMem hv', zero_add]
    rw [Set.mem_Icc, ← abs_le, not_le] at hv'
    calc ‖χ v‖ ^ n ≤ ‖χ v‖ ^ ((k + 1) * m) :=
          pow_le_pow_of_le_one (norm_nonneg _) (hχ1 v hv) hkn
      _ = (‖χ v‖ ^ m) ^ k * ‖χ v‖ ^ m := by ring
      _ ≤ q ^ k * ‖χ v‖ ^ m := by
          gcongr
          exact hle v hv hv'

/-- **The bound by a smaller power.** Suppose that `‖χ v‖ ≤ 1` whenever `|v| ≤ δ`, and that
`‖χ v‖ᵐ ≤ q` whenever `ρ < |v| ≤ δ`, where `ρ, q, δ ≥ 0`. Then for `n ≥ (k + 1) m`,
`∫_{-δ}^{δ} ‖χ‖ⁿ ≤ 2 ρ + qᵏ ∫_{-δ}^{δ} ‖χ‖ᵐ`. The first term bounds the part `|v| ≤ ρ`. The
function `χ` need not be measurable: if `‖χ‖ⁿ` is not integrable on `[-δ, δ]`, its integral is `0`
in Lean. -/
theorem integral_norm_pow_le_two_mul_add_pow_mul {ρ q : ℝ} {k m n : ℕ}
    (hχ1 : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ 1) (hρ : 0 ≤ ρ) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hkn : (k + 1) * m ≤ n) (hle : ∀ v, |v| ≤ δ → ρ < |v| → ‖χ v‖ ^ m ≤ q) :
    ∫ v in -δ..δ, ‖χ v‖ ^ n ≤ 2 * ρ + q ^ k * ∫ v in -δ..δ, ‖χ v‖ ^ m := by
  have hind : Integrable ((Set.Icc (-ρ) ρ).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hI : 0 ≤ ∫ v in -δ..δ, ‖χ v‖ ^ m :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
  by_cases hn : IntervalIntegrable (fun v ↦ ‖χ v‖ ^ n) volume (-δ) δ
  swap
  · rw [intervalIntegral.integral_undef hn]
    positivity
  -- `‖χ‖ᵐ` is a power of `‖χ‖ⁿ`, so it is measurable too, and it is bounded.
  have hm : IntervalIntegrable (fun v ↦ ‖χ v‖ ^ m) volume (-δ) δ := by
    rcases eq_or_ne n 0 with rfl | hn0
    · obtain rfl : m = 0 := by simpa using hkn
      exact hn
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_
      (ae_restrict_of_forall_mem measurableSet_uIoc fun v hv ↦ ?_)
    swap
    · rw [Set.uIoc_of_le (by linarith)] at hv
      simpa using pow_le_one₀ (norm_nonneg _) (hχ1 v (abs_le.2 ⟨hv.1.le, hv.2⟩))
    refine (hn.def'.aestronglyMeasurable.aemeasurable.pow_const
      ((n : ℝ)⁻¹ * m)).aestronglyMeasurable.congr (.of_forall fun v ↦ ?_)
    simp only [Real.rpow_mul (pow_nonneg (norm_nonneg (χ v)) n), Real.rpow_natCast,
      Real.pow_rpow_inv_natCast (norm_nonneg _) hn0]
  calc ∫ v in -δ..δ, ‖χ v‖ ^ n
      ≤ ∫ v in -δ..δ, ((Set.Icc (-ρ) ρ).indicator 1 v + q ^ k * ‖χ v‖ ^ m) :=
        intervalIntegral.integral_mono_on (by linarith) hn
          (hind.intervalIntegrable.add (hm.const_mul _)) fun v hv ↦
            norm_pow_le_indicator_add_pow_mul hχ1 hq hkn hle (abs_le.2 hv)
    _ = (∫ v in -δ..δ, (Set.Icc (-ρ) ρ).indicator 1 v) +
          q ^ k * ∫ v in -δ..δ, ‖χ v‖ ^ m := by
        rw [intervalIntegral.integral_add hind.intervalIntegrable (hm.const_mul _),
          intervalIntegral.integral_const_mul]
    _ ≤ 2 * ρ + q ^ k * ∫ v in -δ..δ, ‖χ v‖ ^ m := by
        gcongr
        rw [intervalIntegral.integral_of_le (by linarith)]
        refine (setIntegral_le_integral hind
          (ae_of_all _ (Set.indicator_nonneg fun _ _ ↦ zero_le_one))).trans_eq ?_
        rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith)]
        ring

end TauCeti.Probability
