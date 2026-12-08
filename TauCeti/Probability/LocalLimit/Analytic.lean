/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence on the central window of a local limit theorem

Fourier-analytic proofs of local limit theorems, for lattice laws as well as for densities,
compare `χ(u / √n)ⁿ`, where `χ` is the characteristic function of a centred summand, with the
characteristic function `g` of the limiting normal law. On the central window `|u| ≤ δ √n` a
Gaussian bound `‖χ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ` dominates the powers by `exp (-c u²)`, so
dominated convergence gives

`∫ ‖1_{|u| ≤ δ√n} χ(u / √n)ⁿ - g(u)‖ du → 0`

as soon as `χ(u / √n)ⁿ → g(u)` almost everywhere. The frequencies outside the window are handled
separately, by bounds specific to the lattice or density case. When `χ` is moreover bounded by
some `η < 1` on `δ ≤ |v| ≤ T`, as for a lattice law of maximal span one with `T = π`, the same
holds on the wider window `|u| ≤ T √n`, since the extra piece contributes at most
`2 T √n ηⁿ → 0`.

## Main results

* `TauCeti.Probability.integrable_norm_indicator_Icc_pow_sub`: the integrand above is
  integrable for each `n`.
* `TauCeti.Probability.tendsto_integral_norm_indicator_Icc_pow_sub`: its integral tends to `0`.
* `TauCeti.Probability.tendsto_integral_norm_indicator_Ioc_pow_sub`: the same on the window
  `|u| ≤ T √n`, given a bound `‖χ‖ ≤ η < 1` on `δ ≤ |v| ≤ T`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, the proof of Theorem 3.5.3.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace TauCeti.Probability

variable {χ g : ℝ → ℂ} {δ c η T : ℝ}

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

/-- If `χ` is measurable with `‖χ v‖ ≤ exp (-c v²)` for `|v| ≤ δ`, where `c > 0`, and `g` is
integrable, then `u ↦ ‖1_{|u| ≤ δ√n} χ(u / √n)ⁿ - g(u)‖` is integrable. -/
theorem integrable_norm_indicator_Icc_pow_sub (hχ : Measurable χ) (hg : Integrable g)
    (hc : 0 < c) (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) (n : ℕ) :
    Integrable fun u ↦ ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator
      (fun u ↦ χ (u / √n) ^ n) u - g u‖ :=
  ((integrable_exp_neg_mul_sq hc).add hg.norm).mono'
    ((((hχ.comp (measurable_id.div_const _)).pow_const n).aestronglyMeasurable.indicator
      measurableSet_Icc).sub hg.1).norm
    (.of_forall fun u ↦ by
      rw [norm_norm]
      exact norm_indicator_Icc_pow_sub_le hsmall n u)

/-- **Dominated convergence on the central window.** Let `χ` be measurable with
`χ(u / √n)ⁿ → g(u)` almost everywhere, for an integrable `g`, and
`‖χ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ`, where `δ, c > 0`. Then
`∫ ‖1_{|u| ≤ δ√n} χ(u / √n)ⁿ - g(u)‖ du → 0`. -/
theorem tendsto_integral_norm_indicator_Icc_pow_sub (hχ : Measurable χ)
    (hg : Integrable g)
    (hlim : ∀ᵐ u ∂volume, Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop (𝓝 (g u)))
    (hδ : 0 < δ) (hc : 0 < c) (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) :
    Tendsto (fun n : ℕ ↦ ∫ u, ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator
      (fun u ↦ χ (u / √n) ^ n) u - g u‖) atTop (𝓝 0) := by
  have hlarge : Tendsto (fun n : ℕ ↦ δ * √(n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hδ
  have key := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun (n : ℕ) u ↦ ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator
      (fun u ↦ χ (u / √n) ^ n) u - g u‖) (f := fun _ ↦ (0 : ℝ))
    (fun u ↦ Real.exp (-c * u ^ 2) + ‖g u‖)
    (.of_forall fun n ↦ (integrable_norm_indicator_Icc_pow_sub hχ hg hc hsmall n).1)
    (.of_forall fun n ↦ .of_forall fun u ↦ ?_)
    ((integrable_exp_neg_mul_sq hc).add hg.norm) ?_
  · simpa using key
  · rw [norm_norm]
    exact norm_indicator_Icc_pow_sub_le hsmall n u
  · -- Eventually `u` lies in the window, where the integrand tends to `‖g u - g u‖ = 0`.
    filter_upwards [hlim] with u hu
    have h := (hu.sub_const (g u)).norm
    rw [sub_self, norm_zero] at h
    refine h.congr' ((hlarge.eventually_ge_atTop |u|).mono fun n hn ↦ ?_)
    simp only [Set.indicator_of_mem (show u ∈ Set.Icc _ _ from abs_le.1 hn)]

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

/-- **Dominated convergence on a lattice window.** Let `χ` be measurable with
`χ(u / √n)ⁿ → g(u)` almost everywhere, for an integrable `g`, with
`‖χ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ`, and `‖χ(v)‖ ≤ η < 1` for `δ ≤ |v| ≤ T`,
where `0 < δ < T` and `c > 0`. Then
`∫ ‖1_{|u| ≤ T√n} χ(u / √n)ⁿ - g(u)‖ du → 0`. -/
theorem tendsto_integral_norm_indicator_Ioc_pow_sub (hχ : Measurable χ)
    (hg : Integrable g)
    (hlim : ∀ᵐ u ∂volume, Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop (𝓝 (g u)))
    (hδ : 0 < δ) (hδT : δ < T) (hc : 0 < c)
    (hsmall : ∀ v, |v| ≤ δ → ‖χ v‖ ≤ Real.exp (-c * v ^ 2)) (hη : η < 1)
    (hfar : ∀ v, δ ≤ |v| → |v| ≤ T → ‖χ v‖ ≤ η) :
    Tendsto (fun n : ℕ ↦ ∫ u, ‖(Set.Ioc (-(T * √n)) (T * √n)).indicator
      (fun u ↦ χ (u / √n) ^ n) u - g u‖) atTop (𝓝 0) := by
  have hη₀ : 0 ≤ η :=
    (norm_nonneg _).trans (hfar δ (abs_of_pos hδ).ge ((abs_of_pos hδ).trans_le hδT.le))
  -- The constant `ηⁿ` on the window `|u| ≤ T √n`, of length `2T √n`, has integral `→ 0`.
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ) * η ^ n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
      (tendsto_self_mul_const_pow_of_lt_one hη₀ hη)
    gcongr
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.sqrt_le_self_iff.2 (.inr (by exact_mod_cast hn))
  have hlim₀ : Tendsto (fun n : ℕ ↦ (∫ u, ‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator
      (fun u ↦ χ (u / √n) ^ n) u - g u‖) + 2 * T * (√n * η ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_integral_norm_indicator_Icc_pow_sub hχ hg hlim hδ hc
      hsmall).add (hsqrt.const_mul (2 * T))
  refine squeeze_zero' (.of_forall fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    ((eventually_ne_atTop 0).mono fun n hn ↦ ?_) hlim₀
  have hA := integrable_norm_indicator_Icc_pow_sub hχ hg hc hsmall n
  have hB : Integrable ((Set.Ioc (-(T * √n)) (T * √n)).indicator fun _ ↦ η ^ n) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  calc _ ≤ ∫ u, (‖(Set.Icc (-(δ * √n)) (δ * √n)).indicator (fun u ↦ χ (u / √n) ^ n) u - g u‖ +
        (Set.Ioc (-(T * √n)) (T * √n)).indicator (fun _ ↦ η ^ n) u) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hA.add hB)
          (.of_forall (norm_indicator_Ioc_pow_sub_le hδT hη₀ hfar hn))
    _ = _ := by
        rw [integral_add hA hB, integral_indicator_const _ measurableSet_Ioc,
          Real.volume_real_Ioc_of_le (neg_le_self (by nlinarith [Real.sqrt_nonneg (n : ℝ)])),
          smul_eq_mul]
        ring

end TauCeti.Probability
