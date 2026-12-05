/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence on the central window of a local limit theorem

Fourier-analytic proofs of local limit theorems, for lattice laws as well as for densities,
compare `χ(u / √n)ⁿ`, where `χ` is the characteristic function of a centred summand, with the
characteristic function `g` of the limiting normal law. On the central window `|u| ≤ δ √n` a
Gaussian bound `‖χ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ` dominates the powers by `exp (-c u²)`, so
dominated convergence gives

`∫ ‖1_{|u| ≤ δ√n} χ(u / √n)ⁿ - g(u)‖ du → 0`

as soon as `χ(u / √n)ⁿ → g(u)` pointwise. The frequencies outside the window are handled
separately, by bounds specific to the lattice or density case.

## Main results

* `TauCeti.Probability.integrable_norm_indicator_Icc_pow_sub`: the integrand above is
  integrable for each `n`.
* `TauCeti.Probability.tendsto_integral_norm_indicator_Icc_pow_sub`: its integral tends to `0`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, the proof of Theorem 3.5.3.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace TauCeti.Probability

variable {χ g : ℝ → ℂ} {δ c : ℝ}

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
`χ(u / √n)ⁿ → g(u)` pointwise, for an integrable `g`, and `‖χ(v)‖ ≤ exp (-c v²)` for `|v| ≤ δ`,
where `δ, c > 0`. Then `∫ ‖1_{|u| ≤ δ√n} χ(u / √n)ⁿ - g(u)‖ du → 0`. -/
theorem tendsto_integral_norm_indicator_Icc_pow_sub (hχ : Measurable χ)
    (hg : Integrable g) (hlim : ∀ u, Tendsto (fun n : ℕ ↦ χ (u / √n) ^ n) atTop (𝓝 (g u)))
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
    ((integrable_exp_neg_mul_sq hc).add hg.norm) (.of_forall fun u ↦ ?_)
  · simpa using key
  · rw [norm_norm]
    exact norm_indicator_Icc_pow_sub_le hsmall n u
  · -- Eventually `u` lies in the window, where the integrand tends to `‖g u - g u‖ = 0`.
    have h := ((hlim u).sub_const (g u)).norm
    rw [sub_self, norm_zero] at h
    refine h.congr' ((hlarge.eventually_ge_atTop |u|).mono fun n hn ↦ ?_)
    simp only [Set.indicator_of_mem (show u ∈ Set.Icc _ _ from abs_le.1 hn)]

end TauCeti.Probability
