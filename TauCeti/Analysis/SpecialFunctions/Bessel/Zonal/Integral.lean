/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Sphere
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Radial integrals of the zonal Bessel functions

The zonal Bessel functions `Ω_n` of `ℝⁿ` (`TauCeti.besselZonal`) in the dimensions `n` and `n + 2`
are related by the ladder `(rⁿ Ω_{n+2}(λ, r))' = n r^{n-1} Ω_n(λ, r)`, `n ≥ 1`. This file
integrates it: over `(0, r)`, and against the tail integrals `∫_t^∞ f(s) ds` of a function `f`.

## Main results

* `TauCeti.mul_integral_pow_mul_besselZonal`: for `n ≥ 1`, every complex `λ` and every real `r`,
  `n ∫₀^r t^{n-1} Ω_n(λ, t) dt = rⁿ Ω_{n+2}(λ, r)`.
* `TauCeti.integrableOn_and_integral_besselZonal_smul_integral_Ioi`: for `n ≥ 1`, real `λ` and
  `sⁿ f(s)` integrable on `(0, ∞)`, the function `t^{n-1} Ω_n(λ, t) ∫_t^∞ f(s) ds` is integrable on
  `(0, ∞)`, and `n` times its integral is `∫₀^∞ sⁿ Ω_{n+2}(λ, s) f(s) ds`.
-/

public section

open Complex MeasureTheory Set

namespace TauCeti

/-- For `n ≥ 1`, every complex `λ` and every real `r`,
`n ∫₀^r t^{n-1} Ω_n(λ, t) dt = rⁿ Ω_{n+2}(λ, r)`. -/
theorem mul_integral_pow_mul_besselZonal {n : ℕ} (hn : n ≠ 0) (lam : ℂ) (r : ℝ) :
    n * ∫ t in (0 : ℝ)..r, (t : ℂ) ^ (n - 1) * besselZonal n lam t =
      (r : ℂ) ^ n * besselZonal (n + 2) lam r := by
  have hc : Continuous fun t : ℝ ↦ n * (t : ℂ) ^ (n - 1) * besselZonal n lam t :=
    (by fun_prop : Continuous fun t : ℝ ↦ n * (t : ℂ) ^ (n - 1)).mul
      (contDiff_besselZonal n lam).continuous
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_pow_mul_besselZonal hn lam t) (hc.intervalIntegrable 0 r)
  simp only [mul_assoc, intervalIntegral.integral_const_mul] at h
  simpa [hn] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The integrand `1_{t < s} t^{n-1} Ω_n(λ, t) f(s)` is integrable on `(0, ∞)²` when `λ` is real
and `sⁿ f(s)` is integrable on `(0, ∞)`; for `n = 0` it vanishes. -/
private theorem integrable_indicator_besselZonal_smul {n : ℕ} {lam : ℂ}
    (hlam : lam.im = 0) {f : ℝ → E} (hf : IntegrableOn (fun s ↦ s ^ n • f s) (Ioi 0)) :
    Integrable ({q : ℝ × ℝ | q.1 < q.2}.indicator fun q ↦
        ((q.1 : ℂ) ^ (n - 1) * besselZonal n lam q.1) • f q.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_of_integrableOn_pow_smul (t := 0) (j := n) (by simpa only [sub_zero])
  -- compare with `1_{t < s} s^{n-1} f(s)`, using `|Ω_n(λ, t)| ≤ 1`
  have hG := integrable_indicator_lt_pow_smul (g := fun s ↦ s ^ (n - 1) • f s) (t := 0) (j := 0)
    (hf.congr_fun (fun s _ ↦ by
      simp only [sub_zero, zero_add, pow_one, smul_smul, mul_pow_sub_one hn]) measurableSet_Ioi)
  have hc : Continuous fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ (n - 1) * besselZonal n lam q.1 :=
    (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ (n - 1)).mul
      ((contDiff_besselZonal n lam).continuous.comp continuous_fst)
  refine hG.mono ((hc.aestronglyMeasurable.smul hfm.comp_snd).indicator
    (measurableSet_lt measurable_fst measurable_snd)) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
    with ⟨t, s⟩ ⟨(ht : 0 < t), _⟩
  by_cases hts : t < s
  · have h1 : t ^ (n - 1) * ‖besselZonal n lam t‖ ≤ s ^ (n - 1) :=
      (mul_le_of_le_one_right (by positivity) (norm_besselZonal_le_one n hlam t)).trans
        (by gcongr)
    simpa [indicator, hts, norm_smul, abs_of_pos ht, abs_of_pos (ht.trans hts)] using
      mul_le_mul_of_nonneg_right h1 (norm_nonneg (f s))
  · simp [indicator, hts]

/-- **The zonal function against a tail integral.** Let `n ≥ 1`, let `λ` be real and let
`sⁿ f(s)` be integrable on `(0, ∞)`. Then `t ↦ t^{n-1} Ω_n(λ, t) ∫_t^∞ f(s) ds` is integrable on
`(0, ∞)`, and `n ∫₀^∞ t^{n-1} Ω_n(λ, t) (∫_t^∞ f(s) ds) dt = ∫₀^∞ sⁿ Ω_{n+2}(λ, s) f(s) ds`. -/
theorem integrableOn_and_integral_besselZonal_smul_integral_Ioi {n : ℕ} (hn : n ≠ 0) {lam : ℂ}
    (hlam : lam.im = 0) {f : ℝ → E} (hf : IntegrableOn (fun s ↦ s ^ n • f s) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ (n - 1) * besselZonal n lam t) • ∫ s in Ioi t, f s)
        (Ioi 0) ∧
      (n : ℂ) • ∫ t in Ioi (0 : ℝ),
          ((t : ℂ) ^ (n - 1) * besselZonal n lam t) • ∫ s in Ioi t, f s =
        ∫ s in Ioi (0 : ℝ), ((s : ℂ) ^ n * besselZonal (n + 2) lam s) • f s := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  set k : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (n - 1) * besselZonal n lam t
  set F : ℝ × ℝ → E := {q : ℝ × ℝ | q.1 < q.2}.indicator fun q ↦ k q.1 • f q.2 with hF
  have hFi := integrable_indicator_besselZonal_smul hlam hf
  rw [← hF] at hFi
  have hleft : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∫ s in Ioi 0, F (t, s) = k t • ∫ s in Ioi t, f s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hsec : (fun s ↦ F (t, s)) = (Ioi t).indicator fun s ↦ k t • f s := by
      ext s
      simp [hF, indicator]
    rw [hsec, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right ht.le,
      integral_smul]
  have hright : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (n : ℂ) • ∫ t in Ioi 0, F (t, s) = ((s : ℂ) ^ n * besselZonal (n + 2) lam s) • f s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hsec : (fun t ↦ F (t, s)) = (Iio s).indicator fun t ↦ k t • f s := by
      ext t
      simp [hF, indicator]
    rw [hsec, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le,
      intervalIntegral.integral_smul_const, smul_smul, mul_integral_pow_mul_besselZonal hn]
  refine ⟨hFi.integral_prod_left.congr hleft, ?_⟩
  rw [← integral_congr_ae hleft, integral_integral_swap (f := fun t s ↦ F (t, s)) hFi,
    ← integral_smul]
  exact integral_congr_ae hright

end TauCeti
