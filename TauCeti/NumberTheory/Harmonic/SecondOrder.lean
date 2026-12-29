/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Harmonic.Remainder
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Asymptotics.Sum.EulerMaclaurin
import TauCeti.Analysis.Asymptotics.Sum.Harmonic
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.NumberTheory.ZetaValues

/-!
# The harmonic remainder to second order at a real argument

For a real number `t > 0`, the harmonic remainder `R₁(t) = ∑_{n ≤ t} 1/n - log t - γ` has the
second-order Euler–Maclaurin expansion

  `R₁(t) = -B₁({t}) / t - B₂({t}) / (2t²) + ∫_t^∞ B₂({u}) / u³ du`,

where `Bₖ({u}) = bernoulliFun k (Int.fract u)` are the periodic Bernoulli functions, so that
`B₁({t}) = {t} - 1/2` and `B₂({t}) = {t}² - {t} + 1/6`. Since `|B₂({u})| ≤ 1/6`
(`TauCeti.abs_bernoulliFun_even_fract_le`), the remainder integral is at most `1 / (12 t²)` in
absolute value.

At the integers this is the case `k = 2` of the Euler–Maclaurin formula for the harmonic sums
(`TauCeti.sum_Ico_inv_eq_log_add_eulerMascheroniConstant`). Between two consecutive integers
`N ≤ t < N + 1` both sides have derivative `-B₂({t}) / t³`, which carries the identity from the
integer `N + 1` down to `t`. The expansion at a real argument, rather than only at the integers, is
what Möbius sums `∑_{n ≤ x} μ(n) R₁(x / n) / n` need: there the argument `x / n` is not an integer.

## Main declarations

* `TauCeti.harmonicRemainder_eq_sub_add_integral_Ioi`: the expansion.
* `TauCeti.abs_integral_Ioi_bernoulliFun_two_fract_div_pow_le`,
  `TauCeti.abs_harmonicRemainder_add_bernoulliFun_fract_le`: the remainder integral is at most
  `1 / (12 t²)`, so `|R₁(t) + B₁({t}) / t + B₂({t}) / (2t²)| ≤ 1 / (12 t²)`.
* `TauCeti.hasDerivAt_integral_Ioi_bernoulliFun_two_fract_div_pow`: the remainder integral has
  derivative `-B₂({t}) / t³` in its lower limit `t > 0`.

## References

* NIST *Digital Library of Mathematical Functions*, §2.10(i).
* O. Ramaré, *Explicit estimates on several summatory functions involving the Moebius function*,
  Math. Comp. 84 (2015), 1359–1387, Lemma 3.1.
-/

public section

open Finset Set MeasureTheory Real

namespace TauCeti

/-- On `[N, N + 1]`, for a natural number `N`, `B₂({u}) = B₂(u - N)`; at `u = N + 1` both are
`B₂(0) = B₂(1)`. -/
private theorem bernoulliFun_two_fract_eq_sub {N : ℕ} {u : ℝ}
    (hu : u ∈ Set.Icc (N : ℝ) (N + 1)) :
    bernoulliFun 2 (Int.fract u) = bernoulliFun 2 (u - N) := by
  rcases hu.2.lt_or_eq with hlt | rfl
  · have hfr : Int.fract u = u - N :=
      Int.fract_eq_iff.mpr ⟨by linarith [hu.1], by linarith, N, by push_cast; ring⟩
    rw [hfr]
  · rw [add_sub_cancel_left, show (N : ℝ) + 1 = ((N + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.fract_intCast, bernoulliFun_endpoints_eq_of_ne_one (by norm_num)]

/-- On `(0, ∞)`, the second-order Euler–Maclaurin approximation of the harmonic remainder on
`[N, N + 1)`, with `B₂(y - N)` in place of `B₂({y})`, has derivative `-B₂(y - N) / y³`. -/
private theorem hasDerivAt_harmonic_sub_log_add (N : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun z ↦ (harmonic N : ℝ) - log z - eulerMascheroniConstant +
        bernoulliFun 1 (z - N) / z + bernoulliFun 2 (z - N) / (2 * z ^ 2))
      (-(bernoulliFun 2 (y - N) / y ^ 3)) y := by
  have hf : HasDerivAt (fun z : ℝ ↦ z - N) 1 y := (hasDerivAt_id y).sub_const _
  have h1 := (hasDerivAt_bernoulliFun 1 (y - N)).comp y hf
  have h2 := (hasDerivAt_bernoulliFun 2 (y - N)).comp y hf
  have hd := ((((hasDerivAt_const y (harmonic N : ℝ)).sub (hasDerivAt_log hy.ne')).sub_const
    eulerMascheroniConstant).add (h1.div (hasDerivAt_id y) hy.ne')).add
    (h2.div ((hasDerivAt_pow 2 y).const_mul 2) (by positivity))
  refine hd.congr_deriv ?_
  norm_num [Function.comp_apply, bernoulliFun_zero, bernoulliFun_one, bernoulliFun_two]
  field_simp
  ring

/-- **The harmonic remainder to second order**: for every real `t > 0`,
`R₁(t) = -B₁({t}) / t - B₂({t}) / (2t²) + ∫_t^∞ B₂({u}) / u³ du`, where
`Bₖ({u}) = bernoulliFun k (Int.fract u)` are the periodic Bernoulli functions. -/
theorem harmonicRemainder_eq_sub_add_integral_Ioi {t : ℝ} (ht : 0 < t) :
    harmonicRemainder t = -bernoulliFun 1 (Int.fract t) / t -
      bernoulliFun 2 (Int.fract t) / (2 * t ^ 2) +
      ∫ u in Ioi t, bernoulliFun 2 (Int.fract u) / u ^ 3 := by
  set N := ⌊t⌋₊ with hNdef
  have hN : (N : ℝ) ≤ t := Nat.floor_le ht.le
  have hN₁ : t < N + 1 := Nat.lt_floor_add_one t
  have hfr : Int.fract t = t - N := by
    rw [hNdef, natCast_floor_eq_intCast_floor ht.le, Int.fract]
  have hint : IntegrableOn (fun u ↦ bernoulliFun 2 (Int.fract u) / u ^ 3) (Ioi t) :=
    integrableOn_Ioi_bernoulliFun_fract_div_pow (k := 2) one_le_two ht
  -- The approximation `φ` on `[N, N + 1]`, at `t` and at `N + 1`.
  set φ : ℝ → ℝ := fun z ↦ (harmonic N : ℝ) - log z - eulerMascheroniConstant +
    bernoulliFun 1 (z - N) / z + bernoulliFun 2 (z - N) / (2 * z ^ 2) with hφ
  have hφt : φ t = harmonicRemainder t + bernoulliFun 1 (Int.fract t) / t +
      bernoulliFun 2 (Int.fract t) / (2 * t ^ 2) := by
    rw [hφ, harmonicRemainder_def, hfr]
  -- At the integer `N + 1`, the Euler–Maclaurin formula for the harmonic sums gives the value.
  have hφN : φ (N + 1) = ∫ u in Ioi ((N : ℝ) + 1), bernoulliFun 2 (Int.fract u) / u ^ 3 := by
    have h := sum_Ico_inv_eq_log_add_eulerMascheroniConstant (k := 2) one_le_two
      (Nat.le_add_left 1 N)
    rw [Finset.Ico_add_one_right_eq_Icc, show Finset.Icc 1 2 = {1, 2} by decide,
      sum_pair (by norm_num),
      bernoulli'_one, bernoulli'_two] at h
    have hH : (harmonic N : ℝ) = ∑ j ∈ Icc 1 N, (j : ℝ)⁻¹ := by
      simp [harmonic_eq_sum_Icc]
    rw [hφ]
    simp only [add_sub_cancel_left, bernoulliFun_one, bernoulliFun_two, hH, h]
    push_cast
    field_simp
    ring
  -- Between `t` and `N + 1`, `φ` has derivative `-B₂({u}) / u³`.
  have hderiv : ∫ u in t..(N + 1), -(bernoulliFun 2 (Int.fract u) / u ^ 3) = φ (N + 1) - φ t := by
    have hpos : ∀ u ∈ uIcc t ((N : ℝ) + 1), 0 < u := fun u hu ↦
      ht.trans_le (uIcc_of_le hN₁.le ▸ hu).1
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hasDerivAt_harmonic_sub_log_add N (hpos u hu))]
    · refine intervalIntegral.integral_congr fun u hu ↦ ?_
      have hu' := uIcc_of_le hN₁.le ▸ hu
      simp only [bernoulliFun_two_fract_eq_sub ⟨hN.trans hu'.1, hu'.2⟩]
    · refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
      exact (((continuous_bernoulliFun 2).comp (continuous_sub_right (N : ℝ))).continuousAt.div
        (continuous_pow 3).continuousAt (pow_ne_zero 3 (hpos u hu).ne')).neg.continuousWithinAt
  rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_Ioi_sub_Ioi hint hN₁.le, hφN,
    hφt] at hderiv
  linear_combination hderiv

/-- The remainder integral of the second-order expansion is small: for every real `t > 0`,
`|∫_t^∞ B₂({u}) / u³ du| ≤ 1 / (12 t²)`, since `|B₂({u})| ≤ 1/6`. -/
theorem abs_integral_Ioi_bernoulliFun_two_fract_div_pow_le {t : ℝ} (ht : 0 < t) :
    |∫ u in Ioi t, bernoulliFun 2 (Int.fract u) / u ^ 3| ≤ 1 / (12 * t ^ 2) := by
  have hbound : ∀ᵐ u ∂volume.restrict (Ioi t),
      ‖bernoulliFun 2 (Int.fract u) / u ^ 3‖ ≤ 1 / 6 * (u ^ (2 + 1))⁻¹ :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun u (hu : t < u) ↦ by
      have hu3 : 0 < u ^ 3 := pow_pos (ht.trans hu) 3
      rw [norm_div, Real.norm_of_nonneg hu3.le, Real.norm_eq_abs, ← div_eq_mul_inv]
      have hB := abs_bernoulliFun_even_fract_le 1 u
      rw [mul_one, bernoulli_two, Rat.cast_inv, Rat.cast_ofNat,
        abs_of_pos (by norm_num : (0 : ℝ) < 6⁻¹), ← one_div] at hB
      exact div_le_div_of_nonneg_right hB hu3.le)
  have h := norm_integral_le_of_norm_le
    ((integrableOn_Ioi_inv_pow_iff.2 ⟨by norm_num, ht⟩).const_mul (1 / 6)) hbound
  rw [integral_const_mul, integral_Ioi_inv_pow_succ 2 ht.le] at h
  rw [← Real.norm_eq_abs]
  refine h.trans_eq ?_
  push_cast
  field_simp
  ring

/-- The second-order bound for the harmonic remainder: for every real `t > 0`,
`|R₁(t) + B₁({t}) / t + B₂({t}) / (2t²)| ≤ 1 / (12 t²)`, where `B₁({t}) = {t} - 1/2` and
`B₂({t}) = {t}² - {t} + 1/6`. -/
theorem abs_harmonicRemainder_add_bernoulliFun_fract_le {t : ℝ} (ht : 0 < t) :
    |harmonicRemainder t + bernoulliFun 1 (Int.fract t) / t +
      bernoulliFun 2 (Int.fract t) / (2 * t ^ 2)| ≤ 1 / (12 * t ^ 2) := by
  rw [harmonicRemainder_eq_sub_add_integral_Ioi ht,
    show ∀ a b c : ℝ, -a / t - b + c + a / t + b = c from fun a b c ↦ by ring]
  exact abs_integral_Ioi_bernoulliFun_two_fract_div_pow_le ht

/-- The remainder integral of the second-order expansion as a function of its lower limit: at every
`t > 0`, `s ↦ ∫_s^∞ B₂({u}) / u³ du` has derivative `-B₂({t}) / t³`. -/
theorem hasDerivAt_integral_Ioi_bernoulliFun_two_fract_div_pow {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ u in Ioi s, bernoulliFun 2 (Int.fract u) / u ^ 3)
      (-(bernoulliFun 2 (Int.fract t) / t ^ 3)) t := by
  set F : ℝ → ℝ := fun u ↦ bernoulliFun 2 (Int.fract u) / u ^ 3
  have hc : 0 < t / 2 := half_pos ht
  have hint : IntegrableOn F (Ioi (t / 2)) :=
    integrableOn_Ioi_bernoulliFun_fract_div_pow (k := 2) one_le_two hc
  have hB := continuous_bernoulliFun_fract (k := 2) (by norm_num)
  have hFc : ∀ u : ℝ, u ≠ 0 → ContinuousAt F u := fun u hu ↦
    hB.continuousAt.div (continuous_pow 3).continuousAt (pow_ne_zero 3 hu)
  -- Near `t`, the integral over `(s, ∞)` is the one over `(t/2, ∞)` minus the one over `[t/2, s]`.
  have heq : (fun s ↦ ∫ u in Ioi s, F u) =ᶠ[nhds t]
      fun s ↦ (∫ u in Ioi (t / 2), F u) - ∫ u in (t / 2)..s, F u := by
    filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with s hs
    rw [← intervalIntegral.integral_Ioi_sub_Ioi hint hs.le]
    ring
  have hFi : IntervalIntegrable F volume (t / 2) t := by
    refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
    have hu₀ : 0 < u := hc.trans_le (uIcc_of_le (half_le_self ht.le) ▸ hu).1
    exact (hFc u hu₀.ne').continuousWithinAt
  have hmeas : Measurable F := hB.measurable.div (measurable_id.pow_const 3)
  exact ((hasDerivAt_const t _).sub (intervalIntegral.integral_hasDerivAt_right hFi
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter (hFc t ht.ne'))).congr_of_eventuallyEq heq
    |>.congr_deriv (zero_sub _)

end TauCeti
