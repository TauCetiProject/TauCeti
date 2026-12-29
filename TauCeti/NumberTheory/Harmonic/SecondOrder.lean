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
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.NumberTheory.ZetaValues

/-!
# The harmonic remainder to order `k` at a real argument

For a real number `t > 0` and every order `k ≥ 1`, the harmonic remainder
`R₁(t) = ∑_{n ≤ t} 1/n - log t - γ` has the Euler–Maclaurin expansion

  `R₁(t) = -∑_{s=1}^k Bₛ({t}) / (s tˢ) + ∫_t^∞ Bₖ({u}) / u^(k+1) du`,

where `Bₛ({u}) = bernoulliFun s (Int.fract u)` are the periodic Bernoulli functions. For `k = 2`,
with `B₁({t}) = {t} - 1/2` and `B₂({t}) = {t}² - {t} + 1/6`, this is

  `R₁(t) = -B₁({t}) / t - B₂({t}) / (2t²) + ∫_t^∞ B₂({u}) / u³ du`,

and since `|B₂({u})| ≤ 1/6` (`TauCeti.abs_bernoulliFun_even_fract_le`), the remainder integral is
at most `1 / (12 t²)` in absolute value.

At the integers this is the Euler–Maclaurin formula for the harmonic sums
(`TauCeti.sum_Ico_inv_eq_log_add_eulerMascheroniConstant`). Between two consecutive integers
`N ≤ t < N + 1`, the error `R₁(t) + ∑_{s=1}^k Bₛ({t}) / (s tˢ)` of the approximation and the
integral `∫_t^∞ Bₖ({u}) / u^(k+1) du` both have derivative `-Bₖ({t}) / t^(k+1)`, which carries the
identity from the integer `N + 1` down to `t`. The expansion at a real argument, rather than only
at the integers, is what Möbius sums `∑_{n ≤ x} μ(n) R₁(x / n) / n` need: there the argument
`x / n` is not an integer.

## Main declarations

* `TauCeti.harmonicRemainder_eq_neg_sum_add_integral_Ioi`: the expansion of order `k`, and
  `TauCeti.harmonicRemainder_eq_sub_add_integral_Ioi`: its case `k = 2`.
* `TauCeti.abs_integral_Ioi_bernoulliFun_two_fract_div_pow_le`,
  `TauCeti.abs_harmonicRemainder_add_bernoulliFun_fract_le`: the remainder integral of order `2` is
  at most `1 / (12 t²)`, so `|R₁(t) + B₁({t}) / t + B₂({t}) / (2t²)| ≤ 1 / (12 t²)`.
* `TauCeti.hasDerivAt_integral_Ioi_bernoulliFun_fract_div_pow`: for `k ≥ 2` the remainder integral
  has derivative `-Bₖ({t}) / t^(k+1)` in its lower limit `t > 0`.

## References

* NIST *Digital Library of Mathematical Functions*, §2.10(i).
* O. Ramaré, *Explicit estimates on several summatory functions involving the Moebius function*,
  Math. Comp. 84 (2015), 1359–1387, Lemma 3.1.
-/

public section

open Finset Set MeasureTheory Real

namespace TauCeti

/-- Away from `0`, the error of the Euler–Maclaurin approximation of order `k` of the harmonic
remainder on `[N, N + 1)`, that is `H_N - log y - γ + ∑_{s=1}^k Bₛ(y - N) / (s yˢ)` with `Bₛ(y - N)`
in place of `Bₛ({y})`, has derivative `-Bₖ(y - N) / y^(k+1)`: the derivatives of consecutive terms
telescope. -/
private theorem hasDerivAt_harmonic_sub_log_add_sum (N k : ℕ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun z ↦ (harmonic N : ℝ) - log z - eulerMascheroniConstant +
        ∑ s ∈ Icc 1 k, bernoulliFun s (z - N) / (s * z ^ s))
      (-(bernoulliFun k (y - N) / y ^ (k + 1))) y := by
  have hf : HasDerivAt (fun z : ℝ ↦ z - N) 1 y := (hasDerivAt_id y).sub_const _
  induction k with
  | zero =>
    have hd := ((hasDerivAt_const y (harmonic N : ℝ)).sub (hasDerivAt_log hy)).sub_const
      eulerMascheroniConstant |>.add_const 0
    simpa [bernoulliFun_zero] using hd
  | succ k ih =>
    have hB := (hasDerivAt_bernoulliFun (k + 1) (y - N)).comp y hf
    have hd := ih.add (hB.div ((hasDerivAt_pow (k + 1) y).const_mul ((k + 1 : ℕ) : ℝ))
      (mul_ne_zero (by positivity) (pow_ne_zero _ hy)))
    simp only [sum_Icc_succ_top (Nat.le_add_left 1 k), ← add_assoc]
    refine hd.congr_deriv ?_
    simp only [Function.comp_apply, Nat.add_sub_cancel, mul_one]
    push_cast
    field_simp
    ring

/-- **The harmonic remainder to order `k`**: for every `k ≥ 1` and every real `t > 0`,
`R₁(t) = -∑_{s=1}^k Bₛ({t}) / (s tˢ) + ∫_t^∞ Bₖ({u}) / u^(k+1) du`, where
`Bₛ({u}) = bernoulliFun s (Int.fract u)` are the periodic Bernoulli functions. -/
theorem harmonicRemainder_eq_neg_sum_add_integral_Ioi {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    harmonicRemainder t = -∑ s ∈ Icc 1 k, bernoulliFun s (Int.fract t) / (s * t ^ s) +
      ∫ u in Ioi t, bernoulliFun k (Int.fract u) / u ^ (k + 1) := by
  set N := ⌊t⌋₊ with hNdef
  have hN : (N : ℝ) ≤ t := Nat.floor_le ht.le
  have hN₁ : t < N + 1 := Nat.lt_floor_add_one t
  have hfr : Int.fract t = t - N := by
    rw [hNdef, natCast_floor_eq_intCast_floor ht.le, Int.fract]
  have hint : IntegrableOn (fun u ↦ bernoulliFun k (Int.fract u) / u ^ (k + 1)) (Ioi t) :=
    integrableOn_Ioi_bernoulliFun_fract_div_pow hk ht
  -- The error `φ` of the approximation on `[N, N + 1]`, at `t` and at `N + 1`.
  set φ : ℝ → ℝ := fun z ↦ (harmonic N : ℝ) - log z - eulerMascheroniConstant +
    ∑ s ∈ Icc 1 k, bernoulliFun s (z - N) / (s * z ^ s) with hφ
  have hφt : φ t = harmonicRemainder t +
      ∑ s ∈ Icc 1 k, bernoulliFun s (Int.fract t) / (s * t ^ s) := by
    rw [hφ, harmonicRemainder_def, hfr]
  -- At the integer `N + 1`, the Euler–Maclaurin formula for the harmonic sums gives the value.
  have hφN : φ (N + 1) =
      ∫ u in Ioi ((N : ℝ) + 1), bernoulliFun k (Int.fract u) / u ^ (k + 1) := by
    have h := sum_Ico_inv_eq_log_add_eulerMascheroniConstant hk (Nat.le_add_left 1 N)
    rw [Finset.Ico_add_one_right_eq_Icc] at h
    have hH : (harmonic N : ℝ) = ∑ j ∈ Icc 1 N, (j : ℝ)⁻¹ := by
      simp [harmonic_eq_sum_Icc]
    have hS : ∑ s ∈ Icc 1 k, bernoulliFun s ((N : ℝ) + 1 - N) / (s * ((N : ℝ) + 1) ^ s) =
        ∑ s ∈ Icc 1 k, (bernoulli' s / s : ℝ) * (((N + 1 : ℕ) : ℝ))⁻¹ ^ s := by
      refine sum_congr rfl fun s _ ↦ ?_
      rw [add_sub_cancel_left, bernoulliFun, Polynomial.eval_one_map,
        Polynomial.bernoulli_eval_one, eq_ratCast]
      push_cast
      rw [inv_pow, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, mul_comm (s : ℝ)]
    rw [hφ]
    simp only [hS, hH, h]
    push_cast
    ring
  -- Between `t` and `N + 1`, `φ` has derivative `-Bₖ({u}) / u^(k+1)`.
  have hderiv : ∫ u in t..(N + 1), -(bernoulliFun k (Int.fract u) / u ^ (k + 1)) =
      φ (N + 1) - φ t := by
    have hpos : ∀ u ∈ uIcc t ((N : ℝ) + 1), 0 < u := fun u hu ↦
      ht.trans_le (uIcc_of_le hN₁.le ▸ hu).1
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hasDerivAt_harmonic_sub_log_add_sum N k (hpos u hu).ne')]
    · refine intervalIntegral.integral_congr_uIoo fun u hu ↦ ?_
      rw [uIoo_of_le hN₁.le] at hu
      have hfru : Int.fract u = u - N :=
        Int.fract_eq_iff.mpr ⟨by linarith [hu.1], by linarith [hu.2], N, by push_cast; ring⟩
      simp only [hfru]
    · refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
      exact (((continuous_bernoulliFun k).comp (continuous_sub_right (N : ℝ))).continuousAt.div
        (continuous_pow _).continuousAt (pow_ne_zero _ (hpos u hu).ne')).neg.continuousWithinAt
  rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_Ioi_sub_Ioi hint hN₁.le, hφN,
    hφt] at hderiv
  linear_combination hderiv

/-- **The harmonic remainder to second order**: for every real `t > 0`,
`R₁(t) = -B₁({t}) / t - B₂({t}) / (2t²) + ∫_t^∞ B₂({u}) / u³ du`, where
`Bₖ({u}) = bernoulliFun k (Int.fract u)` are the periodic Bernoulli functions. -/
theorem harmonicRemainder_eq_sub_add_integral_Ioi {t : ℝ} (ht : 0 < t) :
    harmonicRemainder t = -bernoulliFun 1 (Int.fract t) / t -
      bernoulliFun 2 (Int.fract t) / (2 * t ^ 2) +
      ∫ u in Ioi t, bernoulliFun 2 (Int.fract u) / u ^ 3 := by
  rw [harmonicRemainder_eq_neg_sum_add_integral_Ioi one_le_two ht,
    show Finset.Icc 1 2 = {1, 2} by decide, sum_pair (by norm_num)]
  push_cast
  ring

/-- The remainder integral of the second-order expansion is small: for every real `t > 0`,
`|∫_t^∞ B₂({u}) / u³ du| ≤ 1 / (12 t²)`, since `|B₂({u})| ≤ 1/6`. -/
theorem abs_integral_Ioi_bernoulliFun_two_fract_div_pow_le {t : ℝ} (ht : 0 < t) :
    |∫ u in Ioi t, bernoulliFun 2 (Int.fract u) / u ^ 3| ≤ 1 / (12 * t ^ 2) := by
  have hM : ∀ u : ℝ, ‖bernoulliFun 2 (Int.fract u)‖ ≤ 1 / 6 := fun u ↦ by
    have hB := abs_bernoulliFun_even_fract_le 1 u
    rwa [mul_one, bernoulli_two, Rat.cast_inv, Rat.cast_ofNat,
      abs_of_pos (by norm_num : (0 : ℝ) < 6⁻¹), ← one_div] at hB
  have h := norm_integral_Ioi_bernoulliFun_fract_div_pow_le ht hM
  rw [Real.norm_eq_abs] at h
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

/-- The remainder integral of the expansion of order `k ≥ 2` as a function of its lower limit: at
every `t > 0`, `s ↦ ∫_s^∞ Bₖ({u}) / u^(k+1) du` has derivative `-Bₖ({t}) / t^(k+1)`. -/
theorem hasDerivAt_integral_Ioi_bernoulliFun_fract_div_pow {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ u in Ioi s, bernoulliFun k (Int.fract u) / u ^ (k + 1))
      (-(bernoulliFun k (Int.fract t) / t ^ (k + 1))) t :=
  (integrableOn_Ioi_bernoulliFun_fract_div_pow (by omega) (half_pos ht)).hasDerivAt_integral_Ioi
    ((continuous_bernoulliFun_fract (by omega)).continuousAt.div (continuous_pow _).continuousAt
      (pow_ne_zero _ ht.ne')) (half_lt_self ht)

end TauCeti
