/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Envelope

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Integrals.Periodic.Bernoulli
import TauCeti.NumberTheory.ZetaValues

/-!
# Stieltjes' sharp sector bounds for Stirling's series

Combining the constant-sign remainder integral with the half-angle inequality
`cos (arg z / 2) * (‖z‖ + u) ≤ ‖u + z‖` compares the slit-plane remainder directly to its
real-axis value at `‖z‖`, giving Stieltjes' sharp sector bound
`‖r_n(z)‖ < ‖T_n(z)‖ / cos (arg z / 2) ^ (2 * n)`, its `n = 1` specialization in Ramaré's sector
form `‖r₁(z)‖ < 1 / (12 * sin (δ / 2) ^ 2 * ‖z‖)`, the sharp `1 / 12` derivative bounds for
`r₁^{(k)}(z)` on the slit plane and on closed sectors, and the resulting `1 / 12` sector bound for
`log ‖Γ s‖`.

## Main declarations

* `TauCeti.norm_iteratedDeriv_stirlingSeriesRemainder_le_abs_iteratedDeriv_real_div_cos_half_arg`:
  slit-plane derivative comparison against the positive real axis at `‖z‖`.
* `TauCeti.norm_iteratedDeriv_stirlingSeriesRemainder_lt`,
  `TauCeti.norm_stirlingSeriesRemainder_lt`,
  `TauCeti.norm_iteratedDeriv_stirlingRemainder_lt`,
  `TauCeti.norm_stirlingRemainder_lt`,
  `TauCeti.norm_iteratedDeriv_stirlingSeriesRemainder_lt_of_abs_arg_le`,
  `TauCeti.norm_stirlingSeriesRemainder_lt_of_abs_arg_le`,
  `TauCeti.norm_iteratedDeriv_stirlingRemainder_lt_of_abs_arg_le`,
  `TauCeti.norm_stirlingRemainder_lt_of_abs_arg_le`,
  `TauCeti.abs_log_norm_Gamma_sub_stirling_lt`: Stieltjes' sharp slit-plane and closed-sector
  bounds and the `1 / 12` bound for `log ‖Γ s‖`.
* `TauCeti.norm_stirlingSeriesRemainder_lt_two_pow_mul_norm_stirlingTerm_of_re_nonneg`,
  `TauCeti.norm_stirlingRemainder_lt_of_re_nonneg`,
  `TauCeti.norm_stirlingSeriesRemainder_two_lt_of_re_nonneg`: specializations of Stieltjes'
  sector bound to the closed right half-plane.

* `TauCeti.tendsto_stirlingRemainder_cobounded_sector`: the remainder tends to zero on every
  closed sector avoiding the negative real axis.
* `Complex.isEquivalent_Gamma_add_cobounded_sector`: Stirling asymptotics for `Γ(z + a)` with
  any fixed complex shift `a`, on those sectors.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Chapter 8, §4, eq. (8.4.06).
* O. Ramaré, *Excursions in Multiplicative Number Theory*, §20.2.
* T. J. Stieltjes, *Sur le développement de `log Γ(a)`*, J. Math. Pures Appl. (4) 5 (1889),
  425–444.
-/

public section

open Complex Real Filter Set Topology MeasureTheory Bornology Asymptotics
open scoped ContDiff Nat

namespace TauCeti

private theorem sin_half_pos_le_cos_half_arg {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hz : |z.arg| ≤ π - δ) :
    0 < Real.sin (δ / 2) ∧ Real.sin (δ / 2) ≤ Real.cos (z.arg / 2) :=
  ⟨sin_half_pos_of_abs_arg_le hδ hz, Complex.sin_half_le_cos_half_arg_of_abs_arg_le hδ.le hz⟩

/-- Comparison of the slit-plane derivative `‖r_n^{(k)}(z)‖` to its positive real-axis value at
`‖z‖`: for `n ≥ 1`, `k : ℕ`, and `z ∈ slitPlane`,
`‖r_n^{(k)}(z)‖ ≤ |r_n^{(k)}(‖z‖)| / cos (arg z / 2) ^ (2n + k)`. -/
theorem norm_iteratedDeriv_stirlingSeriesRemainder_le_abs_iteratedDeriv_real_div_cos_half_arg
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    ‖iteratedDeriv k (stirlingSeriesRemainder n) z‖ ≤
      |iteratedDeriv k (realStirlingSeriesRemainder n) ‖z‖| /
        Real.cos (z.arg / 2) ^ (2 * n + k) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (slitPlane_ne_zero hz)
  have hcos_pos : 0 < Real.cos (z.arg / 2) := Complex.cos_half_arg_pos hz
  have hpos : 0 < (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + 1) *
      iteratedDeriv k (realStirlingSeriesRemainder n) ‖z‖ := by
    simpa only [iteratedDeriv_const_mul_field, mul_assoc] using
      neg_one_pow_mul_iteratedDeriv_neg_one_pow_succ_mul_realStirlingSeriesRemainder_pos
        hn k hz_pos
  have habs_r : |iteratedDeriv k (realStirlingSeriesRemainder n) ‖z‖| =
      (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + 1) *
        iteratedDeriv k (realStirlingSeriesRemainder n) ‖z‖ := by
    simpa [abs_mul] using abs_of_pos hpos
  rw [habs_r, iteratedDeriv_stirlingSeriesRemainder hn k hz,
    neg_one_pow_mul_neg_one_pow_succ_mul_iteratedDeriv_realStirlingSeriesRemainder_eq_integral
      hn k hz_pos]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_eq_mul_inv, mul_comm _ (Real.cos (z.arg / 2) ^ (2 * n + k))⁻¹, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (integrableOn_bernoulli_sub_bernoulliFun_div_pow_Ioi n (by omega : 2 ≤ 2 * n + k) hz).norm
    ((integrableOn_neg_one_pow_succ_mul_bernoulli_sub_bernoulliFun_div_pow_Ioi n
      (by omega : 2 ≤ 2 * n + k) hz_pos).const_mul _)
    measurableSet_Ioi fun u hu ↦ ?_)
  have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
  have hnn := neg_one_pow_mul_bernoulli_sub_bernoulliFun_fract_nonneg n u
  have habs : |(bernoulli (2 * n) : ℝ) - bernoulliFun (2 * n) (Int.fract u)| =
      (-1 : ℝ) ^ (n + 1) * ((bernoulli (2 * n) : ℝ) - bernoulliFun (2 * n) (Int.fract u)) := by
    simpa [abs_mul] using abs_of_nonneg hnn
  have hsec : Real.cos (z.arg / 2) * (u + ‖z‖) ≤ ‖(u : ℂ) + z‖ := by
    simpa [add_comm] using Complex.cos_half_arg_mul_norm_add_le_norm_add_ofReal z u
  have hpow : Real.cos (z.arg / 2) ^ (2 * n + k) * (u + ‖z‖) ^ (2 * n + k) ≤
      ‖(u : ℂ) + z‖ ^ (2 * n + k) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hsec (2 * n + k)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, habs]
  calc (-1 : ℝ) ^ (n + 1) * ((bernoulli (2 * n) : ℝ) - bernoulliFun (2 * n) (Int.fract u)) /
        ‖(u : ℂ) + z‖ ^ (2 * n + k)
      ≤ (-1 : ℝ) ^ (n + 1) * ((bernoulli (2 * n) : ℝ) - bernoulliFun (2 * n) (Int.fract u)) /
          (Real.cos (z.arg / 2) ^ (2 * n + k) * (u + ‖z‖) ^ (2 * n + k)) :=
        div_le_div_of_nonneg_left hnn (by positivity) hpow
    _ = (Real.cos (z.arg / 2) ^ (2 * n + k))⁻¹ *
          ((-1 : ℝ) ^ (n + 1) * ((bernoulli (2 * n) : ℝ) - bernoulliFun (2 * n) (Int.fract u)) /
            (u + ‖z‖) ^ (2 * n + k)) := by
        simp only [div_eq_mul_inv, mul_inv]; ring

/-- **Stieltjes' sharp sector bound** for all derivatives on the slit plane: for every `n ≥ 1`,
`k : ℕ`, and `z ∈ slitPlane`,
`‖r_n^{(k)}(z)‖ < |T_n^{(k)}(‖z‖)| / cos (arg z / 2) ^ (2n + k)`. -/
theorem norm_iteratedDeriv_stirlingSeriesRemainder_lt {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    ‖iteratedDeriv k (stirlingSeriesRemainder n) z‖ <
      |iteratedDeriv k (stirlingTerm n) ‖z‖| / Real.cos (z.arg / 2) ^ (2 * n + k) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (slitPlane_ne_zero hz)
  have hcos_pos : 0 < Real.cos (z.arg / 2) := Complex.cos_half_arg_pos hz
  exact lt_of_le_of_lt
    (norm_iteratedDeriv_stirlingSeriesRemainder_le_abs_iteratedDeriv_real_div_cos_half_arg
      hn k hz)
    (div_lt_div_of_pos_right
      (abs_iteratedDeriv_realStirlingSeriesRemainder_lt_abs_iteratedDeriv_stirlingTerm hn k hz_pos)
      (pow_pos hcos_pos _))

/-- **Stieltjes' sharp sector bound** on the slit plane: for every `n ≥ 1` and `z ∈ slitPlane`,
`‖r_n(z)‖ < ‖T_n(z)‖ / cos (arg z / 2) ^ (2n)`. -/
theorem norm_stirlingSeriesRemainder_lt {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ slitPlane) :
    ‖stirlingSeriesRemainder n z‖ < ‖stirlingTerm n z‖ / Real.cos (z.arg / 2) ^ (2 * n) := by
  simpa only [iteratedDeriv_zero, add_zero, ← norm_stirlingTerm_eq_abs_norm] using
    norm_iteratedDeriv_stirlingSeriesRemainder_lt hn 0 hz

/-- Sharp `1 / 12` half-angle bound for all derivatives of `TauCeti.stirlingRemainder` on the
slit plane: for every `k : ℕ` and `z ∈ slitPlane`,
`‖iteratedDeriv k stirlingRemainder z‖ < k! / (12 * cos (arg z / 2) ^ (k + 2) * ‖z‖ ^ (k + 1))`. -/
theorem norm_iteratedDeriv_stirlingRemainder_lt (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    ‖iteratedDeriv k stirlingRemainder z‖ <
      (k ! : ℝ) / (12 * Real.cos (z.arg / 2) ^ (k + 2) * ‖z‖ ^ (k + 1)) := by
  have h := norm_iteratedDeriv_stirlingSeriesRemainder_lt le_rfl k hz
  have hT1 : |iteratedDeriv k (stirlingTerm 1) ‖z‖| = (k ! : ℝ) / (12 * ‖z‖ ^ (k + 1)) := by
    have heq : (stirlingTerm 1 : ℝ → ℝ) = fun t ↦ (12⁻¹ : ℝ) / t := by
      ext t; rw [stirlingTerm_one]; ring
    rw [heq, TauCeti.iteratedDeriv_const_div]
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 12⁻¹), abs_inv, abs_norm, div_eq_mul_inv, mul_inv]
    ring
  rw [stirlingSeriesRemainder_one, hT1] at h
  have hidx : 2 * 1 + k = k + 2 := by omega
  rw [hidx] at h
  exact h.trans_eq (by simp only [div_eq_mul_inv, mul_inv]; ring)

/-- Uniform sector form of Stieltjes' bound for all derivatives: for `n ≥ 1`, `k : ℕ`, `0 < δ`,
`|arg z| ≤ π - δ`, and `z ≠ 0`,
`‖r_n^{(k)}(z)‖ < |T_n^{(k)}(‖z‖)| / sin (δ / 2) ^ (2n + k)`. -/
theorem norm_iteratedDeriv_stirlingSeriesRemainder_lt_of_abs_arg_le {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hz : |z.arg| ≤ π - δ) (hz0 : z ≠ 0) :
    ‖iteratedDeriv k (stirlingSeriesRemainder n) z‖ <
      |iteratedDeriv k (stirlingTerm n) ‖z‖| / Real.sin (δ / 2) ^ (2 * n + k) := by
  have hslit : z ∈ slitPlane := Complex.mem_slitPlane_of_abs_arg_le hδ hz hz0
  obtain ⟨hsin_pos, hsin_le⟩ := sin_half_pos_le_cos_half_arg hδ hz
  exact lt_of_lt_of_le (norm_iteratedDeriv_stirlingSeriesRemainder_lt hn k hslit)
    (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hsin_pos _)
      (pow_le_pow_left₀ hsin_pos.le hsin_le _))

/-- Uniform sector form of Stieltjes' bound: for `0 < δ`, `|arg z| ≤ π - δ`, `z ≠ 0`, and
`n ≥ 1`, `‖r_n(z)‖ < ‖T_n(z)‖ / sin (δ / 2) ^ (2n)`. -/
theorem norm_stirlingSeriesRemainder_lt_of_abs_arg_le {n : ℕ} (hn : 1 ≤ n) {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hz : |z.arg| ≤ π - δ) (hz0 : z ≠ 0) :
    ‖stirlingSeriesRemainder n z‖ < ‖stirlingTerm n z‖ / Real.sin (δ / 2) ^ (2 * n) := by
  simpa only [iteratedDeriv_zero, add_zero, ← norm_stirlingTerm_eq_abs_norm] using
    norm_iteratedDeriv_stirlingSeriesRemainder_lt_of_abs_arg_le hn 0 hδ hz hz0

/-- Sharp `1 / 12` closed-sector bound for all derivatives of `TauCeti.stirlingRemainder`:
for `0 < δ`, nonzero `z` with `|arg z| ≤ π - δ`, and every `k : ℕ`,
`‖iteratedDeriv k stirlingRemainder z‖ < k! / (12 * sin (δ / 2) ^ (k + 2) * ‖z‖ ^ (k + 1))`. -/
theorem norm_iteratedDeriv_stirlingRemainder_lt_of_abs_arg_le (k : ℕ) {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hz : |z.arg| ≤ π - δ) (hz0 : z ≠ 0) :
    ‖iteratedDeriv k stirlingRemainder z‖ <
      (k ! : ℝ) / (12 * Real.sin (δ / 2) ^ (k + 2) * ‖z‖ ^ (k + 1)) := by
  have hslit : z ∈ slitPlane := Complex.mem_slitPlane_of_abs_arg_le hδ hz hz0
  obtain ⟨hsin_pos, hsin_le⟩ := sin_half_pos_le_cos_half_arg hδ hz
  have : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  exact lt_of_lt_of_le (norm_iteratedDeriv_stirlingRemainder_lt k hslit) (by gcongr)

/-- Stieltjes' sharp `1 / 12` slit-plane bound for `TauCeti.stirlingRemainder`:
`‖stirlingRemainder z‖ < 1 / (12 * cos (arg z / 2) ^ 2 * ‖z‖)` for `z ∈ slitPlane`. -/
theorem norm_stirlingRemainder_lt {z : ℂ} (hz : z ∈ slitPlane) :
    ‖stirlingRemainder z‖ < 1 / (12 * Real.cos (z.arg / 2) ^ 2 * ‖z‖) := by
  simpa [iteratedDeriv_zero] using norm_iteratedDeriv_stirlingRemainder_lt 0 hz

/-- Ramaré's sector form of Stieltjes' `n = 1` bound for `TauCeti.stirlingRemainder`:
for `0 < δ`, `|arg z| ≤ π - δ`, and `z ≠ 0`,
`‖stirlingRemainder z‖ < 1 / (12 * sin (δ / 2) ^ 2 * ‖z‖)`. -/
theorem norm_stirlingRemainder_lt_of_abs_arg_le {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hz : |z.arg| ≤ π - δ) (hz0 : z ≠ 0) :
    ‖stirlingRemainder z‖ < 1 / (12 * Real.sin (δ / 2) ^ 2 * ‖z‖) := by
  simpa [iteratedDeriv_zero] using norm_iteratedDeriv_stirlingRemainder_lt_of_abs_arg_le 0 hδ hz hz0

/-- Stieltjes' sector estimate with `δ = π / 2` bounds the order-`n` remainder by `2 ^ n` times
the norm of the `n`-th term for `n ≥ 1` and nonzero `z` in the closed right half-plane. -/
theorem norm_stirlingSeriesRemainder_lt_two_pow_mul_norm_stirlingTerm_of_re_nonneg
    {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    ‖stirlingSeriesRemainder n z‖ < 2 ^ n * ‖stirlingTerm n z‖ := by
  have hdiv : π / 2 / 2 = π / 4 := by ring
  have hsin : Real.sin (π / 2 / 2) ^ 2 = 1 / 2 := by
    rw [hdiv, Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have harg : |z.arg| ≤ π - π / 2 := by
    rw [sub_half]
    exact abs_arg_le_pi_div_two_iff.mpr hz
  have h := norm_stirlingSeriesRemainder_lt_of_abs_arg_le hn (by positivity) harg hz0
  rw [pow_mul, hsin] at h
  simpa only [one_div, inv_pow, div_inv_eq_mul, mul_comm] using h

/-- Stieltjes' `1 / 6` bound on the closed right half-plane: `‖stirlingRemainder z‖ < 1 / (6 * ‖z‖)`
for nonzero `z` with `0 ≤ re z`. This is the closed-sector bound at `δ = π / 2`. -/
theorem norm_stirlingRemainder_lt_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    ‖stirlingRemainder z‖ < 1 / (6 * ‖z‖) := by
  have h := norm_stirlingSeriesRemainder_lt_two_pow_mul_norm_stirlingTerm_of_re_nonneg le_rfl hz hz0
  rw [stirlingSeriesRemainder_one, pow_one, norm_stirlingTerm_eq_abs_norm, stirlingTerm_one,
    abs_of_nonneg (by positivity)] at h
  exact h.trans_eq (by ring)

/-- Stieltjes' order-two bound `‖stirlingSeriesRemainder 2 z‖ < 1 / (90 * ‖z‖ ^ 3)`
for nonzero `z` in the closed right half-plane. -/
theorem norm_stirlingSeriesRemainder_two_lt_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0) :
    ‖stirlingSeriesRemainder 2 z‖ < 1 / (90 * ‖z‖ ^ 3) := by
  have h := norm_stirlingSeriesRemainder_lt_two_pow_mul_norm_stirlingTerm_of_re_nonneg
    (by lia : 1 ≤ 2) hz hz0
  rw [norm_stirlingTerm_eq_abs_norm, stirlingTerm_two, abs_neg, abs_of_nonneg (by positivity)] at h
  exact h.trans_eq (by ring)

/-- Sharp `1 / 12` closed-sector Stirling bound for `log ‖Γ s‖`: for `0 < δ` and nonzero `s`
with `|arg s| ≤ π - δ`,
`|log ‖Γ s‖ - ((re s - 1/2) log ‖s‖ - im s · arg s - re s + log (2π) / 2)| <
1 / (12 * sin (δ / 2) ^ 2 * ‖s‖)`. -/
theorem abs_log_norm_Gamma_sub_stirling_lt {s : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hs : |s.arg| ≤ π - δ) (hs0 : s ≠ 0) :
    |Real.log ‖Complex.Gamma s‖ - ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re +
      Real.log (2 * π) / 2)| < 1 / (12 * Real.sin (δ / 2) ^ 2 * ‖s‖) := by
  rw [← stirlingRemainder_re (Complex.mem_slitPlane_of_abs_arg_le hδ hs hs0)]
  exact (abs_re_le_norm _).trans_lt (norm_stirlingRemainder_lt_of_abs_arg_le hδ hs hs0)

/-- The Stirling remainder tends to zero as `z → ∞` in a closed sector `|arg z| ≤ π - δ`,
for every `δ > 0`. -/
theorem tendsto_stirlingRemainder_cobounded_sector {δ : ℝ} (hδ : 0 < δ) :
    Tendsto stirlingRemainder (cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π - δ}) (𝓝 0) := by
  by_cases hδπ : δ ≤ π
  · have hsin : 0 < Real.sin (δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (half_pos hδ) (by linarith [Real.pi_pos])
    have hw : Tendsto (fun z : ℂ => ‖z‖) (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}) atTop :=
      tendsto_norm_cobounded_atTop.mono_left inf_le_left
    refine squeeze_zero_norm' ?_ ((hw.const_mul_atTop (by positivity :
      (0 : ℝ) < 12 * Real.sin (δ / 2) ^ 2)).inv_tendsto_atTop)
    rw [eventually_inf_principal]
    filter_upwards [eventually_ne_cobounded 0] with z hz0 hz
    simpa [one_div, mul_assoc] using (norm_stirlingRemainder_lt_of_abs_arg_le hδ hz hz0).le
  · have hempty : {z : ℂ | |arg z| ≤ π - δ} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      linarith [abs_nonneg (arg z)]
    simp [hempty]

end TauCeti

namespace Complex

open TauCeti

/-- Stirling's formula with any fixed complex shift: `Γ(z + a)` is asymptotic to
`√(2π) exp ((z + a - 1/2) log z - z)` as `z → ∞` in `|arg z| ≤ π - δ`, for `δ > 0`,
with the principal logarithm. -/
theorem isEquivalent_Gamma_add_cobounded_sector (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun z => Gamma (z + a)) ~[cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π - δ}]
      fun z => (√(2 * π) : ℂ) * exp ((z + a - 1 / 2) * log z - z) := by
  set l := cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π - δ}
  have hL := Complex.tendsto_mul_log_add_sub_log a hδ
  have hinv : Tendsto (fun z : ℂ => z⁻¹) l (𝓝 0) :=
    tendsto_inv₀_cobounded.mono_left inf_le_left
  have hdiff : Tendsto (fun z : ℂ => log (z + a) - log z) l (𝓝 0) := by
    have h := hL.mul hinv
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_cobounded 0 |>.filter_mono inf_le_left] with z hz
    field_simp
  have harg : Tendsto (fun z : ℂ => arg (z + a) - arg z) l (𝓝 0) := by
    simpa [Function.comp_def, sub_im, log_im] using (Complex.continuous_im.tendsto 0).comp hdiff
  have hsector : ∀ᶠ z in l, |arg (z + a)| ≤ π - δ / 2 := by
    filter_upwards [harg.abs.eventually (gt_mem_nhds (by simpa only [abs_zero] using half_pos hδ)),
      (eventually_mem_principal {z : ℂ | |arg z| ≤ π - δ}).filter_mono inf_le_right]
      with z ha hz
    linarith [abs_sub_abs_le_abs_sub (arg (z + a)) (arg z)]
  have hshift : Tendsto (fun z : ℂ => z + a) l
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π - δ / 2}) :=
    tendsto_inf.2 ⟨(tendsto_add_const_cobounded a).mono_left inf_le_left,
      tendsto_principal.2 hsector⟩
  have hR := (tendsto_stirlingRemainder_cobounded_sector (half_pos hδ)).comp hshift
  have hmain : Tendsto (fun z : ℂ => (z + a - 1 / 2) * (log (z + a) - log z)) l (𝓝 a) := by
    have h := hL.add (hdiff.const_mul (a - 1 / 2))
    simp only [mul_zero, add_zero] at h
    convert h using 1
    ext z
    ring
  have hcor := (hmain.sub_const a).add hR
  simp only [sub_self, add_zero] at hcor
  have he := (Complex.continuous_exp.tendsto 0).comp hcor
  simp only [Complex.exp_zero] at he
  have h := (IsEquivalent.refl (u := fun z : ℂ =>
    (√(2 * π) : ℂ) * exp ((z + a - 1 / 2) * log z - z))).mul
      ((isEquivalent_const_iff_tendsto one_ne_zero).2 he)
  simp only [Pi.mul_def, Function.const_apply, mul_one] at h
  refine h.congr_left ?_
  filter_upwards [hsector,
    (tendsto_add_const_cobounded a).eventually_ne_cobounded 0 |>.filter_mono inf_le_left]
    with z hz hz0
  simp only [Function.comp_apply]
  rw [Gamma_eq_sqrt_two_pi_mul_exp (Complex.mem_slitPlane_of_abs_arg_le (half_pos hδ) hz hz0),
    mul_assoc, ← Complex.exp_add]
  congr 2
  ring

end Complex
