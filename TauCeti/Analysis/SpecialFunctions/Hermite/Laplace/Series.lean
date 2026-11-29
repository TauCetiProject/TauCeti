/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral

import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Analysis.SpecialFunctions.Erf.Series
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Bound
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.Exp.PowerDecay
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# The Laplace–Hermite rotational series and its endpoint limits

This file establishes convergence, Mellin-parameter holomorphy, exact summation, and radial
endpoint limits for the Laplace–Hermite series

  `∑_{m ≥ 0} r^m / m! * He_m(y) * ∫_{u > 0} u^{s + m - 1} exp(-u² / 2 - x u) du`

and its Pochhammer–Gamma–normalized counterpart with factor `(s)_m / Γ(s + m) = 1 / Γ(s)`, for
Mellin exponent `s : ℂ`, Laplace parameter `x : ℂ`, real Hermite argument `y : ℝ`, and expansion
ratio `r : ℂ` (for absolute convergence, holomorphy in `s`, and unrescaled summation) or `r : ℝ`
(for rescaled closed-form summation and radial/Abel endpoint limits). This series encodes the
Laplace-integral core of the rotational addition formula for parabolic cylinder functions (DLMF
12.13.5) via the Laplace representation of `U(s - 1 / 2, x)` (DLMF 12.5.1) and the Hermite
polynomial specialization `D_m(y) = exp(-y² / 4) He_m(y)`.

## Mathematical overview

1. **Half-Gamma majorant and shifted tails:** For `y : ℝ` and `w : ℂ`, the Gaussian Fourier moment
   estimate `TauCeti.norm_aeval_hermite_mul_pow_div_factorial_le` (derived from
   `TauCeti.abs_aeval_hermite_mul_exp_div_factorial_le`) gives
   `‖He_m(y) w^m / m!‖ ≤ exp(y² / 2) * ((‖w‖ / √2)^m / Γ(m / 2 + 1))`.
   Applying `Real.abs_tsum_mul_pow_add_div_Gamma_div_two_add_one_le_of_abs_le_one` on `(0, 1]` and
   the polynomial-free bound `Real.abs_tsum_pow_add_div_Gamma_div_two_add_one_lt_two_mul_exp` on
   `(1, ∞)` cancels `‖r‖² u² / 2` against `exp(-u² / 2)` without losing integrability near `0`.
   Consequently, for every `M : ℕ`, `s, x, r : ℂ` with `0 < s.re + M`, and `y : ℝ`, the `M`-shifted
   tail converges absolutely whenever `‖r‖ < 1`, whenever `‖r‖ ≤ 1` and `0 < x.re`, and at the
   critical case `‖r‖ ≤ 1`, `0 ≤ x.re`, `s.re < 0`; shifting past any non-integrable initial indices
   gives norm-summability of the full series for arbitrary `s : ℂ`.
2. **Holomorphy in `s`:** Uniform domination on small disks by pairs of real exponents yields
   complex differentiability of the `M`-shifted `tsum` on `{s : ℂ | 0 < s.re + M}` whenever
   `‖r‖ < 1` or `‖r‖ ≤ 1 ∧ 0 < x.re`, and on `{s : ℂ | 0 < s.re + M ∧ s.re < 0}` at the critical
   case `‖r‖ ≤ 1 ∧ 0 ≤ x.re`, enabling analytic continuation in `s` across vertical strips.
3. **Closed form and rotational specialization:** Interchanging summation and integration via the
   exponential generating function of `Polynomial.hermite` sums the series for `0 < s.re`,
   `x, r : ℂ`, `y : ℝ`, and `‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ 0 < x.re)` to
   `∫_{u > 0} u^{s - 1} exp(-((1 + r²) u²) / 2 - (x - r y) u) du`. For real `r`, rescaling
   `v = √(1 + r²) u` yields
   `(√(1 + r²))^{-s} ∫_{v > 0} v^{s - 1} exp(-v² / 2 - ((x - r y) / √(1 + r²)) v) dv`.
   Setting `r = -tan t` (`|t| < π / 4`, or `|t| ≤ π / 4` when `0 < x.re`) yields the rotated
   Gaussian–Laplace integral at `x cos t + y sin t` with prefactor `(cos t)^s`.
4. **Radial and Abel limits on `|r| ≤ 1`:** Because the closed form holds on `|r * t| < 1` for
   `t ∈ (0, 1)` and all `x : ℂ` whenever `|r| ≤ 1` and is continuous at `t = 1`, the radial limit
   as `t → 1⁻` exists for every `x : ℂ`, `y : ℝ`, `|r| ≤ 1`, and `0 < s.re` without sign
   restrictions on `x.re`. Combining this with Abel's limit theorem
   (`Complex.tendsto_tsum_powerSeries_nhdsWithin_lt`) shows that whenever the series at any
   `|r| ≤ 1` (including the endpoints `r = ∓1`, i.e. `t = ±π / 4`) converges, its sum equals the
   rotated integral at `(x - r y) / √(1 + r²)`.
5. **Pochhammer–Gamma normalization:** Multiplying termwise by `(s)_m (Γ(s + m))⁻¹ = (Γ s)⁻¹`
   (`Complex.inv_Gamma_eq_ascPochhammer_eval_mul_inv_Gamma_add_natCast`) transfers summability
   (including unconditionally at the nonpositive integer poles `s = -n`, where every term vanishes),
   `M`-shifted tail holomorphy, closed-form `HasSum` (including complex `r` and `r = -tan t`), and
   radial limits directly to the Gamma-normalized Laplace kernel of `U(s - 1 / 2, x)`.

## Main results

* `TauCeti.mul_integral_cpow_add_nat_eq_integral_mul`: pulls `r^m / m! * He_m(y)` inside the
  shifted half-line Gaussian–Laplace integral.
* `TauCeti.integrableOn_rpow_mul_exp_mul_tsum_pow_div_Gamma_Ioc`,
  `TauCeti.integrableOn_rpow_mul_exp_mul_tsum_pow_div_Gamma_Ioi_of_pos`,
  `TauCeti.integrableOn_rpow_mul_exp_mul_tsum_pow_div_Gamma_Ioi`: integrability on `(0, a]`,
  `(a, ∞)` (`0 < a`), and `(0, ∞)` of the `M`-shifted half-Gamma Laplace majorant.
* `TauCeti.summable_integral_norm_cpow_mul_cexp_mul_hermite_add`,
  `TauCeti.summable_pow_div_factorial_mul_hermite_mul_integral_add`,
  `TauCeti.summable_pow_div_factorial_mul_hermite_mul_integral`,
  `TauCeti.summable_norm_pow_div_factorial_mul_hermite_mul_integral`: absolute summability of
  `M`-shifted and unshifted Laplace–Hermite series.
* `TauCeti.differentiableOn_tsum_pow_div_factorial_mul_hermite_mul_integral_add`,
  `TauCeti.differentiableOn_tsum_pow_div_factorial_mul_hermite_mul_integral`: holomorphy of the
  `M`-shifted and unshifted Laplace–Hermite `tsum` in the Mellin parameter `s`.
* `TauCeti.differentiableOn_tsum_pow_div_factorial_mul_hermite_mul_integral_add_re_neg_of_re_nonneg`
  (strip holomorphy on `{s : ℂ | 0 < s.re + M ∧ s.re < 0}` when `‖r‖ ≤ 1` and `0 ≤ x.re`).
* `TauCeti.hasSum_pow_div_factorial_mul_hermite_mul_integral_complex`,
  `TauCeti.hasSum_pow_div_factorial_mul_hermite_mul_integral`,
  `TauCeti.hasSum_neg_tan_pow_div_factorial_mul_hermite_mul_integral`: closed-form `HasSum`
  evaluation for complex and real `r`, and trigonometric rotational specialization (`r = -tan t`).
* `TauCeti.tendsto_tsum_mul_pow_div_factorial_mul_hermite_mul_integral_nhdsLT_one`: unrestricted
  radial limit as `t → 1⁻` for any `|r| ≤ 1`.
* `TauCeti.eq_mul_integral_of_tendsto_sum_pow_div_factorial_mul_hermite_mul_integral`,
  `TauCeti.hasSum_pow_div_factorial_mul_hermite_mul_integral_of_summable`: conditional and
  summable evaluation on `|r| ≤ 1` via Abel's limit theorem.
* `TauCeti.summable_norm_ascPochhammer_mul_hermite_mul_inv_Gamma_integral`,
  `TauCeti.differentiableOn_tsum_ascPochhammer_mul_hermite_mul_inv_Gamma_integral_add`,
  `TauCeti.differentiableOn_tsum_ascPochhammer_mul_hermite_mul_inv_Gamma_integral_add_re_neg`,
  `TauCeti.hasSum_ascPochhammer_mul_hermite_mul_inv_Gamma_integral_complex`,
  `TauCeti.hasSum_ascPochhammer_mul_hermite_mul_inv_Gamma_integral`,
  `TauCeti.hasSum_neg_tan_ascPochhammer_mul_hermite_mul_inv_Gamma_integral`,
  `TauCeti.tendsto_tsum_ascPochhammer_mul_hermite_mul_inv_Gamma_integral_nhdsLT_one`:
  Pochhammer–Gamma–normalized summability (including `s = -n`), `M`-shifted holomorphy, closed-form
  summation, and radial limits.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.5(i)](https://dlmf.nist.gov/12.5.i) and
  [§12.13(ii)](https://dlmf.nist.gov/12.13.ii).
-/

public section

open Complex Filter MeasureTheory Polynomial Real Set
open scoped Nat Topology

namespace TauCeti

/-! ### Integral-pullout identity -/

private theorem neg_sq_div_two_sub_eq (u : ℝ) (z : ℂ) :
    -(u : ℂ) ^ 2 / 2 - z * u = -(1 / 2 : ℂ) * (u : ℂ) ^ 2 - z * u := by
  ring

private theorem neg_sq_div_two_sub_eq_sub_half_mul_sq {K : Type*} [Field K] (u z : K) :
    -u ^ 2 / 2 - z * u = -z * u - (1 / 2 : K) * u ^ 2 := by
  ring

/-- Pulling `r^m / m! * He_m(y)` inside the shifted half-line Gaussian–Laplace integral turns
`u^{s + m - 1}` into `u^{s - 1} * (He_m(y) (r u)^m / m!)` for all `s x r y : ℂ` and `m : ℕ`. -/
theorem mul_integral_cpow_add_nat_eq_integral_mul (s x r y : ℂ) (m : ℕ) :
    r ^ m / (m ! : ℂ) * aeval y (hermite m) *
        (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u)) =
      ∫ u in Ioi (0 : ℝ),
        (u : ℂ) ^ (s - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u) *
          (aeval y (hermite m) * (r * u) ^ m / (m ! : ℂ)) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hcpow : (u : ℂ) ^ (s + (m : ℂ) - 1) = (u : ℂ) ^ (s - 1) * (u : ℂ) ^ m := by
    rw [add_sub_right_comm, Complex.cpow_add _ _ hu0, Complex.cpow_natCast]
  rw [hcpow, mul_pow]
  ring

/-! ### Integrability of the `M`-shifted half-Gamma Laplace majorant -/

private theorem measurable_rpow_mul_exp_mul_tsum_pow_div_Gamma (σ x q : ℝ) (M : ℕ) :
    Measurable fun u : ℝ =>
      u ^ (σ - 1) * rexp (-u ^ 2 / 2 - x * u) *
        ∑' k : ℕ, (q * u / √2) ^ (k + M) / Real.Gamma ((↑(k + M) : ℝ) / 2 + 1) :=
  (by fun_prop : Measurable fun u : ℝ => u ^ (σ - 1) * rexp (-u ^ 2 / 2 - x * u)).mul
    ((Real.continuous_tsum_pow_add_div_Gamma_div_two_add_one M).measurable.comp (by fun_prop))

/-- For `0 < σ + M` and any `a x q : ℝ`, the `M`-shifted half-Gamma Laplace majorant
`u ↦ u^{σ - 1} exp(-u² / 2 - x u) ∑_{k ≥ 0} (q u / √2)^{k + M} / Γ((k + M) / 2 + 1)` is integrable
on `(0, a]`, with no convergence restriction on `q` or `x`. -/
theorem integrableOn_rpow_mul_exp_mul_tsum_pow_div_Gamma_Ioc {σ : ℝ} {M : ℕ}
    (hσ : 0 < σ + (M : ℝ)) (a x q : ℝ) :
    IntegrableOn
      (fun u : ℝ =>
        u ^ (σ - 1) * rexp (-u ^ 2 / 2 - x * u) *
          ∑' k : ℕ, (q * u / √2) ^ (k + M) / Real.Gamma ((↑(k + M) : ℝ) / 2 + 1))
      (Ioc 0 a) := by
  rcases le_or_gt a 0 with ha | ha
  · rw [Ioc_eq_empty ha.not_gt]
    exact integrableOn_empty
  let C₀ : ℝ := 2 * rexp ((q * a / √2) ^ 2) / a ^ M
  have hmaj : IntegrableOn
      (fun u : ℝ => C₀ * (u ^ (σ + (M : ℝ) - 1) * rexp (-x * u - 1 / 2 * u ^ 2)))
      (Ioc 0 a) :=
    ((integrableOn_rpow_mul_exp_mul_sub_mul_pow (n := 2) (by norm_num) (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 2) (-x)).mono_set Ioc_subset_Ioi_self).const_mul C₀
  refine hmaj.mono'
    (measurable_rpow_mul_exp_mul_tsum_pow_div_Gamma σ x q M).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u ⟨hu0, hua⟩
  have hS_le : ‖∑' k : ℕ, (q * u / √2) ^ (k + M) / Real.Gamma ((↑(k + M) : ℝ) / 2 + 1)‖ ≤
      C₀ * u ^ M := by
    have hua1 : |u / a| ≤ 1 := by
      rw [abs_of_pos (div_pos hu0 ha), div_le_one ha]
      exact hua
    have h := Real.abs_tsum_mul_pow_add_div_Gamma_div_two_add_one_le_of_abs_le_one
      (q * a / √2) hua1 M
    have hmul : (q * a / √2) * (u / a) = q * u / √2 := by
      have ha0 : a ≠ 0 := ha.ne'
      field_simp
    rw [hmul, abs_of_pos (div_pos hu0 ha), div_pow u a M] at h
    rw [Real.norm_eq_abs]
    exact h.trans_eq (by dsimp only [C₀]; ring)
  have hrpow : u ^ (σ - 1) * u ^ M = u ^ (σ + (M : ℝ) - 1) := by
    rw [← Real.rpow_natCast u M, ← Real.rpow_add hu0, add_sub_right_comm]
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  calc u ^ (σ - 1) * rexp (-u ^ 2 / 2 - x * u) *
        ‖∑' k : ℕ, (q * u / √2) ^ (k + M) / Real.Gamma ((↑(k + M) : ℝ) / 2 + 1)‖
      ≤ u ^ (σ - 1) * rexp (-u ^ 2 / 2 - x * u) * (C₀ * u ^ M) :=
        mul_le_mul_of_nonneg_left hS_le (by positivity)
    _ = C₀ * ((u ^ (σ - 1) * u ^ M) * rexp (-u ^ 2 / 2 - x * u)) := by ring
    _ = C₀ * (u ^ (σ + (M : ℝ) - 1) * rexp (-x * u - 1 / 2 * u ^ 2)) := by
        rw [hrpow, neg_sq_div_two_sub_eq_sub_half_mul_sq]

/-- For `0 < a`, any `σ : ℝ`, and any shift `M : ℕ`, the `M`-shifted half-Gamma Laplace majorant
`u ↦ u^{σ - 1} exp(-u² / 2 - x u) ∑_{k ≥ 0} (q u / √2)^{k + M} / Γ((k + M) / 2 + 1)` is integrable
on `(a, ∞)` whenever `|q| < 1`, or `|q| ≤ 1` and `0 < x`, or `|q| ≤ 1`, `0 ≤ x`, and `σ < 0`. -/
theorem integrableOn_rpow_mul_exp_mul_tsum_pow_div_Gamma_Ioi_of_pos {a σ x q : ℝ} (ha : 0 < a)
    (M : ℕ) (hconv : |q| < 1 ∨ (|q| ≤ 1 ∧ (0 < x ∨ (0 ≤ x ∧ σ < 0)))) :
    IntegrableOn
      (fun u : ℝ =>
        u ^ (σ - 1) * rexp (-u ^ 2 / 2 - x * u) *
          ∑' k : ℕ, (q * u / √2) ^ (k + M) / Real.Gamma ((↑(k + M) : ℝ) / 2 + 1))
      (Ioi a) := by
  have htail : IntegrableOn
      (fun u : ℝ => u ^ (σ - 1) * rexp (-x * u - (1 - q ^ 2) / 2 * u ^ 2)) (Ioi a) := by
    rcases hconv with hq1 | ⟨hq1, hx⟩
    · have hq_sq : q ^ 2 < 1 := by
        rw [← sq_abs]
        exact (sq_lt_one_iff₀ (abs_nonneg q)).mpr hq1
      exact integrableOn_rpow_mul_exp_mul_sub_mul_pow_Ioi_of_pos ha (n := 2) (by norm_num)
        (by linarith) (σ - 1) (-x)
    · have hq_sq : q ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg q]
      exact integrableOn_rpow_mul_exp_mul_sub_mul_pow_Ioi_of_nonneg ha (n := 2) (by linarith)
        (hx.elim (fun hx0 => Or.inl (neg_lt_zero.mpr hx0))
          fun ⟨hx0, hσ0⟩ => Or.inr ⟨neg_nonpos.mpr hx0, by linarith⟩)
  refine (htail.const_mul 2).mono'
    (measurable_rpow_mul_exp_mul_tsum_pow_div_Gamma σ x q M).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : a < u)
  have : 0 < u := ha.trans hu
  have hS_le : ‖∑' k : ℕ, (q * u / √2) ^ (k + M) / Real.Gamma ((↑(k + M) : ℝ) / 2 + 1)‖ ≤
      2 * rexp (q ^ 2 / 2 * u ^ 2) := by
    have h1 := (Real.abs_tsum_pow_add_div_Gamma_div_two_add_one_lt_two_mul_exp
      (q * u / √2) M).le
    have hsq : (q * u / √2) ^ 2 = q ^ 2 / 2 * u ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rwa [Real.norm_eq_abs, ← hsq]
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  calc u ^ (σ - 1) * rexp (-u ^ 2 / 2 - x * u) *
        ‖∑' k : ℕ, (q * u / √2) ^ (k + M) / Real.Gamma ((↑(k + M) : ℝ) / 2 + 1)‖
      ≤ u ^ (σ - 1) * rexp (-u ^ 2 / 2 - x * u) * (2 * rexp (q ^ 2 / 2 * u ^ 2)) :=
        mul_le_mul_of_nonneg_left hS_le (by positivity)
    _ = 2 * (u ^ (σ - 1) * (rexp (-u ^ 2 / 2 - x * u) * rexp (q ^ 2 / 2 * u ^ 2))) := by ring
    _ = 2 * (u ^ (σ - 1) * rexp (-x * u - (1 - q ^ 2) / 2 * u ^ 2)) := by
        rw [← Real.exp_add]
        congr 3
        ring

/-- For `0 < σ + M`, the `M`-shifted half-Gamma Laplace majorant
`u ↦ u^{σ - 1} exp(-u² / 2 - x u) ∑_{k ≥ 0} (q u / √2)^{k + M} / Γ((k + M) / 2 + 1)` is integrable
on `(0, ∞)` whenever `|q| < 1`, or `|q| ≤ 1` and `0 < x`, or `|q| ≤ 1`, `0 ≤ x`, and `σ < 0`. -/
theorem integrableOn_rpow_mul_exp_mul_tsum_pow_div_Gamma_Ioi {σ x q : ℝ} {M : ℕ}
    (hσ : 0 < σ + (M : ℝ)) (hconv : |q| < 1 ∨ (|q| ≤ 1 ∧ (0 < x ∨ (0 ≤ x ∧ σ < 0)))) :
    IntegrableOn
      (fun u : ℝ =>
        u ^ (σ - 1) * rexp (-u ^ 2 / 2 - x * u) *
          ∑' k : ℕ, (q * u / √2) ^ (k + M) / Real.Gamma ((↑(k + M) : ℝ) / 2 + 1))
      (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact (integrableOn_rpow_mul_exp_mul_tsum_pow_div_Gamma_Ioc hσ 1 x q).union
    (integrableOn_rpow_mul_exp_mul_tsum_pow_div_Gamma_Ioi_of_pos zero_lt_one M hconv)

/-! ### Shifted-tail absolute summability -/

private noncomputable def majorantTerm (σ x q y : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  rexp (y ^ 2 / 2) *
    (u ^ (σ - 1) * rexp (-u ^ 2 / 2 - x * u) *
      ((q * u / √2) ^ m / Real.Gamma ((m : ℝ) / 2 + 1)))

private theorem norm_integrand_le_majorantTerm (s x r : ℂ) (y : ℝ) (m : ℕ) {u : ℝ} (hu : 0 < u) :
    ‖(u : ℂ) ^ (s - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u) *
        (aeval (y : ℂ) (hermite m) * (r * u) ^ m / (m ! : ℂ))‖ ≤
      majorantTerm s.re x.re ‖r‖ y m u := by
  have h1 : ‖(u : ℂ) ^ (s - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u)‖ =
      u ^ (s.re - 1) * rexp (-u ^ 2 / 2 - x.re * u) := by
    have hnorm := Nat.norm_cpow_mul_cexp_mul_sub_mul_pow 2 (1 / 2) (s - 1) (-x) hu
    have hhalf : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    simp only [Complex.neg_re, Complex.sub_re, Complex.one_re, hhalf] at hnorm
    rw [neg_sq_div_two_sub_eq_sub_half_mul_sq (u : ℂ) x, hnorm,
      ← neg_sq_div_two_sub_eq_sub_half_mul_sq u x.re]
  have h2 := norm_aeval_hermite_mul_pow_div_factorial_le m y (r * u)
  rw [norm_mul r, Complex.norm_real, Real.norm_of_nonneg hu.le] at h2
  rw [norm_mul, h1]
  calc (u ^ (s.re - 1) * rexp (-u ^ 2 / 2 - x.re * u)) *
        ‖aeval (y : ℂ) (hermite m) * (r * u) ^ m / (m ! : ℂ)‖
      ≤ (u ^ (s.re - 1) * rexp (-u ^ 2 / 2 - x.re * u)) *
          (rexp (y ^ 2 / 2) * ((‖r‖ * u / √2) ^ m / Real.Gamma ((m : ℝ) / 2 + 1))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = majorantTerm s.re x.re ‖r‖ y m u := by
        unfold majorantTerm
        ring

private theorem integrableOn_majorantTerm {σ : ℝ} {m : ℕ} (hσ : 0 < σ + (m : ℝ)) (x q y : ℝ) :
    IntegrableOn (majorantTerm σ x q y m) (Ioi 0) := by
  let C₁ : ℝ := rexp (y ^ 2 / 2) * ((q / √2) ^ m / Real.Gamma ((m : ℝ) / 2 + 1))
  have hmaj : IntegrableOn
      (fun u : ℝ => C₁ * (u ^ (σ + (m : ℝ) - 1) * rexp (-x * u - 1 / 2 * u ^ 2))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_mul_sub_mul_pow (n := 2) (by norm_num) (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 2) (-x)).const_mul C₁
  refine IntegrableOn.congr_fun hmaj ?_ measurableSet_Ioi
  intro u (hu : 0 < u)
  have hrpow : u ^ (σ + (m : ℝ) - 1) = u ^ (σ - 1) * u ^ m := by
    rw [add_sub_right_comm, Real.rpow_add hu, Real.rpow_natCast]
  unfold majorantTerm
  dsimp [C₁]
  rw [hrpow, ← neg_sq_div_two_sub_eq_sub_half_mul_sq u x, mul_div_right_comm q u, mul_pow]
  ring

private theorem summable_majorantTerm_add (σ x q y : ℝ) (M : ℕ) (u : ℝ) :
    Summable fun k : ℕ => majorantTerm σ x q y (k + M) u :=
  (((summable_nat_add_iff M).2
    (Real.summable_pow_div_Gamma_div_two_add_one (q * u / √2))).mul_left _).mul_left _

private theorem integrableOn_tsum_majorantTerm_add {σ x q : ℝ} (y : ℝ) {M : ℕ}
    (hσ : 0 < σ + (M : ℝ)) (hconv : |q| < 1 ∨ (|q| ≤ 1 ∧ (0 < x ∨ (0 ≤ x ∧ σ < 0)))) :
    IntegrableOn (fun u : ℝ => ∑' k : ℕ, majorantTerm σ x q y (k + M) u) (Ioi 0) := by
  refine IntegrableOn.congr_fun
    ((integrableOn_rpow_mul_exp_mul_tsum_pow_div_Gamma_Ioi hσ hconv).const_mul
      (rexp (y ^ 2 / 2))) ?_ measurableSet_Ioi
  intro u _
  unfold majorantTerm
  dsimp only []
  rw [tsum_mul_left, tsum_mul_left]

private theorem summable_integral_majorantTerm_add {σ x q : ℝ} (y : ℝ) (M : ℕ) (hq : 0 ≤ q)
    (hσ : 0 < σ + (M : ℝ)) (hconv : q < 1 ∨ (q ≤ 1 ∧ (0 < x ∨ (0 ≤ x ∧ σ < 0)))) :
    Summable fun k : ℕ => ∫ u in Ioi (0 : ℝ), majorantTerm σ x q y (k + M) u := by
  have hconv' : |q| < 1 ∨ (|q| ≤ 1 ∧ (0 < x ∨ (0 ≤ x ∧ σ < 0))) := by
    rwa [abs_of_nonneg hq]
  refine (hasSum_integral_of_dominated_convergence
    (fun k u => majorantTerm σ x q y (k + M) u)
    (fun k => Measurable.aestronglyMeasurable (by unfold majorantTerm; fun_prop))
    (fun k => ?_)
    (Eventually.of_forall (summable_majorantTerm_add σ x q y M))
    (integrableOn_tsum_majorantTerm_add y hσ hconv')
    (Eventually.of_forall fun u => (summable_majorantTerm_add σ x q y M u).hasSum)).summable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  exact le_of_eq (Real.norm_of_nonneg (by
    unfold majorantTerm
    exact mul_nonneg (by positivity)
      (mul_nonneg (by positivity)
        (div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le))))

/-- For every `M : ℕ` with `0 < s.re + M`, the `L¹`-norms of the `M`-shifted Laplace–Hermite
integrands on `(0, ∞)` form a summable series whenever `‖r‖ < 1`, or `‖r‖ ≤ 1` and `0 < x.re`, or
`‖r‖ ≤ 1`, `0 ≤ x.re`, and `s.re < 0`. -/
theorem summable_integral_norm_cpow_mul_cexp_mul_hermite_add {s : ℂ} (M : ℕ) (x r : ℂ) (y : ℝ)
    (hs : 0 < s.re + (M : ℝ))
    (hconv : ‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ (0 < x.re ∨ (0 ≤ x.re ∧ s.re < 0)))) :
    Summable fun k : ℕ =>
      ∫ u in Ioi (0 : ℝ),
        ‖(u : ℂ) ^ (s - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u) *
          (aeval (y : ℂ) (hermite (k + M)) * (r * u) ^ (k + M) / ((k + M)! : ℂ))‖ := by
  refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
    (summable_integral_majorantTerm_add y M (norm_nonneg r) hs hconv)
  have hint_norm : IntegrableOn
      (fun u : ℝ =>
        ‖(u : ℂ) ^ (s - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u) *
          (aeval (y : ℂ) (hermite (k + M)) * (r * u) ^ (k + M) / ((k + M)! : ℂ))‖)
      (Ioi 0) := by
    refine (integrableOn_majorantTerm (σ := s.re) (m := k + M)
      (by push_cast; linarith) x.re ‖r‖ y).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_integrand_le_majorantTerm s x r y (k + M) hu
  exact setIntegral_mono_on hint_norm
    (integrableOn_majorantTerm (by push_cast; linarith) x.re ‖r‖ y) measurableSet_Ioi
    fun u hu => norm_integrand_le_majorantTerm s x r y (k + M) hu

/-- Absolute summability of the `M`-shifted Laplace–Hermite series for any `M : ℕ` with
`0 < s.re + M`, covering all interior parameters `‖r‖ < 1` as well as the critical circle `‖r‖ = 1`
when `0 < x.re` or when `0 ≤ x.re` and `s.re < 0`. -/
theorem summable_pow_div_factorial_mul_hermite_mul_integral_add {s : ℂ} (M : ℕ) (x r : ℂ) (y : ℝ)
    (hs : 0 < s.re + (M : ℝ))
    (hconv : ‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ (0 < x.re ∨ (0 ≤ x.re ∧ s.re < 0)))) :
    Summable fun k : ℕ =>
      r ^ (k + M) / ((k + M)! : ℂ) * aeval (y : ℂ) (hermite (k + M)) *
        ∫ u in Ioi (0 : ℝ),
          (u : ℂ) ^ (s + ((k + M : ℕ) : ℂ) - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u) := by
  refine Summable.of_norm_bounded
    (summable_integral_norm_cpow_mul_cexp_mul_hermite_add M x r y hs hconv) fun k => ?_
  rw [mul_integral_cpow_add_nat_eq_integral_mul]
  exact norm_integral_le_integral_norm _

/-- Unshifted (`M = 0`) summability of the Laplace–Hermite series on the open right half-plane
`0 < s.re` whenever `‖r‖ < 1` or `‖r‖ ≤ 1 ∧ 0 < x.re`. -/
theorem summable_pow_div_factorial_mul_hermite_mul_integral {s : ℂ} (hs : 0 < s.re) (x r : ℂ)
    (y : ℝ) (hconv : ‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ 0 < x.re)) :
    Summable fun m : ℕ =>
      r ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u) := by
  have hconv' : ‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ (0 < x.re ∨ (0 ≤ x.re ∧ s.re < 0))) :=
    hconv.imp_right fun ⟨h1, h2⟩ => ⟨h1, Or.inl h2⟩
  simpa using summable_pow_div_factorial_mul_hermite_mul_integral_add 0 x r y (by simpa using hs)
    hconv'

/-- Unshifted norm-summability of the Laplace–Hermite series for arbitrary `s : ℂ` (shifting past
any non-integrable initial indices), covering `‖r‖ < 1`, `‖r‖ ≤ 1 ∧ 0 < x.re`, and the critical
case `‖r‖ ≤ 1 ∧ 0 ≤ x.re ∧ s.re < 0`. -/
theorem summable_norm_pow_div_factorial_mul_hermite_mul_integral (s x r : ℂ) (y : ℝ)
    (hconv : ‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ (0 < x.re ∨ (0 ≤ x.re ∧ s.re < 0)))) :
    Summable fun m : ℕ =>
      ‖r ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u)‖ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (-s.re)
  rw [← summable_nat_add_iff M]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_integral_norm_cpow_mul_cexp_mul_hermite_add M x r y (by linarith) hconv)
  rw [mul_integral_cpow_add_nat_eq_integral_mul]
  exact norm_integral_le_integral_norm _

/-! ### Complex differentiability in the Mellin parameter `s` -/

private theorem differentiableOn_term_add (m : ℕ) (x r : ℂ) (y : ℝ) :
    DifferentiableOn ℂ
      (fun s : ℂ =>
        r ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
          ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      {s : ℂ | 0 < s.re + (m : ℝ)} := by
  have hint : DifferentiableOn ℂ
      (fun w : ℂ => ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (w - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      {w : ℂ | 0 < w.re} := by
    simpa only [neg_sq_div_two_sub_eq] using
      differentiableOn_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi
        (b := (1 / 2 : ℂ)) (by norm_num) x
  have hcomp : DifferentiableOn ℂ
      (fun s : ℂ => ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      {s : ℂ | 0 < s.re + (m : ℝ)} :=
    hint.comp (differentiable_id.add (differentiable_const (m : ℂ))).differentiableOn
      fun s hs => by simpa using hs
  exact hcomp.const_mul (r ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m))

private theorem norm_term_le_integral_majorantTerm_add {s : ℂ} {σ₁ σ₂ : ℝ} (m : ℕ) (x r : ℂ)
    (y : ℝ) (hσ₁ : 0 < σ₁ + (m : ℝ)) (hσ₂ : 0 < σ₂ + (m : ℝ)) (hs₁ : σ₁ ≤ s.re)
    (hs₂ : s.re ≤ σ₂) :
    ‖r ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u)‖ ≤
      (∫ u in Ioi (0 : ℝ), majorantTerm σ₁ x.re ‖r‖ y m u) +
        ∫ u in Ioi (0 : ℝ), majorantTerm σ₂ x.re ‖r‖ y m u := by
  have hint₁ := integrableOn_majorantTerm hσ₁ x.re ‖r‖ y
  have hint₂ := integrableOn_majorantTerm hσ₂ x.re ‖r‖ y
  rw [mul_integral_cpow_add_nat_eq_integral_mul, ← integral_add hint₁ hint₂]
  refine norm_integral_le_of_norm_le (hint₁.add hint₂) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  refine (norm_integrand_le_majorantTerm s x r y m hu).trans ?_
  have hrpow := Real.rpow_le_rpow_add_rpow_of_mem_Icc hu (p := s.re - 1) (p₁ := σ₁ - 1)
    (p₂ := σ₂ - 1) ⟨by linarith, by linarith⟩
  unfold majorantTerm
  calc rexp (y ^ 2 / 2) *
        (u ^ (s.re - 1) * rexp (-u ^ 2 / 2 - x.re * u) *
          ((‖r‖ * u / √2) ^ m / Real.Gamma ((m : ℝ) / 2 + 1)))
      ≤ rexp (y ^ 2 / 2) *
        ((u ^ (σ₁ - 1) + u ^ (σ₂ - 1)) * rexp (-u ^ 2 / 2 - x.re * u) *
          ((‖r‖ * u / √2) ^ m / Real.Gamma ((m : ℝ) / 2 + 1))) := by gcongr
    _ = rexp (y ^ 2 / 2) *
          (u ^ (σ₁ - 1) * rexp (-u ^ 2 / 2 - x.re * u) *
            ((‖r‖ * u / √2) ^ m / Real.Gamma ((m : ℝ) / 2 + 1))) +
        rexp (y ^ 2 / 2) *
          (u ^ (σ₂ - 1) * rexp (-u ^ 2 / 2 - x.re * u) *
            ((‖r‖ * u / √2) ^ m / Real.Gamma ((m : ℝ) / 2 + 1))) := by ring

private theorem differentiableAt_tsum_add_of_ball (M : ℕ) (x r : ℂ) (y : ℝ) {s₀ : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hσ₁ : 0 < s₀.re - δ + (M : ℝ))
    (hconv : ‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ (0 < x.re ∨ (0 ≤ x.re ∧ s₀.re + δ < 0)))) :
    DifferentiableAt ℂ
      (fun s : ℂ =>
        ∑' k : ℕ,
          r ^ (k + M) / ((k + M)! : ℂ) * aeval (y : ℂ) (hermite (k + M)) *
            ∫ u in Ioi (0 : ℝ),
              (u : ℂ) ^ (s + ((k + M : ℕ) : ℂ) - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      s₀ := by
  let σ₁ : ℝ := s₀.re - δ
  let σ₂ : ℝ := s₀.re + δ
  have hconv₁ : ‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ (0 < x.re ∨ (0 ≤ x.re ∧ σ₁ < 0))) :=
    hconv.imp_right fun ⟨h1, h2⟩ =>
      ⟨h1, h2.imp_right fun ⟨h3, _⟩ => ⟨h3, by dsimp [σ₁]; linarith⟩⟩
  have hball : ∀ {s : ℂ}, s ∈ Metric.ball s₀ δ → σ₁ < s.re ∧ s.re < σ₂ :=
    fun hs => RCLike.re_mem_Ioo_of_mem_ball hs
  have hu_sum : Summable fun k : ℕ =>
      (∫ u in Ioi (0 : ℝ), majorantTerm σ₁ x.re ‖r‖ y (k + M) u) +
        ∫ u in Ioi (0 : ℝ), majorantTerm σ₂ x.re ‖r‖ y (k + M) u :=
    (summable_integral_majorantTerm_add y M (norm_nonneg r) (by dsimp [σ₁]; linarith) hconv₁).add
      (summable_integral_majorantTerm_add y M (norm_nonneg r) (by dsimp [σ₂]; linarith) hconv)
  have hdiff : DifferentiableOn ℂ
      (fun s : ℂ =>
        ∑' k : ℕ,
          r ^ (k + M) / ((k + M)! : ℂ) * aeval (y : ℂ) (hermite (k + M)) *
            ∫ u in Ioi (0 : ℝ),
              (u : ℂ) ^ (s + ((k + M : ℕ) : ℂ) - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      (Metric.ball s₀ δ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu_sum
      (fun k => (differentiableOn_term_add (k + M) x r y).mono fun s hs => ?_)
      Metric.isOpen_ball (fun k s hs => ?_)
    · have h1 := (hball hs).1
      have : 0 < s.re + ((k + M : ℕ) : ℝ) := by push_cast; dsimp [σ₁] at h1; linarith
      exact this
    · obtain ⟨hs₁, hs₂⟩ := hball hs
      exact norm_term_le_integral_majorantTerm_add (k + M) x r y
        (by push_cast; dsimp [σ₁]; linarith) (by push_cast; dsimp [σ₂]; linarith) hs₁.le hs₂.le
  exact hdiff.differentiableAt (Metric.ball_mem_nhds s₀ hδ)

/-- For every `M : ℕ`, `x : ℂ`, `y : ℝ`, and `r : ℂ` with `‖r‖ < 1` (or `‖r‖ ≤ 1` when `0 < x.re`),
the `M`-shifted Laplace–Hermite `tsum` defines a holomorphic function of `s` on the open half-plane
`{s : ℂ | 0 < s.re + M}`. -/
theorem differentiableOn_tsum_pow_div_factorial_mul_hermite_mul_integral_add (M : ℕ) (x : ℂ)
    {r : ℂ} (y : ℝ) (hconv : ‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ 0 < x.re)) :
    DifferentiableOn ℂ
      (fun s : ℂ =>
        ∑' k : ℕ,
          r ^ (k + M) / ((k + M)! : ℂ) * aeval (y : ℂ) (hermite (k + M)) *
            ∫ u in Ioi (0 : ℝ),
              (u : ℂ) ^ (s + ((k + M : ℕ) : ℂ) - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      {s : ℂ | 0 < s.re + (M : ℝ)} := by
  intro s₀ (hs₀ : 0 < s₀.re + (M : ℝ))
  exact (differentiableAt_tsum_add_of_ball M x r y (δ := (s₀.re + (M : ℝ)) / 2) (half_pos hs₀)
    (by linarith) (hconv.imp_right fun ⟨h1, h2⟩ => ⟨h1, Or.inl h2⟩)).differentiableWithinAt

/-- For `‖r‖ ≤ 1` and `0 ≤ x.re` (including `x = 0`), the `M`-shifted Laplace–Hermite `tsum` is
holomorphic on the open vertical strip `{s : ℂ | 0 < s.re + M ∧ s.re < 0}`. -/
theorem differentiableOn_tsum_pow_div_factorial_mul_hermite_mul_integral_add_re_neg_of_re_nonneg
    (M : ℕ) {x r : ℂ} (y : ℝ) (hr : ‖r‖ ≤ 1) (hx : 0 ≤ x.re) :
    DifferentiableOn ℂ
      (fun s : ℂ =>
        ∑' k : ℕ,
          r ^ (k + M) / ((k + M)! : ℂ) * aeval (y : ℂ) (hermite (k + M)) *
            ∫ u in Ioi (0 : ℝ),
              (u : ℂ) ^ (s + ((k + M : ℕ) : ℂ) - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      {s : ℂ | 0 < s.re + (M : ℝ) ∧ s.re < 0} := by
  rintro s₀ ⟨hs₀M : 0 < s₀.re + (M : ℝ), hs₀0 : s₀.re < 0⟩
  let δ : ℝ := min ((s₀.re + (M : ℝ)) / 2) (-s₀.re / 2)
  have hδ : 0 < δ := lt_min (half_pos hs₀M) (by linarith)
  have hσ₁ : 0 < s₀.re - δ + (M : ℝ) := by
    linarith [min_le_left ((s₀.re + (M : ℝ)) / 2) (-s₀.re / 2)]
  have hσ₂ : s₀.re + δ < 0 := by
    linarith [min_le_right ((s₀.re + (M : ℝ)) / 2) (-s₀.re / 2)]
  exact (differentiableAt_tsum_add_of_ball M x r y hδ hσ₁
    (Or.inr ⟨hr, Or.inr ⟨hx, hσ₂⟩⟩)).differentiableWithinAt

/-- Unshifted (`M = 0`) holomorphy of the Laplace–Hermite `tsum` on the open right half-plane
`{s : ℂ | 0 < s.re}` whenever `‖r‖ < 1` or `‖r‖ ≤ 1 ∧ 0 < x.re`. -/
theorem differentiableOn_tsum_pow_div_factorial_mul_hermite_mul_integral (x : ℂ) {r : ℂ} (y : ℝ)
    (hconv : ‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ 0 < x.re)) :
    DifferentiableOn ℂ
      (fun s : ℂ =>
        ∑' m : ℕ,
          r ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
            ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      {s : ℂ | 0 < s.re} := by
  simpa using differentiableOn_tsum_pow_div_factorial_mul_hermite_mul_integral_add 0 x y hconv

/-! ### Exact `HasSum` evaluation and rotational specialization -/

/-- Closed-form `HasSum` evaluation of the Laplace–Hermite series for complex `r : ℂ`: for
`0 < s.re`, `x r : ℂ`, and `y : ℝ` with `‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ 0 < x.re)`,
`∑_{m ≥ 0} r^m / m! * He_m(y) ∫_{u > 0} u^{s + m - 1} exp(-u² / 2 - x u) du` sums to
`∫_{u > 0} u^{s - 1} exp(-((1 + r²) u²) / 2 - (x - r y) u) du`. -/
theorem hasSum_pow_div_factorial_mul_hermite_mul_integral_complex {s : ℂ} (hs : 0 < s.re)
    (x : ℂ) (y : ℝ) {r : ℂ} (hr : ‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ 0 < x.re)) :
    HasSum
      (fun m : ℕ =>
        r ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
          ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      (∫ u in Ioi (0 : ℝ),
        (u : ℂ) ^ (s - 1) *
          cexp (-((1 + r ^ 2) * (u : ℂ) ^ 2) / 2 - (x - r * y) * u)) := by
  let F : ℕ → ℝ → ℂ := fun m u =>
    (u : ℂ) ^ (s - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u) *
      (aeval (y : ℂ) (hermite m) * (r * u) ^ m / (m ! : ℂ))
  let f : ℝ → ℂ := fun u =>
    (u : ℂ) ^ (s - 1) * cexp (-((1 + r ^ 2) * (u : ℂ) ^ 2) / 2 - (x - r * y) * u)
  -- Interchange sum and integral by dominated convergence against `majorantTerm`.
  have hr' : ‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ (0 < x.re ∨ (0 ≤ x.re ∧ s.re < 0))) :=
    hr.imp_right fun ⟨h1, h2⟩ => ⟨h1, Or.inl h2⟩
  have hdom : HasSum (fun m : ℕ => ∫ u in Ioi (0 : ℝ), F m u) (∫ u in Ioi (0 : ℝ), f u) := by
    refine hasSum_integral_of_dominated_convergence (majorantTerm s.re x.re ‖r‖ y)
      (fun m => Measurable.aestronglyMeasurable (by fun_prop))
      (fun m => ?_) ?_ ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact norm_integrand_le_majorantTerm s x r y m hu
    · exact Eventually.of_forall fun u => by
        simpa only [Nat.add_zero] using summable_majorantTerm_add s.re x.re ‖r‖ y 0 u
    · have hint := integrableOn_tsum_majorantTerm_add (σ := s.re) (x := x.re) (q := ‖r‖) (M := 0)
        y (by simpa using hs) (by rwa [abs_of_nonneg (norm_nonneg r)])
      simpa only [Nat.add_zero] using hint.integrable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hgen := (Polynomial.hasSum_hermite_generating_function (y : ℂ) (r * u)).mul_left
        ((u : ℂ) ^ (s - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      have hf_eq : (u : ℂ) ^ (s - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u) *
          cexp ((y : ℂ) * (r * u) - (r * u) ^ 2 / 2) = f u := by
        dsimp only [f]
        rw [mul_assoc, ← Complex.exp_add]
        refine congrArg (fun w => (u : ℂ) ^ (s - 1) * cexp w) ?_
        ring
      exact hf_eq ▸ hgen
  exact hdom.congr_fun fun m => mul_integral_cpow_add_nat_eq_integral_mul s x r (y : ℂ) m

/-- Closed-form `HasSum` evaluation of the Laplace–Hermite series: for `0 < s.re`, `x : ℂ`,
`y r : ℝ`, and `|r| < 1` (or `|r| ≤ 1` when `0 < x.re`), the series sums to the rotated and
rescaled Gaussian–Laplace integral at `(x - r y) / √(1 + r²)`. -/
theorem hasSum_pow_div_factorial_mul_hermite_mul_integral {s : ℂ} (hs : 0 < s.re) (x : ℂ) (y : ℝ)
    {r : ℝ} (hr : |r| < 1 ∨ (|r| ≤ 1 ∧ 0 < x.re)) :
    HasSum
      (fun m : ℕ =>
        (r : ℂ) ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
          ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      ((Real.sqrt (1 + r ^ 2) : ℂ) ^ (-s) *
        ∫ v in Ioi (0 : ℝ),
          (v : ℂ) ^ (s - 1) *
            cexp (-(v : ℂ) ^ 2 / 2 - ((x - r * y) / Real.sqrt (1 + r ^ 2)) * v)) := by
  have hrC : ‖(r : ℂ)‖ < 1 ∨ (‖(r : ℂ)‖ ≤ 1 ∧ 0 < x.re) := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hr
  let c : ℝ := Real.sqrt (1 + r ^ 2)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : (c : ℂ) ^ 2 = 1 + (r : ℂ) ^ 2 := by
    have h : c ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
    exact_mod_cast h
  have hscale := integral_cpow_mul_cexp_neg_mul_sq_mul_sq_sub_mul_Ioi_eq_cpow_mul_integral hc
    (1 / 2) s (x - r * y)
  simp_rw [← neg_sq_div_two_sub_eq] at hscale
  rw [← hscale]
  have hint_eq :
      (∫ u in Ioi (0 : ℝ),
          (u : ℂ) ^ (s - 1) *
            cexp (-((1 + (r : ℂ) ^ 2) * (u : ℂ) ^ 2) / 2 - (x - (r : ℂ) * y) * u)) =
        ∫ u in Ioi (0 : ℝ),
          (u : ℂ) ^ (s - 1) *
            cexp (-((1 / 2 : ℂ) * (c : ℂ) ^ 2) * (u : ℂ) ^ 2 - (x - (r : ℂ) * y) * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    congr 2
    rw [hc_sq]
    ring
  rw [← hint_eq]
  exact hasSum_pow_div_factorial_mul_hermite_mul_integral_complex hs x y hrC

/-- Trigonometric form of the Laplace–Hermite rotational identity (the Laplace core of DLMF
12.13.5): for `0 < s.re`, `x : ℂ`, `y : ℝ`, and `|t| < π / 4` (or `|t| ≤ π / 4` when `0 < x.re`),
setting `r = -tan t` evaluates the series to `(cos t)^s` times the Gaussian–Laplace integral at the
rotated argument `x cos t + y sin t`. -/
theorem hasSum_neg_tan_pow_div_factorial_mul_hermite_mul_integral {s : ℂ} (hs : 0 < s.re) (x : ℂ)
    (y : ℝ) {t : ℝ} (ht : |t| < π / 4 ∨ (|t| ≤ π / 4 ∧ 0 < x.re)) :
    HasSum
      (fun m : ℕ =>
        ((-Real.tan t : ℝ) : ℂ) ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
          ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      ((Real.cos t : ℂ) ^ s *
        ∫ v in Ioi (0 : ℝ),
          (v : ℂ) ^ (s - 1) *
            cexp (-(v : ℂ) ^ 2 / 2 - (x * Real.cos t + y * Real.sin t) * v)) := by
  have ht_le : |t| ≤ π / 4 := ht.elim le_of_lt And.left
  have ht_Ioo : t ∈ Ioo (-(π / 2)) (π / 2) := by
    obtain ⟨h1, h2⟩ := abs_le.mp ht_le
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpi4_Ioo : π / 4 ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnpi4_Ioo : -(π / 4) ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht_Ioo
  have htan : |-Real.tan t| < 1 ∨ (|-Real.tan t| ≤ 1 ∧ 0 < x.re) := by
    rw [abs_neg]
    rcases ht with hlt | ⟨hle, hx⟩
    · obtain ⟨h1, h2⟩ := abs_lt.mp hlt
      refine Or.inl (abs_lt.mpr ⟨?_, ?_⟩)
      · have h := Real.strictMonoOn_tan hnpi4_Ioo ht_Ioo h1
        rwa [Real.tan_neg, Real.tan_pi_div_four] at h
      · have h := Real.strictMonoOn_tan ht_Ioo hpi4_Ioo h2
        rwa [Real.tan_pi_div_four] at h
    · obtain ⟨h1, h2⟩ := abs_le.mp hle
      refine Or.inr ⟨abs_le.mpr ⟨?_, ?_⟩, hx⟩
      · have h := Real.strictMonoOn_tan.monotoneOn hnpi4_Ioo ht_Ioo h1
        rwa [Real.tan_neg, Real.tan_pi_div_four] at h
      · have h := Real.strictMonoOn_tan.monotoneOn ht_Ioo hpi4_Ioo h2
        rwa [Real.tan_pi_div_four] at h
  have hsum := hasSum_pow_div_factorial_mul_hermite_mul_integral hs x y htan
  have hsqrt : Real.sqrt (1 + (-Real.tan t) ^ 2) = (Real.cos t)⁻¹ := by
    rw [neg_sq, ← inv_inv (Real.sqrt (1 + Real.tan t ^ 2)), Real.inv_sqrt_one_add_tan_sq hcos]
  have harg : (x - ((-Real.tan t : ℝ) : ℂ) * (y : ℂ)) / ((Real.cos t)⁻¹ : ℝ) =
      x * Real.cos t + y * Real.sin t := by
    have hcos0 : (Real.cos t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos.ne'
    rw [Real.tan_eq_sin_div_cos, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_inv]
    field_simp
    ring
  rw [hsqrt, harg, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hcos.le, Complex.cpow_neg,
    inv_inv] at hsum
  exact hsum

/-! ### Radial limit as `t → 1⁻` and conditional endpoint evaluation via Abel's theorem -/

/-- Unrestricted radial limit as `t → 1⁻` for the Laplace–Hermite series: for every `0 < s.re`,
`x : ℂ`, `y : ℝ`, and `|r| ≤ 1` (with no restriction on `x.re`), the damped series with ratio
`r * t` converges as `t → 1⁻` to `(√(1 + r²))^{-s}` times the Gaussian–Laplace integral at
`(x - r y) / √(1 + r²)`. -/
theorem tendsto_tsum_mul_pow_div_factorial_mul_hermite_mul_integral_nhdsLT_one {s : ℂ}
    (hs : 0 < s.re) (x : ℂ) (y : ℝ) {r : ℝ} (hr : |r| ≤ 1) :
    Tendsto
      (fun t : ℝ =>
        ∑' m : ℕ,
          ((r * t : ℝ) : ℂ) ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
            ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      (𝓝[<] 1)
      (𝓝 ((Real.sqrt (1 + r ^ 2) : ℂ) ^ (-s) *
        ∫ v in Ioi (0 : ℝ),
          (v : ℂ) ^ (s - 1) *
            cexp (-(v : ℂ) ^ 2 / 2 - ((x - r * y) / Real.sqrt (1 + r ^ 2)) * v))) := by
  let I : ℂ → ℂ := fun z =>
    ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (s - 1) * cexp (-(v : ℂ) ^ 2 / 2 - z * v)
  have hI_cont : Continuous I := by
    have hdiff : Differentiable ℂ I := fun z => by
      have hz := (hasDerivAt_integral_cpow_mul_cexp_mul_sub_mul_pow_Ioi (n := 2) (b := 1 / 2)
        (s := s - 1) (by norm_num) (by norm_num) (by simpa using hs) (-z)).comp z
        (hasDerivAt_neg z)
      refine (hz.congr_of_eventuallyEq (.of_forall fun w => ?_)).differentiableAt
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      rw [neg_sq_div_two_sub_eq_sub_half_mul_sq (v : ℂ) w, neg_mul]
    exact hdiff.continuous
  let g : ℝ → ℂ := fun t =>
    (Real.sqrt (1 + (r * t) ^ 2) : ℂ) ^ (-s) *
      I ((x - ((r * t : ℝ) : ℂ) * y) / Real.sqrt (1 + (r * t) ^ 2))
  have hcpow_cont : Continuous fun t : ℝ => (Real.sqrt (1 + (r * t) ^ 2) : ℂ) ^ (-s) := by
    refine Continuous.cpow
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (by fun_prop)))
      continuous_const fun t =>
      Complex.ofReal_mem_slitPlane.mpr (Real.sqrt_pos.mpr (by positivity))
  have harg_cont :
      Continuous fun t : ℝ =>
        (x - ((r * t : ℝ) : ℂ) * y) / (Real.sqrt (1 + (r * t) ^ 2) : ℂ) := by
    refine Continuous.div (by fun_prop)
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (by fun_prop))) fun t =>
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hg_cont : Continuous g := hcpow_cont.mul (hI_cont.comp harg_cont)
  have hg1 : g 1 = (Real.sqrt (1 + r ^ 2) : ℂ) ^ (-s) *
      I ((x - r * y) / Real.sqrt (1 + r ^ 2)) := by
    dsimp [g]
    simp
  have htend : Tendsto g (𝓝[<] 1) (𝓝 (g 1)) := (hg_cont.tendsto 1).mono_left nhdsWithin_le_nhds
  rw [hg1] at htend
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
  have hrt : |r * t| < 1 := by
    rw [abs_mul, abs_of_pos ht0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left ht0.le hr) ht1
  exact (hasSum_pow_div_factorial_mul_hermite_mul_integral hs x y (Or.inl hrt)).tsum_eq.symm

/-- For `0 < s.re`, `x : ℂ`, `y : ℝ`, and `|r| ≤ 1`, whenever the partial sums of the
Laplace–Hermite series converge to `L` (including conditional convergence on `|r| = 1` with
`x.re ≤ 0`), `L` equals `(√(1 + r²))^{-s}` times the Gaussian–Laplace integral at
`(x - r y) / √(1 + r²)`. -/
theorem eq_mul_integral_of_tendsto_sum_pow_div_factorial_mul_hermite_mul_integral {s : ℂ}
    (hs : 0 < s.re) {x : ℂ} {y r : ℝ} (hr : |r| ≤ 1) {L : ℂ}
    (hL : Tendsto
      (fun N : ℕ =>
        ∑ m ∈ Finset.range N,
          (r : ℂ) ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
            ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      atTop (𝓝 L)) :
    L = (Real.sqrt (1 + r ^ 2) : ℂ) ^ (-s) *
      ∫ v in Ioi (0 : ℝ),
        (v : ℂ) ^ (s - 1) *
          cexp (-(v : ℂ) ^ 2 / 2 - ((x - r * y) / Real.sqrt (1 + r ^ 2)) * v) := by
  have habel := tendsto_map'_iff.mp (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hL)
  have habel' : Tendsto
      (fun t : ℝ =>
        ∑' m : ℕ,
          ((r * t : ℝ) : ℂ) ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
            ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      (𝓝[<] 1) (𝓝 L) := by
    refine habel.congr fun t => tsum_congr fun m => ?_
    have hpow : (r : ℂ) ^ m * (t : ℂ) ^ m = ((r * t : ℝ) : ℂ) ^ m := by
      rw [← mul_pow, Complex.ofReal_mul]
    calc (r : ℂ) ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
            (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u)) *
            (t : ℂ) ^ m
        = ((r : ℂ) ^ m * (t : ℂ) ^ m) / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
            ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u) := by
          ring
      _ = ((r * t : ℝ) : ℂ) ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
            ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u) := by
          rw [hpow]
  exact tendsto_nhds_unique habel'
    (tendsto_tsum_mul_pow_div_factorial_mul_hermite_mul_integral_nhdsLT_one hs x y hr)

/-- Whenever the Laplace–Hermite series is `Summable` for `0 < s.re` and `|r| ≤ 1`, its sum is
`(√(1 + r²))^{-s}` times the Gaussian–Laplace integral at `(x - r y) / √(1 + r²)`. -/
theorem hasSum_pow_div_factorial_mul_hermite_mul_integral_of_summable {s : ℂ}
    (hs : 0 < s.re) {x : ℂ} {y r : ℝ} (hr : |r| ≤ 1)
    (hsum : Summable fun m : ℕ =>
      (r : ℂ) ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u)) :
    HasSum
      (fun m : ℕ =>
        (r : ℂ) ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) *
          ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      ((Real.sqrt (1 + r ^ 2) : ℂ) ^ (-s) *
        ∫ v in Ioi (0 : ℝ),
          (v : ℂ) ^ (s - 1) *
            cexp (-(v : ℂ) ^ 2 / 2 - ((x - r * y) / Real.sqrt (1 + r ^ 2)) * v)) := by
  have heq := eq_mul_integral_of_tendsto_sum_pow_div_factorial_mul_hermite_mul_integral hs hr
    hsum.hasSum.tendsto_sum_nat
  exact heq ▸ hsum.hasSum

/-! ### Pochhammer–Gamma–normalized Laplace–Hermite series -/

private theorem ascPochhammer_mul_hermite_mul_inv_Gamma_eq (s r : ℂ) (y : ℝ) (m : ℕ) (I : ℂ) :
    r ^ m / (m ! : ℂ) * (ascPochhammer ℂ m).eval s * aeval (y : ℂ) (hermite m) *
        (Complex.Gamma (s + m))⁻¹ * I =
      (Complex.Gamma s)⁻¹ * (r ^ m / (m ! : ℂ) * aeval (y : ℂ) (hermite m) * I) := by
  rw [Complex.inv_Gamma_eq_ascPochhammer_eval_mul_inv_Gamma_add_natCast s m]
  ring

/-- Norm-summability of the Pochhammer–Gamma–normalized Laplace–Hermite series, covering the
interior disk `‖r‖ < 1`, the boundary conditions `0 < x.re` and `0 ≤ x.re ∧ s.re < 0` on
`‖r‖ ≤ 1`, and unconditionally `s = -n` (`n : ℕ`), where `(s)_m (Γ(s + m))⁻¹ = (Γ(-n))⁻¹ = 0`
makes every term vanish. -/
theorem summable_norm_ascPochhammer_mul_hermite_mul_inv_Gamma_integral {s x r : ℂ} (y : ℝ)
    (hconv : (∃ n : ℕ, s = -n) ∨ ‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ (0 < x.re ∨ (0 ≤ x.re ∧ s.re < 0)))) :
    Summable fun m : ℕ =>
      ‖r ^ m / (m ! : ℂ) * (ascPochhammer ℂ m).eval s * aeval (y : ℂ) (hermite m) *
        (Complex.Gamma (s + m))⁻¹ *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u)‖ := by
  simp_rw [ascPochhammer_mul_hermite_mul_inv_Gamma_eq, norm_mul (Complex.Gamma s)⁻¹]
  rcases hconv with ⟨n, rfl⟩ | hconv'
  · simp [Complex.Gamma_neg_nat_eq_zero]
  · exact (summable_norm_pow_div_factorial_mul_hermite_mul_integral s x r y hconv').mul_left _

/-- Holomorphy in `s` of the `M`-shifted Pochhammer–Gamma–normalized Laplace–Hermite tail on
`{s : ℂ | 0 < s.re + M}` whenever `‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ 0 < x.re)`. -/
theorem differentiableOn_tsum_ascPochhammer_mul_hermite_mul_inv_Gamma_integral_add
    (M : ℕ) (x : ℂ) {r : ℂ} (y : ℝ) (hconv : ‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ 0 < x.re)) :
    DifferentiableOn ℂ
      (fun s : ℂ =>
        ∑' k : ℕ,
          r ^ (k + M) / ((k + M)! : ℂ) * (ascPochhammer ℂ (k + M)).eval s *
            aeval (y : ℂ) (hermite (k + M)) * (Complex.Gamma (s + ((k + M : ℕ) : ℂ)))⁻¹ *
            ∫ u in Ioi (0 : ℝ),
              (u : ℂ) ^ (s + ((k + M : ℕ) : ℂ) - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      {s : ℂ | 0 < s.re + (M : ℝ)} := by
  simp_rw [ascPochhammer_mul_hermite_mul_inv_Gamma_eq, tsum_mul_left]
  exact Complex.differentiable_one_div_Gamma.differentiableOn.mul
    (differentiableOn_tsum_pow_div_factorial_mul_hermite_mul_integral_add M x y hconv)

/-- Holomorphy in `s` of the `M`-shifted Pochhammer–Gamma–normalized Laplace–Hermite tail on the
vertical strip `{s : ℂ | 0 < s.re + M ∧ s.re < 0}` when `‖r‖ ≤ 1` and `0 ≤ x.re`. -/
theorem differentiableOn_tsum_ascPochhammer_mul_hermite_mul_inv_Gamma_integral_add_re_neg
    (M : ℕ) {x r : ℂ} (y : ℝ) (hr : ‖r‖ ≤ 1) (hx : 0 ≤ x.re) :
    DifferentiableOn ℂ
      (fun s : ℂ =>
        ∑' k : ℕ,
          r ^ (k + M) / ((k + M)! : ℂ) * (ascPochhammer ℂ (k + M)).eval s *
            aeval (y : ℂ) (hermite (k + M)) * (Complex.Gamma (s + ((k + M : ℕ) : ℂ)))⁻¹ *
            ∫ u in Ioi (0 : ℝ),
              (u : ℂ) ^ (s + ((k + M : ℕ) : ℂ) - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      {s : ℂ | 0 < s.re + (M : ℝ) ∧ s.re < 0} := by
  simp_rw [ascPochhammer_mul_hermite_mul_inv_Gamma_eq, tsum_mul_left]
  exact Complex.differentiable_one_div_Gamma.differentiableOn.mul
    (differentiableOn_tsum_pow_div_factorial_mul_hermite_mul_integral_add_re_neg_of_re_nonneg
      M y hr hx)

/-- Pochhammer–Gamma–normalized `HasSum` for complex `r : ℂ`: for `0 < s.re`, `x r : ℂ`, and
`y : ℝ` with `‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ 0 < x.re)`, the factor `(s)_m (Γ(s + m))⁻¹` cancels to
`(Γ s)⁻¹` term-by-term. -/
theorem hasSum_ascPochhammer_mul_hermite_mul_inv_Gamma_integral_complex
    {s : ℂ} (hs : 0 < s.re) (x : ℂ) (y : ℝ) {r : ℂ} (hr : ‖r‖ < 1 ∨ (‖r‖ ≤ 1 ∧ 0 < x.re)) :
    HasSum
      (fun m : ℕ =>
        r ^ m / (m ! : ℂ) * (ascPochhammer ℂ m).eval s * aeval (y : ℂ) (hermite m) *
          (Complex.Gamma (s + m))⁻¹ *
          ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      ((Complex.Gamma s)⁻¹ *
        ∫ u in Ioi (0 : ℝ),
          (u : ℂ) ^ (s - 1) *
            cexp (-((1 + r ^ 2) * (u : ℂ) ^ 2) / 2 - (x - r * y) * u)) := by
  simp_rw [ascPochhammer_mul_hermite_mul_inv_Gamma_eq]
  exact (hasSum_pow_div_factorial_mul_hermite_mul_integral_complex hs x y hr).mul_left
    (Complex.Gamma s)⁻¹

/-- Pochhammer–Gamma–normalized `HasSum` for real `r : ℝ`. -/
theorem hasSum_ascPochhammer_mul_hermite_mul_inv_Gamma_integral
    {s : ℂ} (hs : 0 < s.re) (x : ℂ) (y : ℝ) {r : ℝ} (hr : |r| < 1 ∨ (|r| ≤ 1 ∧ 0 < x.re)) :
    HasSum
      (fun m : ℕ =>
        (r : ℂ) ^ m / (m ! : ℂ) * (ascPochhammer ℂ m).eval s * aeval (y : ℂ) (hermite m) *
          (Complex.Gamma (s + m))⁻¹ *
          ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      ((Real.sqrt (1 + r ^ 2) : ℂ) ^ (-s) * (Complex.Gamma s)⁻¹ *
        ∫ v in Ioi (0 : ℝ),
          (v : ℂ) ^ (s - 1) *
            cexp (-(v : ℂ) ^ 2 / 2 - ((x - r * y) / Real.sqrt (1 + r ^ 2)) * v)) := by
  simp_rw [ascPochhammer_mul_hermite_mul_inv_Gamma_eq]
  simpa only [mul_left_comm (Complex.Gamma s)⁻¹, mul_assoc] using
    (hasSum_pow_div_factorial_mul_hermite_mul_integral hs x y hr).mul_left (Complex.Gamma s)⁻¹

/-- Pochhammer–Gamma–normalized trigonometric rotational `HasSum` (`r = -tan t`), giving the
Gamma-normalized Laplace kernel identity underlying DLMF 12.13.5 for `0 < s.re`, `x : ℂ`, `y : ℝ`,
and `|t| < π / 4 ∨ (|t| ≤ π / 4 ∧ 0 < x.re)`. -/
theorem hasSum_neg_tan_ascPochhammer_mul_hermite_mul_inv_Gamma_integral
    {s : ℂ} (hs : 0 < s.re) (x : ℂ) (y : ℝ) {t : ℝ}
    (ht : |t| < π / 4 ∨ (|t| ≤ π / 4 ∧ 0 < x.re)) :
    HasSum
      (fun m : ℕ =>
        ((-Real.tan t : ℝ) : ℂ) ^ m / (m ! : ℂ) * (ascPochhammer ℂ m).eval s *
          aeval (y : ℂ) (hermite m) * (Complex.Gamma (s + m))⁻¹ *
          ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      ((Real.cos t : ℂ) ^ s * (Complex.Gamma s)⁻¹ *
        ∫ v in Ioi (0 : ℝ),
          (v : ℂ) ^ (s - 1) *
            cexp (-(v : ℂ) ^ 2 / 2 - (x * Real.cos t + y * Real.sin t) * v)) := by
  simp_rw [ascPochhammer_mul_hermite_mul_inv_Gamma_eq]
  simpa only [mul_left_comm (Complex.Gamma s)⁻¹, mul_assoc] using
    (hasSum_neg_tan_pow_div_factorial_mul_hermite_mul_integral hs x y ht).mul_left
      (Complex.Gamma s)⁻¹

/-- Pochhammer–Gamma–normalized unrestricted radial limit as `t → 1⁻` for `0 < s.re`, `x : ℂ`,
`y : ℝ`, and `|r| ≤ 1`. -/
theorem tendsto_tsum_ascPochhammer_mul_hermite_mul_inv_Gamma_integral_nhdsLT_one
    {s : ℂ} (hs : 0 < s.re) (x : ℂ) (y : ℝ) {r : ℝ} (hr : |r| ≤ 1) :
    Tendsto
      (fun t : ℝ =>
        ∑' m : ℕ,
          ((r * t : ℝ) : ℂ) ^ m / (m ! : ℂ) * (ascPochhammer ℂ m).eval s *
            aeval (y : ℂ) (hermite m) * (Complex.Gamma (s + m))⁻¹ *
            ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + m - 1) * cexp (-(u : ℂ) ^ 2 / 2 - x * u))
      (𝓝[<] 1)
      (𝓝 ((Real.sqrt (1 + r ^ 2) : ℂ) ^ (-s) * (Complex.Gamma s)⁻¹ *
        ∫ v in Ioi (0 : ℝ),
          (v : ℂ) ^ (s - 1) *
            cexp (-(v : ℂ) ^ 2 / 2 - ((x - r * y) / Real.sqrt (1 + r ^ 2)) * v))) := by
  simp_rw [ascPochhammer_mul_hermite_mul_inv_Gamma_eq, tsum_mul_left]
  simpa only [mul_left_comm (Complex.Gamma s)⁻¹, mul_assoc] using
    (tendsto_tsum_mul_pow_div_factorial_mul_hermite_mul_integral_nhdsLT_one hs x y hr).const_mul
      (Complex.Gamma s)⁻¹

end TauCeti
