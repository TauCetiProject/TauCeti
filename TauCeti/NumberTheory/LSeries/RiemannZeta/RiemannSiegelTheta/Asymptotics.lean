/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
public import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannSiegelTheta.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The Stirling asymptotic of the Riemann–Siegel theta function

Writing `log Γ` at `z = 1/4 + iT/2` as Stirling's main term plus the remainder
`R = TauCeti.stirlingRemainder` gives the identity
`ϑ(T) = (T/2) log |z| - (arg z)/4 - T/2 - (T/2) log π + Im R(z)`
(`TauCeti.riemannSiegelTheta_eq_add_im_stirlingRemainder`). For `T > 0`, the three error terms
against `(T/2) log (T/(2πe)) - π/8` are at most `1/(16T)` (the modulus, from
`Complex.log_norm_sub_log_abs_im` and `Real.log_le_sub_one_of_pos`), `1/(8T)` (the argument,
from `Complex.arg_eq_pi_div_two_sub_arctan_of_im_pos` and `Real.arctan_le_self`), and `1/(3T)`
(the remainder, from `TauCeti.norm_stirlingRemainder_lt_of_re_nonneg`).

## Main results

* `TauCeti.riemannSiegelTheta_eq_add_im_stirlingRemainder`: the exact Stirling form of `ϑ`.
* `TauCeti.abs_riemannSiegelTheta_sub_le`: the explicit asymptotic
  `|ϑ(T) - ((T/2) log (T/(2πe)) - π/8)| ≤ 1/T` for `T > 0`, and its `O(1/T)` form
  `TauCeti.isBigO_riemannSiegelTheta_sub`.
* `TauCeti.abs_riemannSiegelTheta_sub_sub_lt`: the first correction `1 / (48 * T)` with an explicit
  cubic error, using `TauCeti.norm_stirlingSeriesRemainder_two_lt_of_re_nonneg`.
* `TauCeti.riemannSiegelTheta_div_pi_add_one_sub_sub_eq`: the exact conversion to the normalized
  error centered at `7 / 8`.
* `TauCeti.abs_riemannSiegelTheta_div_pi_add_one_sub_sub_le`: the bound `1 / (π * T)` for that
  normalized error.
* `TauCeti.riemannSiegelTheta_div_pi_add_one_sub_bounds`: the strict bracket around `7 / 8` for the
  difference between `ϑ(T)/π + 1` and `(T/(2π)) log(T/(2πe))` at `T ≥ exp 1`.

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed. (revised by
  D. R. Heath-Brown), §9.3.
* F. W. J. Olver, *Asymptotics and Special Functions*, Chapter 8, §4, eq. (8.4.06).
* R. P. Brent, *On asymptotic approximations to the log-Gamma and Riemann–Siegel theta functions*,
  J. Aust. Math. Soc. 107 (2019), 319–337, §4, for the theta expansion and its first correction.
* T. J. Stieltjes, *Sur le développement de `log Γ(a)`*, J. Math. Pures Appl. (4) 5 (1889),
  425–444, for the `1 / (6 * ‖z‖)` right half-plane bound on the Stirling remainder.
-/

public section

open Complex Filter Asymptotics
open scoped Real

namespace TauCeti

/-- **The Stirling form of `ϑ`.** At `z = 1/4 + iT/2`,
`ϑ(T) = (T/2) log |z| - (arg z)/4 - T/2 - (T/2) log π + Im R(z)`, where `R` is the Stirling
remainder `TauCeti.stirlingRemainder`. -/
theorem riemannSiegelTheta_eq_add_im_stirlingRemainder (T : ℝ) :
    riemannSiegelTheta T =
      T / 2 * Real.log ‖(1 / 4 + (T : ℂ) / 2 * I)‖ - (1 / 4 + (T : ℂ) / 2 * I).arg / 4 - T / 2 -
        T / 2 * Real.log π + (stirlingRemainder (1 / 4 + (T : ℂ) / 2 * I)).im := by
  rw [riemannSiegelTheta_eq_im_logGamma_sub, logGamma_eq_add_stirlingRemainder]
  simp only [add_im, sub_im, mul_im, log_re, log_im, ofReal_im]
  simp only [one_div, sub_re, add_re, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self',
    mul_re, div_ofNat_re, ofReal_re, I_re, mul_zero, div_ofNat_im, ofReal_im, zero_div, I_im,
    mul_one, sub_self, add_zero, inv_im, im_ofNat, neg_zero, zero_add, sub_zero]
  ring

/-- Transfer an inverse-power norm bound on a Stirling remainder to its imaginary part at
`1 / 4 + iT / 2`, using the lower bound `T / 2` for the modulus at positive height. -/
private theorem abs_im_stirlingSeriesRemainder_quarter_add_lt_of_norm_lt
    {T c : ℝ} {n k : ℕ} (hT : 0 < T)
    (hbound : ‖stirlingSeriesRemainder n (1 / 4 + (T : ℂ) / 2 * I)‖ <
      1 / (c * ‖(1 / 4 + (T : ℂ) / 2 * I)‖ ^ k)) :
    |(stirlingSeriesRemainder n (1 / 4 + (T : ℂ) / 2 * I)).im| < 1 / (c * (T / 2) ^ k) := by
  set z : ℂ := 1 / 4 + (T : ℂ) / 2 * I
  have him : z.im = T / 2 := by simp [z]
  have hnorm : T / 2 ≤ ‖z‖ := him ▸ im_le_norm z
  have hc : 0 < c := pos_of_mul_pos_left
    (one_div_pos.mp ((norm_nonneg _).trans_lt hbound)) (by positivity)
  calc
    |(stirlingSeriesRemainder n z).im| ≤ ‖stirlingSeriesRemainder n z‖ := abs_im_le_norm _
    _ < 1 / (c * ‖z‖ ^ k) := hbound
    _ ≤ 1 / (c * (T / 2) ^ k) := by gcongr

/-- Expand the logarithm in the theta main term at any real height. -/
private theorem theta_main_term_eq (T : ℝ) :
    T / 2 * Real.log (T / (2 * π * Real.exp 1)) =
      T / 2 * Real.log (T / 2) - T / 2 - T / 2 * Real.log π := by
  have he := Real.exp_ne_zero 1
  rw [mul_assoc (2 : ℝ) π, ← div_div T 2 (π * Real.exp 1),
    Real.mul_log_div _ (mul_ne_zero Real.pi_ne_zero he), Real.log_mul Real.pi_ne_zero he,
    Real.log_exp]
  ring

/-- At positive height, split the centered theta error into its log, arctangent and
Stirling remainder terms. -/
private theorem riemannSiegelTheta_sub_main_eq {T : ℝ} (hT : 0 < T) :
    riemannSiegelTheta T - (T / 2 * Real.log (T / (2 * π * Real.exp 1)) - π / 8) =
      T / 4 * Real.log (1 + (1 / (2 * T)) ^ 2) + Real.arctan (1 / (2 * T)) / 4 +
        (stirlingRemainder (1 / 4 + (T : ℂ) / 2 * I)).im := by
  set z : ℂ := 1 / 4 + (T : ℂ) / 2 * I with hzdef
  have hre : z.re = 1 / 4 := by simp [hzdef]
  have him : z.im = T / 2 := by simp [hzdef]
  have himpos : 0 < z.im := him ▸ half_pos hT
  have hratio : 1 / 4 / (T / 2) = 1 / (2 * T) := by ring
  have hlog : Real.log ‖z‖ - Real.log (T / 2) = Real.log (1 + (1 / (2 * T)) ^ 2) / 2 := by
    simpa only [hre, him, abs_of_pos (half_pos hT), hratio] using
      Complex.log_norm_sub_log_abs_im himpos.ne'
  rw [riemannSiegelTheta_eq_add_im_stirlingRemainder, ← hzdef, theta_main_term_eq,
    arg_eq_pi_div_two_sub_arctan_of_im_pos himpos, hre, him, hratio]
  linarith [congrArg (T / 2 * ·) hlog]

/-- **The asymptotic of `ϑ` with an explicit error.** For `T > 0`,
`|ϑ(T) - ((T/2) log (T/(2πe)) - π/8)| ≤ 1/T`. -/
theorem abs_riemannSiegelTheta_sub_le {T : ℝ} (hT : 0 < T) :
    |riemannSiegelTheta T - (T / 2 * Real.log (T / (2 * π * Real.exp 1)) - π / 8)| ≤ 1 / T := by
  set x : ℝ := 1 / (2 * T) with hxdef
  have hx : 0 ≤ x := by positivity
  have hm0 : 0 ≤ T / 4 * Real.log (1 + x ^ 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith [sq_nonneg x]))
  have hm1 : T / 4 * Real.log (1 + x ^ 2) ≤ 1 / (16 * T) := calc
    _ ≤ T / 4 * x ^ 2 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x ^ 2)
      gcongr
      linarith
    _ = _ := by rw [hxdef]; field
  have ha0 : 0 ≤ Real.arctan x / 4 := div_nonneg (Real.arctan_nonneg.mpr hx) (by positivity)
  have ha1 : Real.arctan x / 4 ≤ 1 / (8 * T) := calc
    _ ≤ x / 4 := by gcongr; exact Real.arctan_le_self hx
    _ = _ := by rw [hxdef]; ring
  have hR : |(stirlingRemainder (1 / 4 + (T : ℂ) / 2 * I)).im| < 1 / (3 * T) := by
    have h := abs_im_stirlingSeriesRemainder_quarter_add_lt_of_norm_lt
      (c := 6) (n := 1) (k := 1) hT (by
        rw [stirlingSeriesRemainder_one, pow_one]
        exact norm_stirlingRemainder_lt_of_re_nonneg (by simp) (ne_zero_of_re_pos (by simp)))
    rw [stirlingSeriesRemainder_one, pow_one] at h
    exact h.trans_eq (by ring)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hR
  rw [riemannSiegelTheta_sub_main_eq hT, ← hxdef, abs_le]
  constructor <;> linarith [one_div_pos.mpr hT,
    (by ring : 1 / (16 * T) + 1 / (8 * T) + 1 / (3 * T) = 25 / 48 * (1 / T)),
    (by ring : 1 / (3 * T) = 1 / 3 * (1 / T))]

/-- **The asymptotic of `ϑ`:** `ϑ(T) = (T/2) log (T/(2πe)) - π/8 + O(1/T)` as `T → ∞`. -/
theorem isBigO_riemannSiegelTheta_sub :
    (fun T ↦ riemannSiegelTheta T - (T / 2 * Real.log (T / (2 * π * Real.exp 1)) - π / 8))
      =O[atTop] fun T ↦ T⁻¹ := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  simpa [abs_of_pos hT] using abs_riemannSiegelTheta_sub_le hT

/-- The imaginary part of the first Stirling term at `1 / 4 + iT / 2`, in terms of
the reciprocal height `1 / (2 * T)`. -/
private theorem im_stirlingTerm_one_quarter_add (T : ℝ) :
    (stirlingTerm 1 (1 / 4 + (T : ℂ) / 2 * I)).im =
      -(1 / (2 * T)) / (3 * (1 + (1 / (2 * T)) ^ 2)) := by
  by_cases hT : T = 0
  · simp [hT, stirlingTerm_one]
  set z : ℂ := 1 / 4 + (T : ℂ) / 2 * I
  have hre : z.re = 1 / 4 := by simp [z]
  have him : z.im = T / 2 := by simp [z]
  rw [stirlingTerm_one, Complex.div_im, Complex.normSq_mul, Complex.normSq_apply z, mul_im,
    re_ofNat, im_ofNat, one_re, one_im, hre, him]
  norm_num only [zero_mul, zero_div, mul_zero, add_zero, one_mul, zero_sub, normSq_ofNat]
  field

/-- For positive `T`, subtracting Brent's first correction `1 / (48 * T)` from the
Riemann–Siegel theta asymptotic leaves an error of magnitude less than `9 / (64 * T ^ 3)`. -/
theorem abs_riemannSiegelTheta_sub_sub_lt {T : ℝ} (hT : 0 < T) :
    |riemannSiegelTheta T - (T / 2 * Real.log (T / (2 * π * Real.exp 1)) - π / 8) -
      1 / (48 * T)| < 9 / (64 * T ^ 3) := by
  set x : ℝ := 1 / (2 * T) with hxdef
  set z : ℂ := 1 / 4 + (T : ℂ) / 2 * I with hzdef
  have hx : 0 < x := by positivity
  have hform : riemannSiegelTheta T - (T / 2 * Real.log (T / (2 * π * Real.exp 1)) - π / 8) =
      Real.log (1 + x ^ 2) / (8 * x) + Real.arctan x / 4 - x / (3 * (1 + x ^ 2)) +
        (stirlingSeriesRemainder 2 z).im := by
    have hcoef : T / 4 = 1 / (8 * x) := by rw [hxdef]; field
    have hrem : stirlingRemainder z = stirlingTerm 1 z + stirlingSeriesRemainder 2 z := by
      rw [stirlingSeriesRemainder_succ 1, stirlingSeriesRemainder_one]
      ring
    rw [riemannSiegelTheta_sub_main_eq hT, ← hzdef, hrem, add_im, hzdef,
      im_stirlingTerm_one_quarter_add, ← hzdef, ← hxdef, hcoef]
    ring
  -- The elementary corrections each have a one-sided cubic error.
  obtain ⟨hlog_lo, hlog_hi⟩ : x / 8 - x ^ 3 / 8 ≤ Real.log (1 + x ^ 2) / (8 * x) ∧
      Real.log (1 + x ^ 2) / (8 * x) ≤ x / 8 := by
    have hy : 0 < 1 + x ^ 2 := by positivity
    constructor
    · rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hy)
      rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ hy]
      have hpow : 0 ≤ x ^ 6 := by positivity
      nlinarith [hpow]
    · rw [div_le_iff₀ (by positivity)]
      linarith [Real.log_le_sub_one_of_pos hy]
  obtain ⟨harg_lo, harg_hi⟩ : x / 4 - x ^ 3 / 4 ≤ Real.arctan x / 4 ∧
      Real.arctan x / 4 ≤ x / 4 := by
    have h := (abs_le.mp (Real.abs_arctan_sub_self_le x)).1
    rw [abs_of_pos hx] at h
    constructor <;> linarith [Real.arctan_le_self hx.le]
  obtain ⟨hterm_lo, hterm_hi⟩ : 0 ≤ x / 3 - x / (3 * (1 + x ^ 2)) ∧
      x / 3 - x / (3 * (1 + x ^ 2)) ≤ x ^ 3 / 3 := by
    have heq : x / 3 - x / (3 * (1 + x ^ 2)) = x ^ 3 / (3 * (1 + x ^ 2)) := by
      field
    rw [heq]
    exact ⟨by positivity, by gcongr; nlinarith [sq_nonneg x]⟩
  have hrem : |(stirlingSeriesRemainder 2 z).im| < 32 / 45 * x ^ 3 := by
    refine (abs_im_stirlingSeriesRemainder_quarter_add_lt_of_norm_lt hT
      (norm_stirlingSeriesRemainder_two_lt_of_re_nonneg (by simp)
        (ne_zero_of_re_pos (by simp)))).trans_eq ?_
    rw [hxdef]; ring
  have hlin : 1 / (48 * T) = x / 24 := by rw [hxdef]; ring
  have hcub : 9 / (64 * T ^ 3) = 9 / 8 * x ^ 3 := by rw [hxdef]; ring
  obtain ⟨hrem_lo, hrem_hi⟩ := abs_lt.mp hrem
  rw [hform, hlin, hcub, abs_lt]
  constructor <;> linarith [pow_nonneg hx.le 3]

/-- The normalized difference between `ϑ(T)/π + 1` and `(T/(2π)) log(T/(2πe))`, centered
at `7 / 8`, equals the unscaled theta error divided by `π`. -/
theorem riemannSiegelTheta_div_pi_add_one_sub_sub_eq (T : ℝ) :
    riemannSiegelTheta T / π + 1 - T / (2 * π) * Real.log (T / (2 * π * Real.exp 1)) - 7 / 8 =
      (riemannSiegelTheta T - (T / 2 * Real.log (T / (2 * π * Real.exp 1)) - π / 8)) / π := by
  field [Real.pi_ne_zero]

/-- For `T > 0`, the difference between `ϑ(T)/π + 1` and `(T/(2π)) log(T/(2πe))` is within
`1 / (π * T)` of `7 / 8`. -/
theorem abs_riemannSiegelTheta_div_pi_add_one_sub_sub_le {T : ℝ} (hT : 0 < T) :
    |riemannSiegelTheta T / π + 1 - T / (2 * π) * Real.log (T / (2 * π * Real.exp 1)) - 7 / 8| ≤
      1 / (π * T) := by
  rw [riemannSiegelTheta_div_pi_add_one_sub_sub_eq, abs_div, abs_of_pos Real.pi_pos]
  calc
    _ ≤ 1 / T / π :=
      div_le_div_of_nonneg_right (abs_riemannSiegelTheta_sub_le hT) Real.pi_pos.le
    _ = _ := by rw [div_div, mul_comm T π]

/-- For `T ≥ exp 1`, the difference between `ϑ(T)/π + 1` and `(T/(2π)) log(T/(2πe))` in the
Riemann–von Mangoldt formula is strictly between `7 / 8` and `7 / 8 + 1 / (40 * T)`. -/
theorem riemannSiegelTheta_div_pi_add_one_sub_bounds {T : ℝ} (hT : Real.exp 1 ≤ T) :
    7 / 8 < riemannSiegelTheta T / π + 1 - T / (2 * π) * Real.log (T / (2 * π * Real.exp 1)) ∧
    riemannSiegelTheta T / π + 1 - T / (2 * π) * Real.log (T / (2 * π * Real.exp 1)) <
      7 / 8 + 1 / (40 * T) := by
  have hlarge : (27 / 10 : ℝ) < T := ((by norm_num : (27 / 10 : ℝ) < 2.7182818283).trans
    Real.exp_one_gt_d9).trans_le hT
  have hpos : 0 < T := by linarith
  have hsq : (27 / 4 : ℝ) < T ^ 2 := by nlinarith [sq_nonneg (T - 27 / 10)]
  have hcub : 9 / (64 * T ^ 3) < 1 / (48 * T) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hpos (sub_pos.mpr hsq)]
  have hlin : 2 * (1 / (48 * T)) < 1 / (40 * T) * π := calc
    _ = (5 / 3) / (40 * T) := by ring
    _ < π / (40 * T) := by gcongr; linarith [Real.pi_gt_three]
    _ = _ := by ring
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (abs_riemannSiegelTheta_sub_sub_lt hpos)
  constructor
  · rw [← sub_pos, riemannSiegelTheta_div_pi_add_one_sub_sub_eq]
    exact div_pos (by linarith) Real.pi_pos
  · rw [← sub_lt_sub_iff_right (7 / 8 : ℝ), riemannSiegelTheta_div_pi_add_one_sub_sub_eq,
      add_sub_cancel_left, div_lt_iff₀ Real.pi_pos]
    linarith

end TauCeti
