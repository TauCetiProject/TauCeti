/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Positivity
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Explicit two-sided bounds for the modulus of Gamma

For `s = σ + it` in the closed right half-plane with `t ≠ 0`, this file proves

`√(2π) ‖s‖^(σ - 1/2) exp (-π |t| / 2) exp (-σ³ / (3t²)) < ‖Γ(s)‖`

and the upper bound with the last exponential replaced by `exp (1 / (6 ‖s‖))`.
The constants and thresholds are explicit, so the estimates can be used directly to bound
gamma factors in functional equations. The additive form for `log ‖Γ(s)‖` is also provided.

These inequalities use Stieltjes' sector estimate and positivity of the real part of the
Stirling remainder. The lower bound sharpens the factor `exp (-σ³ / t²)` in Ramaré's estimate
by using the cubic Taylor lower bound for the arctangent.

## References

* O. Ramaré, *Excursions in Multiplicative Number Theory*, Birkhäuser/Springer (2022), §20.2.
* [NIST DLMF, §5.11 (asymptotic expansions of Gamma)](https://dlmf.nist.gov/5.11).
-/

public section

open Complex Real

namespace TauCeti

private theorem log_norm_Gamma_bounds_of_im_pos {s : ℂ} (hσ : 0 ≤ s.re) (ht : 0 < s.im) :
    Real.log (2 * π) / 2 + (s.re - 1 / 2) * Real.log ‖s‖ - π * s.im / 2 -
        s.re ^ 3 / (3 * s.im ^ 2) < Real.log ‖Complex.Gamma s‖ ∧
      Real.log ‖Complex.Gamma s‖ <
        Real.log (2 * π) / 2 + (s.re - 1 / 2) * Real.log ‖s‖ - π * s.im / 2 +
          1 / (6 * ‖s‖) := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at ht
  have hslit : s ∈ slitPlane := Or.inr ht.ne'
  have heq := stirlingRemainder_re hslit
  rw [Complex.arg_eq_pi_div_two_sub_arctan_of_im_pos ht] at heq
  have hupper := mul_le_mul_of_nonneg_left
    (Real.arctan_le_self (div_nonneg hσ ht.le)) ht.le
  have hlower := mul_le_mul_of_nonneg_left
    (Real.self_sub_cube_div_three_le_arctan (div_nonneg hσ ht.le)) ht.le
  have hid : s.im * (s.re / s.im - (s.re / s.im) ^ 3 / 3) =
      s.re - s.re ^ 3 / (3 * s.im ^ 2) := by field_simp
  rw [hid] at hlower
  rw [mul_div_cancel₀ _ ht.ne'] at hupper
  have hpos := stirlingRemainder_re_pos hσ hs0
  have hnorm := (Complex.re_le_norm (stirlingRemainder s)).trans_lt
    (norm_stirlingRemainder_lt_of_re_nonneg hσ hs0)
  constructor <;> nlinarith

/-- Explicit two-sided logarithmic Stirling bounds in the closed right half-plane off the
real axis. The lower error is `-σ³ / (3t²)` and the upper error is `1 / (6 ‖s‖)`. -/
theorem log_norm_Gamma_bounds {s : ℂ} (hσ : 0 ≤ s.re) (ht : s.im ≠ 0) :
    Real.log (2 * π) / 2 + (s.re - 1 / 2) * Real.log ‖s‖ - π * |s.im| / 2 -
        s.re ^ 3 / (3 * s.im ^ 2) < Real.log ‖Complex.Gamma s‖ ∧
      Real.log ‖Complex.Gamma s‖ <
        Real.log (2 * π) / 2 + (s.re - 1 / 2) * Real.log ‖s‖ - π * |s.im| / 2 +
          1 / (6 * ‖s‖) := by
  rcases ht.lt_or_gt with ht | ht
  · have h := log_norm_Gamma_bounds_of_im_pos (s := star s) (by simpa using hσ)
      (by simpa using neg_pos.mpr ht)
    simpa [Complex.Gamma_conj, abs_of_neg ht] using h
  · simpa [abs_of_pos ht] using log_norm_Gamma_bounds_of_im_pos hσ ht

/-- Explicit Stirling bounds for `‖Γ(s)‖`, valid in the closed right half-plane when `Im s ≠ 0`.
The lower bound has the sharper factor `exp (-σ³ / (3t²))`. -/
theorem norm_Gamma_bounds {s : ℂ} (hσ : 0 ≤ s.re) (ht : s.im ≠ 0) :
    Real.sqrt (2 * π) * ‖s‖ ^ (s.re - 1 / 2) * Real.exp (-(π * |s.im| / 2)) *
        Real.exp (-(s.re ^ 3 / (3 * s.im ^ 2))) < ‖Complex.Gamma s‖ ∧
      ‖Complex.Gamma s‖ ≤ Real.sqrt (2 * π) * ‖s‖ ^ (s.re - 1 / 2) *
        Real.exp (-(π * |s.im| / 2)) * Real.exp (1 / (6 * ‖s‖)) := by
  have hs0 : s ≠ 0 := by intro h; exact ht (by simp [h])
  have hn := norm_pos_iff.mpr hs0
  have hG : 0 < ‖Complex.Gamma s‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_im_ne_zero ht)
  have hmain : Real.exp (Real.log (2 * π) / 2 + (s.re - 1 / 2) * Real.log ‖s‖) =
      Real.sqrt (2 * π) * ‖s‖ ^ (s.re - 1 / 2) := by
    have hπ : 0 < 2 * π := by positivity
    rw [Real.exp_add, ← Real.log_sqrt hπ.le, Real.exp_log (Real.sqrt_pos.2 hπ),
      Real.rpow_def_of_pos hn, mul_comm (s.re - 1 / 2)]
  obtain ⟨hl, hu⟩ := log_norm_Gamma_bounds hσ ht
  have hl' := Real.exp_lt_exp.mpr hl
  have hu' := Real.exp_le_exp.mpr hu.le
  rw [Real.exp_log hG, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, hmain] at hl'
  rw [Real.exp_log hG, sub_eq_add_neg, Real.exp_add, Real.exp_add, hmain] at hu'
  exact ⟨hl', hu'⟩

end TauCeti
