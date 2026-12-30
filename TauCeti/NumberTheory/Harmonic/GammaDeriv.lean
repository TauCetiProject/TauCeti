/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.DividedDifference
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrals.HalfLineRational
import TauCeti.Analysis.SpecialFunctions.Integrals.LogMulExpNeg

/-!
# Integral representations of the Euler–Mascheroni constant

This file complements `Mathlib.NumberTheory.Harmonic.GammaDeriv` (which proves
`γ = -∫ t in Ioi 0, log t * exp (-t)`) by establishing the split exponential-integral formula
and its form over a single half-line (both DLMF 5.9.18)

```text
γ = ∫ t in 0..1, (1 - exp (-t)) / t - ∫ t in Ioi 1, exp (-t) / t
  = ∫ t in Ioi 0, (1 / (1 + t) - exp (-t)) / t
```

from the exponential-integral tail integrability in
`TauCeti.Analysis.SpecialFunctions.ImproperIntegrals` and the `log t * exp (-t)` kernel identities
in `TauCeti.Analysis.SpecialFunctions.Integrals.LogMulExpNeg`. The second integral is `−ψ(1)` in
Dirichlet's integral for the digamma function, `Complex.digamma_eq_integral_one_add`, which is
derived from it. The substitution `t ↦ t ^ 2` in Mathlib's integral gives the Gaussian form
`γ = -4 * ∫ t in Ioi 0, t * exp (-t ^ 2) * log t`.

## Main results

* `TauCeti.eulerMascheroniConstant_eq_integral_sub_integral`:
  `γ = ∫ t in 0..1, (1 - exp (-t)) / t - ∫ t in Ioi 1, exp (-t) / t`.
* `TauCeti.integrableOn_one_div_one_add_sub_exp_neg_div`,
  `TauCeti.eulerMascheroniConstant_eq_integral_one_div_one_add_sub_exp_neg_div`:
  `γ = ∫ t in Ioi 0, (1 / (1 + t) - exp (-t)) / t`, the integrand being integrable.
* `TauCeti.integrableOn_mul_exp_neg_sq_mul_log`,
  `TauCeti.eulerMascheroniConstant_eq_neg_integral_mul_exp_neg_sq_mul_log`:
  `γ = -4 * ∫ t in Ioi 0, t * exp (-t ^ 2) * log t`, the integrand being integrable.

## References

* F. W. J. Olver et al., *NIST Digital Library of Mathematical Functions*, §5.9 (Gamma Function:
  Integral Representations) and §6.2.
-/

public section

open Filter MeasureTheory Real Set

namespace TauCeti

/-- **Integral representation of the Euler–Mascheroni constant**:
`γ = ∫ t in 0..1, (1 - exp (-t)) / t - ∫ t in Ioi 1, exp (-t) / t`. -/
theorem eulerMascheroniConstant_eq_integral_sub_integral :
    eulerMascheroniConstant =
      (∫ t in (0 : ℝ)..1, (1 - exp (-t)) / t) - ∫ t in Ioi (1 : ℝ), exp (-t) / t := by
  have h1 : (∫ t in (0 : ℝ)..1, (1 - exp (-t)) / t) =
      -(∫ t in Ioc 0 1, log t * exp (-t)) := by
    have h := one_sub_exp_neg_mul_log_eq zero_le_one
    rw [log_one, mul_zero] at h
    linarith
  have h2 : (∫ t in Ioi (1 : ℝ), exp (-t) / t) =
      ∫ t in Ioi (1 : ℝ), log t * exp (-t) := by
    have hint_log : IntegrableOn (fun t : ℝ ↦ log t * exp (-t)) (Ioi 1) :=
      integrableOn_log_mul_exp_neg_Ioi.mono_set (Ioi_subset_Ioi zero_le_one)
    have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
      (a := (1 : ℝ)) (f := fun t : ℝ ↦ -(exp (-t) * log t))
      (f' := fun t : ℝ ↦ log t * exp (-t) - exp (-t) / t) (m := 0)
      (fun t ht ↦ by
        have ht0 : 0 < t := zero_lt_one.trans_le ht
        have hd1 : HasDerivAt (fun u : ℝ ↦ exp (-u)) (-exp (-t)) t := by
          simpa using (hasDerivAt_neg t).exp
        exact ((hd1.mul (hasDerivAt_log ht0.ne')).neg).congr_deriv (by ring))
      (hint_log.sub (integrableOn_exp_neg_div_Ioi_iff.2 one_pos))
      (by simpa [mul_comm] using tendsto_log_mul_exp_neg_atTop.neg)
    rw [log_one, mul_zero, neg_zero, sub_zero,
      integral_sub hint_log (integrableOn_exp_neg_div_Ioi_iff.2 one_pos)] at hFTC
    linarith
  have hsplit : (∫ t in Ioi (0 : ℝ), log t * exp (-t)) =
      (∫ t in Ioc (0 : ℝ) 1, log t * exp (-t)) +
        ∫ t in Ioi (1 : ℝ), log t * exp (-t) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_log_mul_exp_neg_Ioi.mono_set Ioc_subset_Ioi_self)
      (integrableOn_log_mul_exp_neg_Ioi.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [h1, h2, eulerMascheroniConstant_eq_neg_integral_log, hsplit]
  ring

/-! ### The integral `∫₀^∞ (1/(1 + t) − e^{−t})/t dt` -/

/-- `(1/(1 + t) − e^{−t})/t = (1 − e^{−t})/t − 1/(1 + t)`, the form used on `(0, 1]`. -/
private theorem one_div_one_add_sub_exp_neg_div_eq_sub {t : ℝ} (ht₀ : t ≠ 0) (ht₁ : 1 + t ≠ 0) :
    (1 / (1 + t) - exp (-t)) / t = (1 - exp (-t)) / t - 1 / (1 + t) := by
  field_simp
  ring

/-- `(1/(1 + t) − e^{−t})/t = 1/(t (t + 1)) − e^{−t}/t`, the form used on `(1, ∞)`. -/
private theorem one_div_one_add_sub_exp_neg_div_eq_one_div_mul_sub (t : ℝ) :
    (1 / (1 + t) - exp (-t)) / t = 1 / (t * (t + 1)) - exp (-t) / t := by
  rw [sub_div, div_div, mul_comm, add_comm]

private theorem integrableOn_one_div_one_add_sub_exp_neg_div_Ioc :
    IntegrableOn (fun t : ℝ ↦ (1 / (1 + t) - exp (-t)) / t) (Ioc 0 1) := by
  have h := (intervalIntegrable_one_sub_exp_neg_div 0 1).sub
    (intervalIntegral.intervalIntegrable_one_div (f := fun t : ℝ ↦ 1 + t) (fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      linarith [ht.1]) (by fun_prop))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
  exact h.congr_fun (fun _ ht ↦ (one_div_one_add_sub_exp_neg_div_eq_sub ht.1.ne'
    (by linarith [ht.1])).symm) measurableSet_Ioc

private theorem integrableOn_one_div_one_add_sub_exp_neg_div_Ioi :
    IntegrableOn (fun t : ℝ ↦ (1 / (1 + t) - exp (-t)) / t) (Ioi 1) :=
  ((integrableOn_Ioi_one_div_mul_add one_pos (by norm_num)).sub
    (integrableOn_exp_neg_div_Ioi_iff.2 one_pos)).congr_fun
      (fun t _ ↦ (one_div_one_add_sub_exp_neg_div_eq_one_div_mul_sub t).symm) measurableSet_Ioi

/-- The integrand `(1/(1 + t) − e^{−t})/t` is integrable on `(0, ∞)`. -/
theorem integrableOn_one_div_one_add_sub_exp_neg_div :
    IntegrableOn (fun t : ℝ ↦ (1 / (1 + t) - exp (-t)) / t) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact integrableOn_one_div_one_add_sub_exp_neg_div_Ioc.union
    integrableOn_one_div_one_add_sub_exp_neg_div_Ioi

/-- **Euler's constant as an integral over `(0, ∞)`** (DLMF 5.9.18):
`γ = ∫₀^∞ (1/(1 + t) − e^{−t})/t dt`. -/
theorem eulerMascheroniConstant_eq_integral_one_div_one_add_sub_exp_neg_div :
    eulerMascheroniConstant = ∫ t in Ioi (0 : ℝ), (1 / (1 + t) - exp (-t)) / t := by
  -- Split at `1`: `1/(1 + t)` over `(0, 1)` and `1/(t (t + 1))` over `(1, ∞)` both integrate to
  -- `log 2`, and what remains is `eulerMascheroniConstant_eq_integral_sub_integral`.
  have hB : ∫ t in (0 : ℝ)..1, 1 / (1 + t) = log 2 := by
    rw [intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ 1 / x), integral_one_div (by
      rw [uIcc_of_le (by norm_num)]
      norm_num)]
    norm_num
  have hB_int : IntervalIntegrable (fun t : ℝ ↦ 1 / (1 + t)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (hB ▸ (log_pos one_lt_two).ne')
  have hC : ∫ t in Ioi (1 : ℝ), 1 / (t * (t + 1)) = log 2 := by
    rw [integral_Ioi_one_div_mul_add one_pos (by norm_num) one_ne_zero, one_add_one_eq_two,
      log_one, sub_zero, div_one]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi integrableOn_one_div_one_add_sub_exp_neg_div_Ioc
    integrableOn_one_div_one_add_sub_exp_neg_div_Ioi,
    eulerMascheroniConstant_eq_integral_sub_integral,
    setIntegral_congr_fun measurableSet_Ioc fun _ ht ↦
      one_div_one_add_sub_exp_neg_div_eq_sub ht.1.ne' (by linarith [ht.1]),
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
      one_div_one_add_sub_exp_neg_div_eq_one_div_mul_sub t,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (intervalIntegrable_one_sub_exp_neg_div 0 1) hB_int,
    integral_sub (integrableOn_Ioi_one_div_mul_add one_pos (by norm_num))
      (integrableOn_exp_neg_div_Ioi_iff.2 one_pos), hB, hC]
  ring

private theorem eqOn_comp_sq_log_mul_exp_neg :
    EqOn (fun t : ℝ ↦ (2 * t ^ (2 - 1 : ℝ)) • (log (t ^ (2 : ℝ)) * exp (-t ^ (2 : ℝ))))
      (fun t ↦ 4 * (t * exp (-t ^ 2) * log t)) (Ioi 0) := fun t _ ↦ by
  have h : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h, rpow_one, rpow_two, log_pow, smul_eq_mul]
  push_cast
  ring

/-- `t ↦ t * exp (-t ^ 2) * log t` is integrable on `(0, ∞)`. -/
theorem integrableOn_mul_exp_neg_sq_mul_log :
    IntegrableOn (fun t : ℝ ↦ t * exp (-t ^ 2) * log t) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_rpow_iff (fun s ↦ log s * exp (-s)) (two_ne_zero' ℝ)).2
    integrableOn_log_mul_exp_neg_Ioi
  rw [abs_two, integrableOn_congr_fun eqOn_comp_sq_log_mul_exp_neg measurableSet_Ioi] at h
  simpa [IntegrableOn] using h.const_mul 4⁻¹

/-- **Gaussian integral representation of the Euler–Mascheroni constant**:
`γ = -4 * ∫ t in Ioi 0, t * exp (-t ^ 2) * log t`. -/
theorem eulerMascheroniConstant_eq_neg_integral_mul_exp_neg_sq_mul_log :
    eulerMascheroniConstant = -4 * ∫ t in Ioi (0 : ℝ), t * exp (-t ^ 2) * log t := by
  have h := integral_comp_rpow_Ioi_of_pos (g := fun s ↦ log s * exp (-s)) (p := 2) two_pos
  rw [setIntegral_congr_fun measurableSet_Ioi eqOn_comp_sq_log_mul_exp_neg,
    integral_const_mul] at h
  linarith [eulerMascheroniConstant_eq_neg_integral_log]

end TauCeti
