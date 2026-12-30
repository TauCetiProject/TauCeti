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
in `TauCeti.Analysis.SpecialFunctions.Integrals.LogMulExpNeg`. The second integral is the value at
`z = 1` of Dirichlet's integral for the digamma function, `Complex.digamma_eq_integral_one_add`,
which is derived from it.

## Main results

* `TauCeti.eulerMascheroniConstant_eq_integral_sub_integral`:
  `γ = ∫ t in 0..1, (1 - exp (-t)) / t - ∫ t in Ioi 1, exp (-t) / t`.
* `TauCeti.integrableOn_one_div_one_add_sub_exp_neg_div`,
  `TauCeti.eulerMascheroniConstant_eq_integral_one_div_one_add_sub_exp_neg_div`:
  `γ = ∫ t in Ioi 0, (1 / (1 + t) - exp (-t)) / t`, the integrand being integrable.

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

private theorem intervalIntegrable_one_div_one_add :
    IntervalIntegrable (fun t : ℝ ↦ 1 / (1 + t)) volume 0 1 :=
  (ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    linarith [ht.1]).intervalIntegrable

private theorem integrableOn_one_div_sub_one_div_one_add :
    IntegrableOn (fun t : ℝ ↦ 1 / t - 1 / (1 + t)) (Ioi 1) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos)
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := one_pos.trans ht
  rw [Real.norm_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le ht0 (by linarith))),
    rpow_neg ht0.le, rpow_two, div_sub_div _ _ ht0.ne' (by linarith), div_le_iff₀ (by positivity)]
  field_simp
  nlinarith

/-- `(1/(1 + t) − e^{−t})/t = (1 − e^{−t})/t − 1/(1 + t)`, the form used on `(0, 1]`. -/
private theorem one_div_one_add_sub_exp_neg_div_eq_sub {t : ℝ} (ht₀ : t ≠ 0) (ht₁ : 1 + t ≠ 0) :
    (1 / (1 + t) - exp (-t)) / t = (1 - exp (-t)) / t - 1 / (1 + t) := by
  field_simp
  ring

/-- `(1/(1 + t) − e^{−t})/t = (1/t − 1/(1 + t)) − e^{−t}/t`, the form used on `(1, ∞)`. -/
private theorem one_div_one_add_sub_exp_neg_div_eq_sub_sub {t : ℝ} (ht₀ : t ≠ 0)
    (ht₁ : 1 + t ≠ 0) :
    (1 / (1 + t) - exp (-t)) / t = (1 / t - 1 / (1 + t)) - exp (-t) / t := by
  field_simp
  ring

private theorem integrableOn_one_div_one_add_sub_exp_neg_div_Ioc :
    IntegrableOn (fun t : ℝ ↦ (1 / (1 + t) - exp (-t)) / t) (Ioc 0 1) := by
  have h := (intervalIntegrable_one_sub_exp_neg_div 0 1).sub intervalIntegrable_one_div_one_add
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
  exact h.congr_fun (fun _ ht ↦ (one_div_one_add_sub_exp_neg_div_eq_sub ht.1.ne'
    (by linarith [ht.1])).symm) measurableSet_Ioc

private theorem integrableOn_one_div_one_add_sub_exp_neg_div_Ioi :
    IntegrableOn (fun t : ℝ ↦ (1 / (1 + t) - exp (-t)) / t) (Ioi 1) :=
  (integrableOn_one_div_sub_one_div_one_add.sub (integrableOn_exp_neg_div_Ioi_iff.2 one_pos)
    ).congr_fun (fun _ ht ↦ (one_div_one_add_sub_exp_neg_div_eq_sub_sub
      (one_pos.trans ht.out).ne' (by linarith [ht.out])).symm) measurableSet_Ioi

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
  -- Split at `1`: `1/(1 + t)` over `(0, 1)` and `1/t − 1/(1 + t)` over `(1, ∞)` both integrate to
  -- `log 2`, and what remains is `eulerMascheroniConstant_eq_integral_sub_integral`.
  have hB : ∫ t in (0 : ℝ)..1, 1 / (1 + t) = log 2 := by
    rw [intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ 1 / x), integral_one_div (by
      rw [uIcc_of_le (by norm_num)]
      norm_num)]
    norm_num
  have hC : ∫ t in Ioi (1 : ℝ), (1 / t - 1 / (1 + t)) = log 2 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 1) (m := 0)
      (f := fun t : ℝ ↦ log t - log (t + 1)) (fun t ht ↦ by
        have ht0 : 0 < t := one_pos.trans_le ht
        have h1 := (hasDerivAt_log ht0.ne').sub
          (((hasDerivAt_id t).add_const 1).log (by simp; linarith))
        convert h1 using 1
        · ext y
          simp
        · rw [one_div, id, add_comm]) integrableOn_one_div_sub_one_div_one_add
      (by simpa using (tendsto_log_comp_add_sub_log 1).neg)
    rw [h, one_add_one_eq_two, log_one, zero_sub, zero_sub, neg_neg]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi integrableOn_one_div_one_add_sub_exp_neg_div_Ioc
    integrableOn_one_div_one_add_sub_exp_neg_div_Ioi,
    eulerMascheroniConstant_eq_integral_sub_integral,
    setIntegral_congr_fun measurableSet_Ioc fun _ ht ↦
      one_div_one_add_sub_exp_neg_div_eq_sub ht.1.ne' (by linarith [ht.1]),
    setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦
      one_div_one_add_sub_exp_neg_div_eq_sub_sub (one_pos.trans ht.out).ne' (by linarith [ht.out]),
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (intervalIntegrable_one_sub_exp_neg_div 0 1)
      intervalIntegrable_one_div_one_add,
    integral_sub integrableOn_one_div_sub_one_div_one_add
      (integrableOn_exp_neg_div_Ioi_iff.2 one_pos), hB, hC]
  ring

end TauCeti
