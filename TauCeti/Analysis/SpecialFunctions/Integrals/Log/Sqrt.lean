/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrals of the square root of a logarithm

The integral `∫_0^r (log (c / ε))^{1/2} dε` is the entropy integral of a class whose covering
numbers at radius `ε` are of the order of a power of `c / ε`.

## Main results

* `TauCeti.lintegral_Ioc_sqrt_log_div_le`: for `r ≤ c`, it is at most `r (log (c / r) + 1)^{1/2}`.
-/

public section

open MeasureTheory Real Set

namespace TauCeti

/-- For `r ≤ c`, `∫_0^r (log (c / ε))^{1/2} dε ≤ r (log (c / r) + 1)^{1/2}`. For `r > 0` this is the
Cauchy–Schwarz inequality, since `∫_0^r log (c / ε) dε = r (log (c / r) + 1)`. For `r ≤ 0` both
sides are `0`. -/
theorem lintegral_Ioc_sqrt_log_div_le {c r : ℝ} (hrc : r ≤ c) :
    ∫⁻ ε in Ioc 0 r, ENNReal.ofReal √(log (c / ε)) ≤
      ENNReal.ofReal (r * √(log (c / r) + 1)) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Ioc_eq_empty hr.not_gt]
  have hc : 0 < c := hr.trans_le hrc
  set m := √(log (c / r) + 1)
  have hL : 0 ≤ log (c / r) := log_nonneg ((one_le_div hr).2 hrc)
  have hm0 : 0 < m := sqrt_pos.2 (by linarith only [hL])
  have hm2 : m ^ 2 = log (c / r) + 1 := sq_sqrt (by linarith only [hL])
  -- the arithmetic and geometric means of `log (c / ε)` and `m ^ 2`
  set g : ℝ → ℝ := fun ε ↦ (2 * m)⁻¹ * (log c + m ^ 2 - log ε) with hg
  have hle : ∀ ε ∈ Ioc 0 r, √(log (c / ε)) ≤ g ε := fun ε hε ↦ by
    have h0 : 0 ≤ log (c / ε) := log_nonneg ((one_le_div hε.1).2 (hε.2.trans hrc))
    have h := two_mul_le_add_sq √(log (c / ε)) m
    rw [sq_sqrt h0, log_div hc.ne' hε.1.ne'] at h
    rw [hg, le_inv_mul_iff₀ (mul_pos two_pos hm0), log_div hc.ne' hε.1.ne']
    linarith only [h]
  have hlog : IntervalIntegrable log volume 0 r := intervalIntegral.intervalIntegrable_log'
  have hgi : IntervalIntegrable g volume 0 r := (intervalIntegrable_const.sub hlog).const_mul _
  have hval : ∫ ε in (0 : ℝ)..r, g ε = r * m := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const hlog,
      intervalIntegral.integral_const, integral_log,
      inv_mul_eq_iff_eq_mul₀ (mul_pos two_pos hm0).ne']
    rw [log_div hc.ne' hr.ne'] at hm2
    simp only [smul_eq_mul]
    linear_combination -r * hm2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le] at hgi
  rw [← hval, intervalIntegral.integral_of_le hr.le, ofReal_integral_eq_lintegral_ofReal hgi
    ((ae_restrict_iff' measurableSet_Ioc).2
      (.of_forall fun ε hε ↦ (sqrt_nonneg _).trans (hle ε hε)))]
  exact setLIntegral_mono' measurableSet_Ioc fun ε hε ↦ ENNReal.ofReal_le_ofReal (hle ε hε)

end TauCeti
