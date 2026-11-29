/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Abel-summation weight for prime counts

The integral against the partial-summation weight `1 / (t * log t ^ 2)` sends the power term
`t ^ β / β`, together with its boundary terms, to an increment of `Li (t ^ β)`.
-/

public section

open Set

namespace TauCeti.Real

open _root_.Real

/-- The derivative of the offset logarithmic integral evaluated at a positive real power. -/
theorem hasDerivAt_logIntegral_rpow {t β : ℝ} (ht : 1 < t) (hβ : 0 < β) :
    HasDerivAt (fun x ↦ logIntegral (x ^ β)) (t ^ (β - 1) / log t) t := by
  have ht₀ := zero_lt_one.trans ht
  have h := (hasDerivAt_logIntegral (one_lt_rpow ht hβ)).comp t
    (hasDerivAt_rpow_const (Or.inl ht₀.ne') : HasDerivAt (fun x ↦ x ^ β) (β * t ^ (β - 1)) t)
  rw [log_rpow ht₀] at h
  convert h using 1 <;> first | rfl | field_simp [(log_pos ht).ne', hβ.ne']

/-- The integral with the Abel-summation weight of `t ^ β / β` on an interval to the right of `1`.
The case `β = 0` is included: the integrand vanishes and `Li (t ^ β)` is constant. -/
theorem integral_rpow_div_mul_log_sq_eq {a b β : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hβ : 0 ≤ β) :
    ∫ t in a..b, (t ^ β / β) / (t * log t ^ 2) =
      logIntegral (b ^ β) - b ^ β / β / log b -
        (logIntegral (a ^ β) - a ^ β / β / log a) := by
  rcases hβ.eq_or_lt with rfl | hβ
  · simp
  have hderiv t (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x ↦ logIntegral (x ^ β) - x ^ β / β / log x)
        ((t ^ β / β) / (t * log t ^ 2)) t := by
    have h : 1 < t := ordConnected_Ioi.uIcc_subset ha hb ht
    have ht₀ := zero_lt_one.trans h
    have hpow := (hasDerivAt_rpow_const (Or.inl ht₀.ne') :
      HasDerivAt (fun x ↦ x ^ β) (β * t ^ (β - 1)) t).div_const β
    have hlog := hasDerivAt_inv_log ht₀.ne' h.ne' (by linarith)
    convert (hasDerivAt_logIntegral_rpow h hβ).sub (hpow.mul hlog) using 1
    · ext x
      simp [div_eq_mul_inv]
    · field_simp [(log_pos h).ne', ht₀.ne', hβ.ne']
      ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_div_mul_log_sq ha hb <|
      (continuousOn_id.rpow_const (p := β) (fun t ht ↦ Or.inl (ordConnected_Ioi.uIcc_subset
        (zero_lt_one.trans ha) (zero_lt_one.trans hb) ht).ne')).div_const β |>.intervalIntegrable)

/-- The mass of the partial-summation weight on an interval to the right of `1`. -/
theorem integral_inv_mul_log_sq_eq {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ∫ t in a..b, 1 / (t * log t ^ 2) = (log a)⁻¹ - (log b)⁻¹ := by
  have hd t (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x : ℝ ↦ -(log x)⁻¹) (1 / (t * log t ^ 2)) t := by
    have ht₁ : 1 < t := ordConnected_Ioi.uIcc_subset ha hb ht
    have h := (hasDerivAt_inv_log (by linarith) ht₁.ne' (by linarith)).neg
    convert h using 1
    simp [div_eq_mul_inv, mul_inv_rev, mul_comm]
  have hi := intervalIntegrable_div_mul_log_sq ha hb
    (f := fun _ ↦ 1) intervalIntegrable_const
  simpa only [neg_sub_neg] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi

end TauCeti.Real
