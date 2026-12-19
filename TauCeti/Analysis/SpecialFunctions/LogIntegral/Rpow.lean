/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog

/-!
# Logarithmic integral at power cutoffs

Passing from a prime count to a count on an interval replaces `Li x` by an increment of `Li`.
In the presence of an exceptional zero `β`, the corresponding increment at the power cutoffs
has density `t^(β - 1) / log t`. This gives an upper bound on the exceptional increment; the
resulting lower bounds on the corrected main term are in
`TauCeti.NumberTheory.Chebyshev.ExceptionalMainTerm`. We also bound
`Li (x^β)` and its increment from `(√x)^β` to `x^β` uniformly in `β ≥ 1/2` for large `x`.

For the exceptional main term in prime counts in progressions, see P. X. Gallagher,
*A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970), 329–339.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Real

open _root_.Real

/-- The density `t^(β - 1) / log t` of the power-cutoff increments is continuous on `(1, ∞)`. -/
private theorem continuousOn_rpow_sub_one_div_log (β : ℝ) :
    ContinuousOn (fun t : ℝ ↦ t ^ (β - 1) / log t) (Ioi 1) := by
  simpa only [div_eq_mul_inv, id_eq] using
    (continuousOn_id.rpow_const (fun t ht ↦ Or.inl (zero_lt_one.trans ht).ne') :
      ContinuousOn (fun t : ℝ ↦ t ^ (β - 1)) (Ioi 1)).fun_mul
      differentiableOn_inv_log.continuousOn

/-- An increment of `Li` at power cutoffs is the integral of `t^(β - 1) / log t`. -/
theorem logIntegral_rpow_sub_logIntegral_rpow_eq_integral {a b β : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hβ : 0 < β) :
    logIntegral (b ^ β) - logIntegral (a ^ β) = ∫ t in a..b, t ^ (β - 1) / log t := by
  have hsub : uIcc a b ⊆ Ioi (1 : ℝ) := by simp [uIcc, Icc_subset_Ioi_iff, ha, hb]
  have hc := continuousOn_rpow_sub_one_div_log β
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ logIntegral (t ^ β))
    (fun t ht ↦ ?_)
    (hc.mono hsub).intervalIntegrable
  have ht₁ := hsub ht
  have ht₀ := zero_lt_one.trans ht₁
  have h := (hasDerivAt_logIntegral (one_lt_rpow ht₁ hβ)).comp t (hasDerivAt_rpow_const
    (p := β) (Or.inl ht₀.ne'))
  rw [log_rpow ht₀] at h
  have he : (β * log t)⁻¹ * (β * t ^ (β - 1)) = t ^ (β - 1) / log t := by
    field_simp [(log_pos ht₁).ne', hβ.ne']
  simpa only [Function.comp_def, he] using h

/-- When `0 ≤ β ≤ 1`, the exceptional increment is at most the ordinary increment multiplied
by `a^(β - 1)`, the largest density ratio on the interval for `β > 0`. -/
theorem logIntegral_rpow_sub_logIntegral_rpow_le {a b β : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    logIntegral (b ^ β) - logIntegral (a ^ β) ≤
      a ^ (β - 1) * (logIntegral b - logIntegral a) := by
  rcases hβ₀.eq_or_lt with rfl | hβ
  · simp only [rpow_zero, sub_self, zero_sub]
    rw [logIntegral_sub_logIntegral_eq_integral_inv_log ha (ha.trans_le hab)]
    exact mul_nonneg (rpow_nonneg (zero_lt_one.trans ha).le _)
      (by simpa only [pow_one] using integral_inv_log_pow_nonneg 1 ha hab)
  rw [logIntegral_rpow_sub_logIntegral_rpow_eq_integral ha (ha.trans_le hab) hβ,
    logIntegral_sub_logIntegral_eq_integral_inv_log ha (ha.trans_le hab),
    ← intervalIntegral.integral_const_mul]
  have hi : uIcc a b ⊆ Ioi (1 : ℝ) := by simp [uIcc, Icc_subset_Ioi_iff, ha, ha.trans_le hab]
  have hlog := differentiableOn_inv_log.continuousOn.mono hi
  refine intervalIntegral.integral_mono_on hab ?_ (hlog.const_mul _).intervalIntegrable ?_
  · exact ((continuousOn_rpow_sub_one_div_log β).mono hi).intervalIntegrable
  · intro t ht
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (rpow_le_rpow_of_nonpos (zero_lt_one.trans ha) ht.1 (sub_nonpos.mpr hβ₁))
      (log_nonneg (ha.le.trans ht.1))

/-- Uniformly for `β ≥ 1/2` and all sufficiently large `x`, `Li (x^β)` is bounded above by
`3 x^(β - 1) Li x`. In particular the cutoff does not depend on the exceptional zero. -/
theorem eventually_logIntegral_rpow_le_three_mul :
    ∀ᶠ x : ℝ in atTop, ∀ β : ℝ, 1 / 2 ≤ β →
      logIntegral (x ^ β) ≤ 3 * x ^ (β - 1) * logIntegral x := by
  have hbounds : ∀ᶠ t : ℝ in atTop,
      2 ≤ t ∧ (9 / 10 : ℝ) < logIntegral t * log t / t ∧ logIntegral t * log t / t < 11 / 10 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      tendsto_logIntegral_mul_log_div_atTop.eventually
        (eventually_gt_nhds (by norm_num : (9 / 10 : ℝ) < 1)),
      tendsto_logIntegral_mul_log_div_atTop.eventually
        (eventually_lt_nhds (by norm_num : (1 : ℝ) < 11 / 10))] with
      t ht h₁ h₂ using ⟨ht, h₁, h₂⟩
  obtain ⟨A, hA⟩ := eventually_atTop.mp hbounds
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (2 : ℝ),
    tendsto_sqrt_atTop.eventually_ge_atTop A] with x hxA hx hsA β hβ
  have hx₀ : 0 < x := by linarith
  have hlog : 0 < log x := log_pos (by linarith)
  have hpowA : A ≤ x ^ β := by
    rw [sqrt_eq_rpow] at hsA
    exact hsA.trans (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hβ)
  have h₁ := (hA x hxA).2.1
  have h₂ := (hA (x ^ β) hpowA).2.2
  rw [log_rpow hx₀] at h₂
  have h₃ := (lt_div_iff₀ hx₀).mp h₁
  have h₄ := (div_lt_iff₀ (rpow_pos_of_pos hx₀ β)).mp h₂
  have hr : x ^ (β - 1) * x = x ^ β := by
    rw [← rpow_add_one hx₀.ne']
    ring_nf
  apply (le_of_mul_le_mul_right _ hlog)
  calc
    logIntegral (x ^ β) * log x ≤ (11 / 5) * x ^ β := by
      have hp : 0 ≤ logIntegral (x ^ β) * log x :=
        mul_nonneg (logIntegral_nonneg (hA (x ^ β) hpowA).1) hlog.le
      nlinarith only [h₄, mul_nonneg hp (sub_nonneg.mpr hβ)]
    _ ≤ 3 * x ^ (β - 1) * logIntegral x * log x := by
      have h := mul_le_mul_of_nonneg_left h₃.le (rpow_nonneg hx₀.le (β - 1))
      nlinarith only [h, hr, rpow_nonneg hx₀.le β]

/-- Uniformly for `β ≥ 1/2` and all sufficiently large `U`, the increment of `Li` between the
power cutoffs `(√U)^β` and `U^β` is at most `6 U^(β - 1) U / log U`. -/
theorem eventually_abs_logIntegral_rpow_sub_logIntegral_sqrt_rpow_le :
    ∀ᶠ U : ℝ in atTop, ∀ β ≥ (1 / 2 : ℝ),
      |logIntegral (U ^ β) - logIntegral ((√U) ^ β)| ≤ 6 * U ^ (β - 1) * (U / log U) := by
  have hLi := tendsto_logIntegral_mul_log_div_atTop.eventually
    (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [eventually_ge_atTop (16 : ℝ), hLi, eventually_logIntegral_rpow_le_three_mul]
    with U hU hLi hpow β hβ
  have hU₀ : 0 < U := by linarith
  have hlog : 0 < log U := log_pos (by linarith)
  have hs₄ : 4 ≤ √U := le_sqrt_of_sq_le (by norm_num; exact hU)
  have hsu : √U ≤ U := sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hb₀ : 0 ≤ β := by linarith
  have hlo : 2 ≤ (√U) ^ β := calc
    2 = (4 : ℝ) ^ (1 / 2 : ℝ) := by rw [← sqrt_eq_rpow, eq_comm]; norm_num [sqrt_eq_iff_eq_sq]
    _ ≤ (√U) ^ β := (rpow_le_rpow (by norm_num) hs₄ (by norm_num)).trans
      (rpow_le_rpow_of_exponent_le (by linarith) hβ)
  have hle := rpow_le_rpow (sqrt_nonneg U) hsu hb₀
  have hinc : 0 ≤ logIntegral (U ^ β) - logIntegral ((√U) ^ β) := by
    rw [logIntegral_sub_logIntegral_eq_integral_inv_log (one_lt_two.trans_le hlo)
      (one_lt_two.trans_le (hlo.trans hle))]
    simpa only [pow_one] using integral_inv_log_pow_nonneg 1 (one_lt_two.trans_le hlo) hle
  have hupper : logIntegral U ≤ 2 * (U / log U) := by
    rw [← mul_div_assoc, le_div_iff₀ hlog]
    exact ((div_lt_iff₀ hU₀).mp hLi).le
  rw [abs_of_nonneg hinc]
  calc
    _ ≤ logIntegral (U ^ β) := sub_le_self _ (logIntegral_nonneg hlo)
    _ ≤ 3 * U ^ (β - 1) * logIntegral U := hpow β hβ
    _ ≤ _ := by
      have hp : 0 ≤ 3 * U ^ (β - 1) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hupper hp]

end TauCeti.Real
