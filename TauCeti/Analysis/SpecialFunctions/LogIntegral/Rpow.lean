/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog

/-!
# Logarithmic integral at power cutoffs

Passing from a prime count to a count on an interval replaces `Li x` by an increment of `Li`.
In the presence of an exceptional zero `β`, the corresponding increment at the power cutoffs
has density `t^(β - 1) / log t`. This gives both an upper bound on the exceptional increment
and a lower bound on the difference of the ordinary and exceptional main terms. We also bound
`Li (x^β)` uniformly in `β ≥ 1/2` for large `x`.

For the exceptional main term in prime counts in progressions, see P. X. Gallagher,
*A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970), 329–339.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Real

open _root_.Real

/-- An increment of `Li` at power cutoffs is the integral of `t^(β - 1) / log t`. -/
theorem logIntegral_rpow_sub_logIntegral_rpow_eq_integral {a b β : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hβ : 0 < β) :
    logIntegral (b ^ β) - logIntegral (a ^ β) = ∫ t in a..b, t ^ (β - 1) / log t := by
  have hsub : uIcc a b ⊆ Ioi (1 : ℝ) := by simp [uIcc, Icc_subset_Ioi_iff, ha, hb]
  have hc : ContinuousOn (fun t : ℝ ↦ t ^ (β - 1) / log t) (Ioi 1) := by
    simpa only [div_eq_mul_inv, id_eq] using
      (continuousOn_id.rpow_const (fun t ht ↦ Or.inl (zero_lt_one.trans ht).ne') :
        ContinuousOn (fun t : ℝ ↦ t ^ (β - 1)) (Ioi 1)).fun_mul
        differentiableOn_inv_log.continuousOn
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
  · have hpow : ContinuousOn (fun t : ℝ ↦ t ^ (β - 1)) (uIcc a b) :=
      continuousOn_id.rpow_const (fun t ht ↦ Or.inl (zero_lt_one.trans (hi ht)).ne')
    simpa only [div_eq_mul_inv] using (hpow.fun_mul hlog).intervalIntegrable
  · intro t ht
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (rpow_le_rpow_of_nonpos (zero_lt_one.trans ha) ht.1 (sub_nonpos.mpr hβ₁))
      (log_nonneg (ha.le.trans ht.1))

/-- Subtracting an exceptional contribution with coefficient `c ≤ 1` from the ordinary
main term on `[a,b]` leaves at least the fraction `1 - a^(β - 1)` of the ordinary term. -/
theorem mul_logIntegral_sub_le_logIntegral_sub_mul_rpow_increment {a b β c : ℝ}
    (ha : 1 < a) (hab : a ≤ b) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hc : c ≤ 1) :
    (1 - a ^ (β - 1)) * (logIntegral b - logIntegral a) ≤
      (logIntegral b - logIntegral a) - c * (logIntegral (b ^ β) - logIntegral (a ^ β)) := by
  have hnonneg : 0 ≤ logIntegral (b ^ β) - logIntegral (a ^ β) := by
    rcases hβ₀.eq_or_lt with rfl | hβ
    · simp
    rw [logIntegral_sub_logIntegral_eq_integral_inv_log (one_lt_rpow ha hβ)
      (one_lt_rpow (ha.trans_le hab) hβ)]
    simpa only [pow_one] using integral_inv_log_pow_nonneg 1 (one_lt_rpow ha hβ)
      (rpow_le_rpow (zero_lt_one.trans ha).le hab hβ₀)
  rw [sub_mul, one_mul]
  exact sub_le_sub_left ((mul_le_of_le_one_left hnonneg hc).trans
    (logIntegral_rpow_sub_logIntegral_rpow_le ha hab hβ₀ hβ₁)) _

/-- Over a square-root window the logarithmic-integral main term with exceptional coefficient
`c ≤ 1` retains at least `min(1, (1 - β) log x) / 8` times `x / log x`. The estimate is uniform
as `β` approaches `1`. -/
theorem mul_min_one_le_logIntegral_sqrt_sub_mul_rpow_increment {x β c : ℝ} (hx : 4 ≤ x)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hc : c ≤ 1) :
    x / (8 * log x) * min 1 ((1 - β) * log x) ≤
      (logIntegral x - logIntegral (√x)) -
        c * (logIntegral (x ^ β) - logIntegral ((√x) ^ β)) := by
  have hx₁ : 1 < x := by linarith
  have hx₀ : 0 ≤ x := by linarith
  have hs : 1 < √x := lt_sqrt_of_sq_lt (by simpa using hx₁)
  have hhalf : √x ≤ x / 2 := by
    have htwo : 2 ≤ √x := le_sqrt_of_sq_le (by norm_num; exact hx)
    nlinarith only [sq_sqrt hx₀, mul_nonneg (sub_nonneg.mpr htwo) (sqrt_nonneg x)]
  have hsx : √x ≤ x := by linarith
  have hLi : x / (2 * log x) ≤ logIntegral x - logIntegral (√x) := by
    rw [logIntegral_sub_logIntegral_eq_integral_inv_log hs hx₁]
    have h := le_integral_inv_log_pow 1 hs hsx
    simp only [pow_one] at h
    refine le_trans ?_ h
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith) (log_pos hx₁).le
  have hgap : min 1 ((1 - β) * log x) / 4 ≤ 1 - (√x) ^ (β - 1) := by
    rw [rpow_def_of_pos (zero_lt_one.trans hs), log_sqrt hx₀]
    have he : log x / 2 * (β - 1) = -((1 - β) * log x / 2) := by ring
    rw [he]
    refine le_trans ?_ (min_one_div_two_le_one_sub_exp_neg
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hβ₁) (log_pos hx₁).le) (by norm_num)))
    have h₁ := min_le_left (1 : ℝ) ((1 - β) * log x)
    have h₂ := min_le_right (1 : ℝ) ((1 - β) * log x)
    have hm : min 1 ((1 - β) * log x) / 2 ≤ min 1 ((1 - β) * log x / 2) :=
      le_min (by linarith) (by linarith)
    linarith only [hm]
  calc
    _ = (min 1 ((1 - β) * log x) / 4) * (x / (2 * log x)) := by ring
    _ ≤ (1 - (√x) ^ (β - 1)) * (logIntegral x - logIntegral (√x)) := by
      have hm : 0 ≤ min 1 ((1 - β) * log x) :=
        le_min zero_le_one (mul_nonneg (sub_nonneg.mpr hβ₁) (log_pos hx₁).le)
      exact mul_le_mul hgap hLi (div_nonneg hx₀ (mul_nonneg (by norm_num) (log_pos hx₁).le))
        ((div_nonneg hm (by norm_num)).trans hgap)
    _ ≤ _ := mul_logIntegral_sub_le_logIntegral_sub_mul_rpow_increment hs hsx hβ₀ hβ₁ hc

/-- Uniformly for `β ≥ 1/2` and all sufficiently large `x`, `Li (x^β)` is bounded above by
`3 x^(β - 1) Li x`. In particular the cutoff does not depend on the exceptional zero. -/
theorem eventually_logIntegral_rpow_le_three_mul :
    ∀ᶠ x : ℝ in atTop, ∀ β : ℝ, 1 / 2 ≤ β →
      logIntegral (x ^ β) ≤ 3 * x ^ (β - 1) * logIntegral x := by
  have hbounds : ∀ᶠ t : ℝ in atTop,
      2 ≤ t ∧ (9 / 10 : ℝ) < logIntegral t * log t / t ∧ logIntegral t * log t / t < 11 / 10 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      tendsto_logIntegral_mul_log_div_atTop.eventually
        (eventually_gt_nhds (show (9 / 10 : ℝ) < 1 by norm_num)),
      tendsto_logIntegral_mul_log_div_atTop.eventually
        (eventually_lt_nhds (show (1 : ℝ) < 11 / 10 by norm_num))] with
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

end TauCeti.Real
