/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Mallows' bound for Opial's inequality

For an absolutely continuous function vanishing at the left endpoint, the integral of
the absolute derivative majorizes the absolute value of the function. Integrating this
estimate against the absolute derivative gives
`AbsolutelyContinuousOnInterval.lintegral_enorm_mul_deriv_le`.

See D. S. Mitrinović, *Analytic Inequalities*, §2.23.2, Mallows' proof, p. 155.
-/

public section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace AbsolutelyContinuousOnInterval

variable {f : ℝ → ℝ} {a b : ℝ}

/-- Mallows' majorant: `|f x| ≤ ∫ₐˣ |f'|` on `[a, b]` for `f` absolutely continuous on `[a, b]`
with `f a = 0`. -/
theorem abs_le_integral_abs_deriv_of_eq_zero (hf : AbsolutelyContinuousOnInterval f a b)
    (hfa : f a = 0) {x : ℝ} (hx : x ∈ Icc a b) : |f x| ≤ ∫ t in a..x, |deriv f t| := by
  have h := (hf.mono (uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le (hx.1.trans hx.2)]; exact hx))).norm_sub_le_integral_norm_deriv_sub
      (γ := fun _ ↦ 0) (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
      hfa ⟨hx.1, le_rfl⟩
  simpa only [Real.norm_eq_abs, deriv_const', sub_zero] using h

/-- The first step of Mallows' proof, pointwise: `|f f'| ≤ H |f'|` on `[a, b]`. -/
theorem enorm_mul_deriv_le_of_eq_zero (hf : AbsolutelyContinuousOnInterval f a b)
    (hfa : f a = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖f x * deriv f x‖ₑ ≤ ENNReal.ofReal ((∫ t in a..x, |deriv f t|) * |deriv f x|) := by
  rw [Real.eNorm_eq_ofReal_abs, abs_mul]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (abs_le_integral_abs_deriv_of_eq_zero hf hfa hx) (abs_nonneg _))

end AbsolutelyContinuousOnInterval

/-- The lower integral of a nonnegative function times its primitive is half the square
of its integral. -/
theorem IntervalIntegrable.lintegral_ofReal_integral_mul_eq {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hab : a ≤ b)
    (hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] g) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal ((∫ t in a..x, g t) * g x) =
      ENNReal.ofReal ((∫ t in a..b, g t) ^ 2 / 2) := by
  have hHH : ∫ x in a..b, (∫ t in a..x, g t) * g x = (∫ t in a..b, g t) ^ 2 / 2 := by
    have h := hg.integral_mul_pow_integral 1
    norm_num only [pow_one] at h
    simp_rw [mul_comm _ (g _), h]
  have hHi : IntervalIntegrable (fun x ↦ (∫ t in a..x, g t) * g x) volume a b :=
    hg.continuousOn_mul (hg.absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc).continuousOn
  rw [← hHH, intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal hHi.1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hn] with x hx hnx
  rw [intervalIntegral.integral_of_le hx.1.le]
  exact mul_nonneg (integral_nonneg_of_ae
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hx.2) hn)) hnx

namespace AbsolutelyContinuousOnInterval

variable {f : ℝ → ℝ} {a b : ℝ}

/-- **Mallows' bound.** If `f` is absolutely continuous on `[a, b]` and `f a = 0`, then
`∫ₐᵇ |f f'| ≤ (∫ₐᵇ |f'|)² / 2`, the left side being a lower integral over `(a, b]`. -/
theorem lintegral_enorm_mul_deriv_le (hf : AbsolutelyContinuousOnInterval f a b)
    (hfa : f a = 0) :
    ∫⁻ x in Ioc a b, ‖f x * deriv f x‖ₑ ≤
      ENNReal.ofReal ((∫ t in a..b, |deriv f t|) ^ 2 / 2) := by
  rcases lt_or_ge b a with hab | hab
  · simp [Ioc_eq_empty (not_lt.2 hab.le)]
  exact (setLIntegral_mono' measurableSet_Ioc fun _ hx ↦
    enorm_mul_deriv_le_of_eq_zero hf hfa (Ioc_subset_Icc_self hx)).trans_eq
      (hf.intervalIntegrable_deriv.abs.lintegral_ofReal_integral_mul_eq hab
        (Eventually.of_forall fun _ ↦ abs_nonneg _))

end AbsolutelyContinuousOnInterval
