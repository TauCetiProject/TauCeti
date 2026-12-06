/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Norm growth in real inner product spaces

`TauCeti.enorm_le_add_lintegral_of_inner_le` bounds the final norm by the initial norm
plus the nonnegative extended integral of `ENNReal.ofReal ∘ B` over the interval when
`⟪x, x′⟫ ≤ B * ‖x‖`. Thus only the positive part of `B` contributes. The bound holds even
when `x` passes through zero and supports spatially semidiscrete parabolic error estimates.
The calculus dependency provides the
regularized norm derivative `HasDerivWithinAt.sqrt_norm_sq_add`.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TauCeti

/-- For `a ≤ b`, let a trajectory be continuous on `[a, b]` with right derivative `x′`
on its interior.
If the radial pairing satisfies `⟪x, x′⟫ ≤ B * ‖x‖` there and `B` is a.e. measurable on
`[a, b]`, then the final norm is at most the initial norm plus the nonnegative extended
integral of `ENNReal.ofReal ∘ B` over `[a, b]`. This also holds if the trajectory passes
through zero. -/
theorem enorm_le_add_lintegral_of_inner_le {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {x x' : ℝ → E} {B : ℝ → ℝ}
    (hx : ContinuousOn x (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivWithinAt x (x' s) (Ioi s) s)
    (hB : AEMeasurable B (volume.restrict (Icc a b)))
    (h : ∀ s ∈ Ioo a b, ⟪x s, x' s⟫_ℝ ≤ B s * ‖x s‖) :
    ‖x b‖ₑ ≤ ‖x a‖ₑ + ∫⁻ s in Icc a b, ENNReal.ofReal (B s) := by
  wlog hn : ∀ s ∈ Icc a b, 0 ≤ B s generalizing B
  · have hmax s : ENNReal.ofReal (max (B s) 0) = ENNReal.ofReal (B s) := by simp
    simpa only [hmax] using this (hB.max aemeasurable_const)
      (fun s hs ↦ (h s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (fun s _ ↦ le_max_right (B s) 0)
  by_cases htop : (∫⁻ s in Icc a b, ENNReal.ofReal (B s)) = ∞
  · simp [htop]
  have hae : 0 ≤ᵐ[volume.restrict (Icc a b)] B := (ae_restrict_mem measurableSet_Icc).mono hn
  have hBi : IntegrableOn B (Icc a b) :=
    ⟨hB.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hae).2 (lt_top_iff_ne_top.mpr htop)⟩
  have hε (ε : ℝ) (hε : 0 < ε) :
      √(‖x b‖ ^ 2 + ε) ≤ √(‖x a‖ ^ 2 + ε) + ∫ s in a..b, B s := by
    have hc : ContinuousOn (fun s ↦ √(‖x s‖ ^ 2 + ε)) (Icc a b) :=
      Real.continuous_sqrt.comp_continuousOn ((hx.norm.pow 2).add continuousOn_const)
    have hder (s : ℝ) (hs : s ∈ Ioo a b) :
        HasDerivWithinAt (fun r ↦ √(‖x r‖ ^ 2 + ε))
          (⟪x s, x' s⟫_ℝ / √(‖x s‖ ^ 2 + ε)) (Ioi s) s :=
      (hd s hs).sqrt_norm_sq_add (by positivity)
    have hbound (s : ℝ) (hs : s ∈ Ioo a b) :
        ⟪x s, x' s⟫_ℝ / √(‖x s‖ ^ 2 + ε) ≤ B s := by
      have hroot : ‖x s‖ ≤ √(‖x s‖ ^ 2 + ε) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_right hε.le)
      exact (div_le_iff₀ (by positivity)).2
        ((h s hs).trans (mul_le_mul_of_nonneg_left hroot (hn s (Ioo_subset_Icc_self hs))))
    have hi := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hc hder hBi hbound
    linarith
  have hc (s : ℝ) : Continuous (fun ε : ℝ ↦ √(‖x s‖ ^ 2 + ε)) :=
    Real.continuous_sqrt.comp (continuous_const.add continuous_id)
  have hlim := le_of_tendsto_of_tendsto
    ((hc b).continuousWithinAt : ContinuousWithinAt _ (Ioi (0 : ℝ)) 0)
    (((hc a).add continuous_const).continuousWithinAt : ContinuousWithinAt
      (fun ε ↦ √(‖x a‖ ^ 2 + ε) + ∫ s in a..b, B s) (Ioi (0 : ℝ)) 0)
    (eventually_mem_nhdsWithin.mono hε)
  have hr : ‖x b‖ ≤ ‖x a‖ + ∫ s in a..b, B s := by
    simpa only [Pi.add_apply, add_zero, Real.sqrt_sq (norm_nonneg _)] using hlim
  have hint : ENNReal.ofReal (∫ s in a..b, B s) = ∫⁻ s in Icc a b, ENNReal.ofReal (B s) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact ofReal_integral_eq_lintegral_ofReal hBi hae
  have hin := intervalIntegral.integral_nonneg_of_ae_restrict hab hae
  simpa only [ENNReal.ofReal_add (norm_nonneg _) hin, ofReal_norm, hint] using
    ENNReal.ofReal_le_ofReal hr

end TauCeti
