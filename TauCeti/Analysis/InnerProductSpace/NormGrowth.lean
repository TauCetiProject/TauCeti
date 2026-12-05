/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Norm growth in real inner product spaces

`TauCeti.enorm_le_add_lintegral_of_inner_le` uses `HasDerivWithinAt.sqrt_norm_sq_add`
to regularize the norm at zero, then integrates an upper bound on the radial velocity.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

/-- For `ε > 0`, the derivative of `√(‖x‖ ^ 2 + ε)` is the radial pairing
divided by the regularized norm. -/
theorem HasDerivWithinAt.sqrt_norm_sq_add {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Set ℝ} {x : ℝ → E} {x' : E} {s ε : ℝ}
    (hx : HasDerivWithinAt x x' I s) (hε : 0 < ε) :
    HasDerivWithinAt (fun r ↦ √(‖x r‖ ^ 2 + ε))
      (⟪x s, x'⟫_ℝ / √(‖x s‖ ^ 2 + ε)) I s := by
  let L : E →L[ℝ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hcL : HasDerivWithinAt (L ∘ x) (L x') I s := by
    simpa only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply_one] using
      (L.comp_hasFDerivWithinAt hx.hasFDerivWithinAt).hasDerivWithinAt
  have hsq := hcL.norm_sq.add_const ε
  have hnorm (y : E) : ‖L y‖ = ‖y‖ := UniformSpace.Completion.norm_coe y
  have hinner (y z : E) : ⟪L y, L z⟫_ℝ = ⟪y, z⟫_ℝ :=
    UniformSpace.Completion.inner_coe y z
  simp only [Function.comp_apply, hnorm, hinner] at hsq
  convert hsq.sqrt (by positivity) using 1
  ring

namespace TauCeti

/-- A bound on the radial component of the velocity bounds the growth of the norm by the
integral of that bound, including when the trajectory passes through zero. -/
theorem enorm_le_add_lintegral_of_inner_le {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {x x' : ℝ → E} {B : ℝ → ℝ}
    (hx : ContinuousOn x (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivWithinAt x (x' s) (Ioi s) s)
    (hB : AEMeasurable B (volume.restrict (Icc a b))) (hn : ∀ s ∈ Icc a b, 0 ≤ B s)
    (h : ∀ s ∈ Ioo a b, ⟪x s, x' s⟫_ℝ ≤ B s * ‖x s‖) :
    ‖x b‖ₑ ≤ ‖x a‖ₑ + ∫⁻ s in Icc a b, ENNReal.ofReal (B s) := by
  by_cases htop : (∫⁻ s in Icc a b, ENNReal.ofReal (B s)) = ∞
  · simp [htop]
  have hae : 0 ≤ᵐ[volume.restrict (Icc a b)] B :=
    (ae_restrict_mem measurableSet_Icc).mono hn
  have hBi : IntegrableOn B (Icc a b) :=
    ⟨hB.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hae).2 (lt_top_iff_ne_top.mpr htop)⟩
  have hε (ε : ℝ) (hε : 0 < ε) :
      √(‖x b‖ ^ 2 + ε) ≤ √(‖x a‖ ^ 2 + ε) + ∫ s in a..b, B s := by
    have hc : ContinuousOn (fun s ↦ √(‖x s‖ ^ 2 + ε)) (Icc a b) :=
      Real.continuous_sqrt.comp_continuousOn ((hx.norm.pow 2).add continuousOn_const)
    have hder (s : ℝ) (hs : s ∈ Ioo a b) :
        HasDerivWithinAt (fun r ↦ √(‖x r‖ ^ 2 + ε))
          (⟪x s, x' s⟫_ℝ / √(‖x s‖ ^ 2 + ε)) (Ioi s) s := (hd s hs).sqrt_norm_sq_add hε
    have hbound (s : ℝ) (hs : s ∈ Ioo a b) :
        ⟪x s, x' s⟫_ℝ / √(‖x s‖ ^ 2 + ε) ≤ B s := by
      have hroot : ‖x s‖ ≤ √(‖x s‖ ^ 2 + ε) := by
        calc
          ‖x s‖ = √(‖x s‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le)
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
