/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Interval integrals of `Lᵖ` functions on the line

For a continuous scalar function `ρ`, the integral `∫ s in a..b, ρ s • g s` over a bounded interval
is a continuous function of `g ∈ Lᵖ(ℝ, E)`, for every `1 ≤ p ≤ ∞`
(`MeasureTheory.Lp.continuous_intervalIntegral_smul`): it is the Hölder pairing of `g` with the
restriction of `ρ` to the interval, extended by zero. This passes identities such as the fundamental
theorem of calculus from smooth functions to limits of their derivatives in `Lᵖ`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Interval

namespace MeasureTheory.Lp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {ρ : ℝ → ℝ}

/-- For a continuous scalar function `ρ`, the integral `∫ s in a..b, ρ s • g s` depends
continuously on `g ∈ Lᵖ(ℝ, E)`. -/
theorem continuous_intervalIntegral_smul (hρ : Continuous ρ) (a b : ℝ) :
    Continuous fun g : Lp E p (volume : Measure ℝ) ↦ ∫ s in a..b, ρ s • g s := by
  have : Fact (1 ≤ p.conjExponent) := ⟨by simp [ENNReal.conjExponent]⟩
  -- the restriction of `ρ` to the interval lies in the dual exponent
  have hm : MemLp ((Ι a b).indicator ρ) p.conjExponent volume :=
    (memLp_indicator_iff_restrict measurableSet_uIoc.nullMeasurableSet).2 <|
      hρ.continuousOn.memLp_restrict_of_subset_isCompact isCompact_uIcc measurableSet_uIoc
        uIoc_subset_uIcc _
  have h : Continuous fun g : Lp E p (volume : Measure ℝ) ↦ ∫ s in Ι a b, ρ s • g s := by
    refine (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).lpPairing volume
      p.conjExponent p) hm.toLp).continuous.congr fun g ↦ ?_
    rw [ContinuousLinearMap.lpPairing_eq_integral, ← integral_indicator measurableSet_uIoc]
    refine integral_congr_ae (hm.coeFn_toLp.mono fun s hs ↦ ?_)
    by_cases hs' : s ∈ Ι a b <;> simp [hs, hs']
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact h.const_smul _

end MeasureTheory.Lp
