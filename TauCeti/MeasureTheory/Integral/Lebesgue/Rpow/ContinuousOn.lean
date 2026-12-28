/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Continuity of the Lebesgue integral of a power in the exponent

For an almost everywhere measurable `f : X → ℝ≥0∞`, the integral `∫⁻ f ^ p` is a continuous
function of the exponent `p` on the set of positive exponents at which it is finite. This set is an
interval, and continuity holds up to those of its end points that belong to it.

The exponent `0` is excluded because `p ↦ 0 ^ p` is not continuous there.

## Main results

* `TauCeti.continuousOn_lintegral_rpow`: continuity in the exponent.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The Lebesgue integral of `f ^ p` is a continuous function of the exponent `p` on the set of
positive exponents at which it is finite, including at the end points that belong to this set. -/
theorem continuousOn_lintegral_rpow {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ContinuousOn (fun p : ℝ ↦ ∫⁻ x, f x ^ p ∂μ) {p : ℝ | 0 < p ∧ ∫⁻ x, f x ^ p ∂μ ≠ ∞} := by
  set S := {p : ℝ | 0 < p ∧ ∫⁻ x, f x ^ p ∂μ ≠ ∞}
  intro p hp
  -- Near `p`, the exponents in `S` lie between two exponents `a` and `b` of `S`.
  obtain ⟨a, ha, hap⟩ : ∃ a ∈ S, ∀ᶠ q in 𝓝[S] p, a ≤ q := by
    by_cases h : ∃ a ∈ S, a < p
    · obtain ⟨a, ha, hap⟩ := h
      exact ⟨a, ha, nhdsWithin_le_nhds ((eventually_gt_nhds hap).mono fun _ ↦ le_of_lt)⟩
    · push Not at h
      exact ⟨p, hp, eventually_nhdsWithin_of_forall h⟩
  obtain ⟨b, hb, hpb⟩ : ∃ b ∈ S, ∀ᶠ q in 𝓝[S] p, q ≤ b := by
    by_cases h : ∃ b ∈ S, p < b
    · obtain ⟨b, hb, hpb⟩ := h
      exact ⟨b, hb, nhdsWithin_le_nhds ((eventually_lt_nhds hpb).mono fun _ ↦ le_of_lt)⟩
    · push Not at h
      exact ⟨p, hp, eventually_nhdsWithin_of_forall h⟩
  refine tendsto_lintegral_filter_of_dominated_convergence' (fun x ↦ f x ^ a + f x ^ b)
    (Eventually.of_forall fun q ↦ hf.pow_const q) ?_ ?_ (ae_of_all _ fun x ↦
      (ENNReal.continuousAt_const_rpow_of_pos (f x) hp.1).continuousWithinAt)
  · filter_upwards [hap, hpb] with q haq hqb
    refine ae_of_all _ fun x ↦ ?_
    rcases le_total (f x) 1 with hx | hx
    · exact (ENNReal.rpow_le_rpow_of_exponent_ge hx haq).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le hx hqb).trans le_add_self
  · rw [lintegral_add_left' (hf.pow_const a)]
    exact ENNReal.add_ne_top.mpr ⟨ha.2, hb.2⟩

end TauCeti
