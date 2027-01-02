/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.Rpow.NhdsLTOne

/-!
# Lebesgue integrals of powers as the exponent decreases to zero

For a finite measure `μ` and an almost everywhere measurable `f : X → ℝ≥0∞` with a finite integral,
the integral of `f ^ p` tends to `μ {x | 0 < f x}` as `p` decreases to zero: where `0 < f x < ∞` the
power tends to `1`, and where `f x = 0` it is `0` for every `p > 0`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- For a finite measure and a function `f` with a finite integral, the Lebesgue integral of `f ^ p`
tends to the measure of the set where `f > 0` as the exponent `p` decreases to zero. -/
theorem tendsto_lintegral_rpow_nhdsGT_zero [IsFiniteMeasure μ] {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (htop : ∫⁻ x, f x ∂μ ≠ ∞) :
    Tendsto (fun p : ℝ ↦ ∫⁻ x, f x ^ p ∂μ) (𝓝[>] 0) (𝓝 (μ {x | 0 < f x})) := by
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun p : ℝ ↦ f x ^ p) (𝓝[>] 0)
      (𝓝 ({x | 0 < f x}.indicator 1 x)) := by
    filter_upwards [ae_lt_top' hf htop] with x hx
    rcases eq_or_ne (f x) 0 with h0 | h0
    · rw [indicator_of_notMem (by simp [h0])]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      rw [h0, ENNReal.zero_rpow_of_pos hp]
    · have h := (ENNReal.continuous_const_rpow _ h0 hx.ne).tendsto 0
      rw [indicator_of_mem (pos_iff_ne_zero.mpr h0)]
      simpa using h.mono_left nhdsWithin_le_nhds
  have h := tendsto_lintegral_rpow_of_eventually_mem_Ioo hf htop (Ioo_mem_nhdsGT zero_lt_one) hlim
  rwa [lintegral_indicator_one₀ (nullMeasurableSet_lt aemeasurable_const hf)] at h

end TauCeti
