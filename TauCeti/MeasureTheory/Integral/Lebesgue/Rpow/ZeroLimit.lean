/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.Rpow.Basic

/-!
# Lebesgue integrals of powers as the exponent decreases to zero

For a measure `μ` and an almost everywhere measurable `f : X → ℝ≥0∞` with a finite integral, the
integral of `f ^ p` tends to `μ {x | 0 < f x}` as `p` decreases to zero: where `0 < f x < ∞` the
power tends to `1`, and where `f x = 0` it is `0` for every `p > 0`. If `μ {x | 0 < f x}` is finite,
dominated convergence applies on this set; otherwise Fatou's lemma forces the integrals to diverge.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace AEMeasurable

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- For a function `f` with a finite integral, the Lebesgue integral of `f ^ p` tends to the measure
of the set where `f > 0` as the exponent `p` decreases to zero. The measure is arbitrary. -/
theorem tendsto_lintegral_rpow_nhdsGT_zero {f : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    (htop : ∫⁻ x, f x ∂μ ≠ ∞) :
    Tendsto (fun p : ℝ ↦ ∫⁻ x, f x ^ p ∂μ) (𝓝[>] 0) (𝓝 (μ {x | 0 < f x})) := by
  set s : Set X := {x | 0 < f x}
  have hs : NullMeasurableSet s μ := nullMeasurableSet_lt aemeasurable_const hf
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun p : ℝ ↦ f x ^ p) (𝓝[>] 0) (𝓝 (s.indicator 1 x)) := by
    filter_upwards [ae_lt_top' hf htop] with x hx
    rcases eq_or_ne (f x) 0 with h0 | h0
    · rw [indicator_of_notMem (by simp [s, h0])]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      rw [h0, ENNReal.zero_rpow_of_pos hp]
    · have h := (ENNReal.continuous_const_rpow _ h0 hx.ne).tendsto 0
      rw [indicator_of_mem (show x ∈ s from pos_iff_ne_zero.mpr h0)]
      simpa using h.mono_left nhdsWithin_le_nhds
  rcases eq_or_ne (μ s) ∞ with hμs | hμs
  · have hfatou := lintegral_liminf_le' (μ := μ) (u := 𝓝[>] (0 : ℝ)) fun p ↦ hf.pow_const p
    rw [lintegral_congr_ae (hlim.mono fun x hx ↦ hx.liminf_eq), lintegral_indicator_one₀ hs,
      hμs] at hfatou
    rw [hμs]
    exact tendsto_of_le_liminf_of_limsup_le hfatou le_top
  -- Only the set where `f > 0` contributes to the integrals, and it has finite measure.
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hμs
  have hI : ∀ᶠ p in 𝓝[>] (0 : ℝ), p ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp using Ioo_subset_Icc_self hp
  have h := (hf.restrict (s := s)).tendsto_lintegral_rpow_of_eventually_mem_Icc
    (ne_top_of_le_ne_top htop (setLIntegral_le_lintegral s f)) hI (ae_restrict_of_ae hlim)
  rw [lintegral_indicator_one₀ (hs.mono_ac Measure.absolutelyContinuous_restrict),
    Measure.restrict_apply_self] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  refine setLIntegral_eq_of_support_subset fun x hx ↦
    show 0 < f x from pos_iff_ne_zero.mpr fun h0 ↦ hx ?_
  simp [h0, ENNReal.zero_rpow_of_pos hp]

end AEMeasurable
