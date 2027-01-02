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
import TauCeti.MeasureTheory.Integral.Lebesgue.Rpow.Basic

/-!
# Lebesgue integrals of powers as the exponent increases to one

For a finite measure `μ` and an almost everywhere measurable `f : X → ℝ≥0∞`, the integral of
`f ^ p` tends to the integral of `f` as `p` increases to one, including when the latter is
infinite. When `∫⁻ x, f x ∂μ` is finite, dominated convergence applies
(`AEMeasurable.tendsto_lintegral_rpow_of_eventually_mem_Icc`); otherwise Fatou's lemma forces the
integrals to diverge.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace AEMeasurable

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- For a finite measure, the Lebesgue integral of `f ^ p` tends to that of `f` as the exponent
`p` increases to one, including when the integral of `f` is infinite. -/
theorem tendsto_lintegral_rpow_nhdsLT_one [IsFiniteMeasure μ] {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    Tendsto (fun p : ℝ ↦ ∫⁻ x, f x ^ p ∂μ) (𝓝[<] 1) (𝓝 (∫⁻ x, f x ∂μ)) := by
  have hlim (x : X) : Tendsto (fun p : ℝ ↦ f x ^ p) (𝓝[<] 1) (𝓝 (f x)) := by
    simpa using (ENNReal.continuousAt_const_rpow_of_pos (f x) one_pos).tendsto.mono_left
      nhdsWithin_le_nhds
  rcases eq_or_ne (∫⁻ x, f x ∂μ) ∞ with htop | htop
  · have hfatou := lintegral_liminf_le' (μ := μ) (u := 𝓝[<] (1 : ℝ)) fun p ↦ hf.pow_const p
    simp only [fun x ↦ (hlim x).liminf_eq, htop] at hfatou
    rw [htop]
    exact tendsto_of_le_liminf_of_limsup_le hfatou le_top
  have hI : ∀ᶠ p in 𝓝[<] (1 : ℝ), p ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp using Ioo_subset_Icc_self hp
  exact hf.tendsto_lintegral_rpow_of_eventually_mem_Icc htop hI (ae_of_all _ hlim)

end AEMeasurable
