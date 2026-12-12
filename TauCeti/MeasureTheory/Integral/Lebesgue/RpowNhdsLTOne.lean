/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Lebesgue integrals of powers as the exponent increases to one

For a finite measure `μ` and an almost everywhere measurable `f : X → ℝ≥0∞`, the integral of
`f ^ p` tends to the integral of `f` as `p` increases to one, including when the latter is
infinite. When `∫⁻ x, f x ∂μ` is finite, dominated convergence applies with the bound
`f ^ p ≤ 1 + f` for `0 ≤ p ≤ 1`; otherwise Fatou's lemma forces the integrals to diverge.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- An extended nonnegative real power `x ^ p` tends to `x` as `p` increases to one. -/
private lemma tendsto_rpow_nhdsLT_one (x : ℝ≥0∞) :
    Tendsto (fun p : ℝ ↦ x ^ p) (𝓝[<] 1) (𝓝 x) := by
  have hpos : ∀ᶠ p : ℝ in 𝓝[<] 1, 0 < p :=
    mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun _ hp ↦ hp.1
  rcases eq_or_ne x ∞ with rfl | hx
  · exact tendsto_const_nhds.congr' (hpos.mono fun p hp ↦ (ENNReal.top_rpow_of_pos hp).symm)
  have h := ENNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_const_nhds.nnrpow
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto (fun p : ℝ ↦ p) (𝓝[<] 1) (𝓝 1))
    (x := x.toNNReal) (.inr zero_lt_one))
  simp only [Function.comp_def, NNReal.rpow_one, ENNReal.coe_toNNReal hx] at h
  exact h.congr' (hpos.mono fun p hp ↦ by
    rw [ENNReal.coe_rpow_of_nonneg _ hp.le, ENNReal.coe_toNNReal hx])

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- For a finite measure, the Lebesgue integral of `f ^ p` tends to that of `f` as the exponent
`p` increases to one, including when the integral of `f` is infinite. -/
theorem tendsto_lintegral_rpow_nhdsLT_one [IsFiniteMeasure μ] {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    Tendsto (fun p : ℝ ↦ ∫⁻ x, f x ^ p ∂μ) (𝓝[<] 1) (𝓝 (∫⁻ x, f x ∂μ)) := by
  have hlim (x : X) := tendsto_rpow_nhdsLT_one (f x)
  rcases eq_or_ne (∫⁻ x, f x ∂μ) ∞ with htop | htop
  · have hfatou := lintegral_liminf_le' (μ := μ) (u := 𝓝[<] (1 : ℝ)) fun p ↦ hf.pow_const p
    simp only [fun x ↦ (hlim x).liminf_eq, htop] at hfatou
    rw [htop]
    exact tendsto_of_le_liminf_of_limsup_le hfatou le_top
  refine tendsto_lintegral_filter_of_dominated_convergence' (fun x ↦ 1 + f x)
    (Eventually.of_forall fun p ↦ hf.pow_const p) ?_ ?_ (ae_of_all _ hlim)
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
    refine ae_of_all _ fun x ↦ ?_
    rcases le_total (f x) 1 with hx | hx
    · exact (ENNReal.rpow_le_one hx hp.1.le).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le hx hp.2.le).trans (by simp)
  · rw [lintegral_add_left measurable_const, lintegral_one]
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top μ univ, htop⟩

end TauCeti
