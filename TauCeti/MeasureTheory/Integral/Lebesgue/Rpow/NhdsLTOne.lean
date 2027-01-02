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
# Lebesgue integrals of powers as the exponent increases to one

For a finite measure `μ` and an almost everywhere measurable `f : X → ℝ≥0∞`, the integral of
`f ^ p` tends to the integral of `f` as `p` increases to one, including when the latter is
infinite. When `∫⁻ x, f x ∂μ` is finite, dominated convergence applies with the bound
`f ^ p ≤ 1 + f` for `0 ≤ p ≤ 1`; otherwise Fatou's lemma forces the integrals to diverge.

The dominated convergence step, `tendsto_lintegral_rpow_of_eventually_mem_Ioo`, holds for any
countably generated filter of exponents that lie eventually in `(0, 1)`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Dominated convergence for powers: let `f` have a finite integral for a finite measure, and let
the exponents `p` lie eventually in `(0, 1)`. If `f ^ p` tends to `g` almost everywhere, then the
integral of `f ^ p` tends to that of `g`. -/
theorem tendsto_lintegral_rpow_of_eventually_mem_Ioo [IsFiniteMeasure μ] {l : Filter ℝ}
    [l.IsCountablyGenerated] {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (htop : ∫⁻ x, f x ∂μ ≠ ∞)
    (hl : ∀ᶠ p in l, p ∈ Ioo (0 : ℝ) 1) (hlim : ∀ᵐ x ∂μ, Tendsto (fun p ↦ f x ^ p) l (𝓝 (g x))) :
    Tendsto (fun p : ℝ ↦ ∫⁻ x, f x ^ p ∂μ) l (𝓝 (∫⁻ x, g x ∂μ)) := by
  refine tendsto_lintegral_filter_of_dominated_convergence' (fun x ↦ 1 + f x)
    (Eventually.of_forall fun p ↦ hf.pow_const p) ?_ ?_ hlim
  · filter_upwards [hl] with p hp
    exact ae_of_all _ fun x ↦ (ENNReal.rpow_le_rpow le_add_self hp.1.le).trans
      (ENNReal.rpow_le_self_of_one_le le_self_add hp.2.le)
  · rw [lintegral_add_left measurable_const, lintegral_one]
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top μ univ, htop⟩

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
  exact tendsto_lintegral_rpow_of_eventually_mem_Ioo hf htop (Ioo_mem_nhdsLT zero_lt_one)
    (ae_of_all _ hlim)

end TauCeti
