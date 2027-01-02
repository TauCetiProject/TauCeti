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
# Dominated convergence for Lebesgue integrals of powers

For a finite measure `μ`, a function `f : X → ℝ≥0∞` with a finite integral and exponents `p` that
lie eventually in `[0, 1]`, the bound `f ^ p ≤ 1 + f` gives dominated convergence for the integrals
of `f ^ p`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace AEMeasurable

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Dominated convergence for powers: let `f` have a finite integral for a finite measure, and let
the exponents `p` lie eventually in `[0, 1]`. If `f ^ p` tends to `g` almost everywhere, then the
integral of `f ^ p` tends to that of `g`. -/
theorem tendsto_lintegral_rpow_of_eventually_mem_Icc [IsFiniteMeasure μ] {l : Filter ℝ}
    [l.IsCountablyGenerated] {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (htop : ∫⁻ x, f x ∂μ ≠ ∞)
    (hl : ∀ᶠ p in l, p ∈ Icc (0 : ℝ) 1) (hlim : ∀ᵐ x ∂μ, Tendsto (fun p ↦ f x ^ p) l (𝓝 (g x))) :
    Tendsto (fun p : ℝ ↦ ∫⁻ x, f x ^ p ∂μ) l (𝓝 (∫⁻ x, g x ∂μ)) := by
  refine tendsto_lintegral_filter_of_dominated_convergence' (fun x ↦ 1 + f x)
    (Eventually.of_forall fun p ↦ hf.pow_const p) ?_ ?_ hlim
  · filter_upwards [hl] with p hp
    exact ae_of_all _ fun x ↦ (ENNReal.rpow_le_rpow le_add_self hp.1).trans
      (ENNReal.rpow_le_self_of_one_le le_self_add hp.2)
  · rw [lintegral_add_left measurable_const, lintegral_one]
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top μ univ, htop⟩

end AEMeasurable
