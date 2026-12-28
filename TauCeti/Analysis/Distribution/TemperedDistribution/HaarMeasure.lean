/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.Lp.SMulMeasure

/-!
# Tempered distributions of `Lᵖ` functions for different Haar measures

An `Lᵖ` function `f` on a finite-dimensional real normed space `E`, with respect to an additive
Haar measure `μ`, defines the tempered distribution `φ ↦ ∫ φ • f ∂μ`. Two additive Haar measures
`μ` and `ν` are proportional, so the tempered distributions of the functions in `Lᵖ(μ; F)` are
those of the functions in `Lᵖ(ν; F)`, with proportional norms
(`MeasureTheory.Lp.exists_toTemperedDistribution_eq_and_norm_le`). If `μ = c ν`, then `f` for `μ`
and `c f` for `ν` define the same distribution.

This transfers statements about spaces of distributions containing `Lᵖ` functions for the Lebesgue
measure to an arbitrary additive Haar measure.
-/

public section

open scoped ENNReal NNReal SchwartzMap

namespace MeasureTheory.Lp

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Let `μ` and `ν` be additive Haar measures. The tempered distribution of every `f ∈ Lᵖ(μ; F)` is
that of some `g ∈ Lᵖ(ν; F)`, with `‖g‖ₚ ≤ C ‖f‖ₚ` for a constant `C` independent of `f`. -/
theorem exists_toTemperedDistribution_eq_and_norm_le (μ ν : Measure E) [μ.IsAddHaarMeasure]
    [ν.IsAddHaarMeasure] :
    ∃ C : ℝ, ∀ f : Lp F p μ, ∃ g : Lp F p ν, (g : 𝓢'(E, F)) = f ∧ ‖g‖ ≤ C * ‖f‖ := by
  obtain ⟨c, hc, hμ⟩ : ∃ c : ℝ≥0, 0 < c ∧ μ = c • ν :=
    ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν,
      Measure.isAddLeftInvariant_eq_smul μ ν⟩
  subst hμ
  have hc' : (0 : ℝ) < c := hc
  refine ⟨(c : ℝ) ^ (1 - p.toReal⁻¹), fun f ↦
    ⟨(c : ℝ) ^ (1 - p.toReal⁻¹) • smulMeasureₗᵢ ν p ℂ hc.ne' f, ?_, ?_⟩⟩
  · ext φ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply,
      integral_smul_nnreal_measure, NNReal.smul_def, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul ((c : ℝ) ^ (1 - p.toReal⁻¹)) (smulMeasureₗᵢ ν p ℂ hc.ne' f),
      coeFn_smulMeasureₗᵢ (𝕜 := ℂ) hc.ne' f] with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_smul, ← Real.rpow_add hc', sub_add_cancel, Real.rpow_one,
      smul_comm]
  · rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by positivity)]

end MeasureTheory.Lp
