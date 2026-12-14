/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.MeasureTheory.Group.Integral

/-!
# Right translations that scale a measure

Suppose right translations by a dense set of elements scale a nonzero
locally finite measure. A test function with nonzero integral determines
a continuous scale factor. The formula then holds for every translation.
-/

public section

open MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsLocallyFiniteMeasure μ]

omit [SecondCountableTopology G] [T2Space G] in
private theorem continuous_integral_right (μ : Measure G) [IsLocallyFiniteMeasure μ]
    (f : CompactlySupportedContinuousMap G ℝ) :
    Continuous (fun g : G ↦ ∫ x, f (x * g) ∂μ) := by
  have hf : Continuous (f : G → ℝ) := f.continuous
  have h := continuous_integral_apply_inv_mul (μ := μ.inv) hf f.hasCompactSupport
  simpa only [TauCeti.integral_inv_measure, inv_inv] using h

/-- If right translations scale the measure for a dense set of elements,
then they scale it by a continuous character on the group. -/
theorem exists_continuous_character_of_dense_right_scales
    {S : Set G} (hS : Dense S)
    (h : ∀ g ∈ S, ∃ c : ℝ≥0, μ.map (· * g) = c • μ) :
    ∃ c : G →* ℝ≥0, Continuous c ∧ ∀ g, μ.map (· * g) = c g • μ := by
  by_cases hμ : μ = 0
  · exact ⟨1, continuous_one, by simp [hμ]⟩
  obtain ⟨f, hf⟩ : ∃ f : CompactlySupportedContinuousMap G ℝ, ∫ x, f x ∂μ ≠ 0 := by
    by_contra! he
    apply hμ
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    rw [he, integral_zero_measure]
  let c : G → ℝ≥0 := fun g ↦ Real.toNNReal ((∫ x, f (x * g) ∂μ) / ∫ x, f x ∂μ)
  have hc : Continuous c :=
    continuous_real_toNNReal.comp ((continuous_integral_right μ f).div_const _)
  have hfc : Continuous (f : G → ℝ) := f.continuous
  have hc_eq (g : G) (r : ℝ≥0) (hr : μ.map (· * g) = r • μ) : c g = r := by
    unfold c
    rw [← integral_map (measurable_mul_const g).aemeasurable hfc.aestronglyMeasurable,
      hr, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
      mul_div_cancel_right₀ _ hf, Real.toNNReal_coe]
  have he (g : G) : μ.map (· * g) = c g • μ := by
    have : IsFiniteMeasureOnCompacts (μ.map (· * g)) :=
      Measure.IsFiniteMeasureOnCompacts.map μ (Homeomorph.mulRight g)
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro φ
    have hφc : Continuous (φ : G → ℝ) := φ.continuous
    have heq : EqOn (fun k ↦ ∫ x, φ (x * k) ∂μ)
        (fun k ↦ (c k : ℝ) * ∫ x, φ x ∂μ) S := by
      intro k hk
      obtain ⟨r, hr⟩ := h k hk
      dsimp only
      rw [hc_eq _ _ hr,
        ← integral_map (measurable_mul_const k).aemeasurable hφc.aestronglyMeasurable,
        hr, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    rw [integral_map (measurable_mul_const g).aemeasurable hφc.aestronglyMeasurable,
      integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    exact heq.closure (continuous_integral_right μ φ)
      ((NNReal.continuous_coe.comp hc).mul continuous_const) (hS g)
  refine ⟨⟨⟨c, hc_eq 1 1 (by simp)⟩, ?_⟩, hc, he⟩
  intro a b
  apply hc_eq
  calc
    μ.map (· * (a * b)) = (μ.map (· * a)).map (· * b) := by
      rw [Measure.map_map (measurable_mul_const _) (measurable_mul_const _)]
      simp only [Function.comp_def, mul_assoc]
    _ = _ := by
      rw [he a, Measure.map_smul _ (measurable_mul_const b).aemeasurable,
        he b, mul_smul]

end MeasureTheory
