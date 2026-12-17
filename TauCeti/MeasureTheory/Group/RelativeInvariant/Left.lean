/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.RelativeInvariant.Basic
public import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.Measure

/-!
# Left translations of a measure that scales under right translations

Weight the measure by its right translation character to obtain a right
invariant measure. Inversion turns this measure into left Haar measure.
Undoing the weight gives the scale factor for left translations.
-/

public section

open MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G}

private theorem map_mul_left_of_rightInvariant [μ.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μ] (a : G) :
    μ.map (a * ·) = Measure.modularCharacter a⁻¹ • μ := by
  by_cases hμ : μ = 0
  · simp [hμ]
  have : NeZero μ.inv := ⟨(Measure.map_ne_zero_iff measurable_inv.aemeasurable).2 hμ⟩
  have : μ.inv.IsHaarMeasure := {}
  have he := Measure.map_right_mul_eq_modularCharacter_smul_of_regular μ.inv a⁻¹
  calc
    μ.map (a * ·) = (μ.inv.map (· * a⁻¹)).inv := by
      rw [← Measure.map_inv_comp, Measure.inv_def (μ := μ.inv.map _),
        Measure.map_map measurable_inv (measurable_mul_const _)]
      simp only [Function.comp_def, mul_inv_rev, inv_inv]
    _ = _ := by rw [he, Measure.inv_def, Measure.map_smul _ measurable_inv.aemeasurable,
      ← Measure.inv_def, Measure.inv_inv]

/-- A right translation character determines the left translation factor.
The factor is the ratio of that character to the modular character. -/
theorem map_mul_left_of_right_scales [IsLocallyFiniteMeasure μ]
    {c : G →* ℝ≥0} (hc : Continuous c) (h : ∀ g, μ.map (· * g) = c g • μ) (a : G) :
    μ.map (a * ·) = ((Measure.modularCharacter a⁻¹ * c a : ℝ≥0) : ℝ≥0∞) • μ := by
  let η := μ.withDensity fun x ↦ (c x : ℝ≥0∞)
  have hm : Measurable (fun x ↦ (c x : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp hc.measurable
  have hi : Measurable (fun x ↦ (c x⁻¹ : ℝ≥0∞)) := hm.comp measurable_inv
  have hη : η.withDensity (fun x ↦ (c x⁻¹ : ℝ≥0∞)) = μ := by
    unfold η
    rw [← withDensity_mul μ hm hi]
    convert withDensity_one (μ := μ)
    ext x
    simp only [Pi.mul_apply, Pi.one_apply, ← ENNReal.coe_mul, ← map_mul,
      mul_inv_cancel, map_one, ENNReal.coe_one]
  have : IsLocallyFiniteMeasure η := IsLocallyFiniteMeasure.withDensity_coe hc
  have : η.IsMulRightInvariant := Measure.isMulRightInvariant_withDensity_of_map μ hc h
  have hf : (fun x ↦ (c (a⁻¹ * x)⁻¹ : ℝ≥0∞)) =
      (c a : ℝ≥0∞) • (fun x ↦ (c x⁻¹ : ℝ≥0∞)) := by
    ext x
    simp only [mul_inv_rev, inv_inv, map_mul, ENNReal.coe_mul, Pi.smul_apply, smul_eq_mul,
      mul_comm]
  rw [← hη, ← MeasurableEquiv.coe_mulLeft, MeasurableEquiv.map_withDensity,
    MeasurableEquiv.symm_mulLeft, MeasurableEquiv.coe_mulLeft, MeasurableEquiv.coe_mulLeft,
    map_mul_left_of_rightInvariant a, hf, ENNReal.smul_def, withDensity_smul_measure,
    withDensity_smul _ hi, ← mul_smul, ENNReal.coe_mul]

/-- Right translations that scale a measure on a dense set suffice to
show that every left translation scales the measure. -/
theorem exists_map_mul_left_eq_smul_of_dense [IsLocallyFiniteMeasure μ]
    {S : Set G} (hS : Dense S) (h : ∀ g ∈ S, ∃ c : ℝ≥0, μ.map (· * g) = c • μ)
    (a : G) : ∃ r : ℝ≥0∞, μ.map (a * ·) = r • μ := by
  obtain ⟨c, hc, he⟩ := exists_continuous_character_of_dense_right_scales hS h
  exact ⟨_, map_mul_left_of_right_scales hc he a⟩

end MeasureTheory
