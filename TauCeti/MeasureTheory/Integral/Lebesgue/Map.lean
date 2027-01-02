/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

import TauCeti.MeasureTheory.MeasurableSpace.Projection

/-!
# Lower integrals under measure-preserving maps

Mathlib's change of variables `MeasureTheory.MeasurePreserving.lintegral_comp` asks for the
integrand to be measurable. If the map starts from a standard Borel space and takes values in a
space with measurable diagonal, and the target measure is s-finite, no measurability of the
integrand is needed: images of measurable sets are null-measurable.

If the source of the map is a product of three spaces, then Tonelli's theorem turns the integral
over the source into an iterated integral.

## Main results

* `MeasureTheory.lintegral_map_of_standardBorelSpace` gives the image measure formula for
  arbitrary integrands when the map is almost everywhere measurable, the source is standard
  Borel, the target has measurable diagonal and the image measure is s-finite.
* `MeasureTheory.MeasurePreserving.lintegral_comp_of_standardBorel`: composing with a
  measure-preserving map from a standard Borel space preserves every lower integral when
  the target has measurable diagonal and its measure is s-finite.
* `MeasureTheory.MeasurePreserving.lintegral_lintegral_lintegral_comp`: Tonelli's theorem along a
  measure-preserving map out of a product of three spaces.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- A measure-preserving map from a standard Borel space to a space with measurable diagonal
and an s-finite measure preserves the lower integral of every function `g`, measurable or not. -/
theorem MeasurePreserving.lintegral_comp_of_standardBorel {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [MeasurableSpace β] [MeasurableEq β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α → β} (hf : MeasurePreserving f μ ν)
    (g : β → ℝ≥0∞) : ∫⁻ x, g (f x) ∂μ = ∫⁻ y, g y ∂ν := by
  refine le_antisymm ?_ (by simpa only [hf.map_eq] using lintegral_map_le g hf.aemeasurable)
  obtain ⟨u, hu, hle, heq⟩ := exists_measurable_le_lintegral_eq μ fun x ↦ g (f x)
  -- The supremum of the minorant `u` over the fibres of `f` has null-measurable superlevel sets.
  let w (y : β) : ℝ≥0∞ := ⨆ x ∈ f ⁻¹' {y}, u x
  have hw : NullMeasurable w ν := nullMeasurable_of_Ioi fun c ↦ by
    have h : w ⁻¹' Set.Ioi c = f '' (u ⁻¹' Set.Ioi c) := by
      ext y
      simp [w, lt_iSup_iff, and_comm]
    rw [h]
    exact (hu measurableSet_Ioi).nullMeasurableSet_image
      (hf.measurable.comp measurable_subtypeVal)
  have hle_w (x : α) : u x ≤ w (f x) := le_biSup u (s := f ⁻¹' {f x}) rfl
  have hw_le (y : β) : w y ≤ g y := iSup₂_le fun x (hx : f x = y) ↦ hx ▸ hle x
  calc ∫⁻ x, g (f x) ∂μ = ∫⁻ x, u x ∂μ := heq
    _ ≤ ∫⁻ x, w (f x) ∂μ := lintegral_mono hle_w
    _ = ∫⁻ y, w y ∂ν := hf.lintegral_comp' hw.aemeasurable
    _ ≤ ∫⁻ y, g y ∂ν := lintegral_mono hw_le

variable {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
  [MeasurableEq X] {μ : Measure Ω} {p : Ω → X} [SFinite (μ.map p)]

/-- For an almost everywhere measurable map from a standard Borel space to a space with
measurable diagonal and s-finite image measure, change of variables holds for the lower integral
of every function, measurable or not. -/
theorem lintegral_map_of_standardBorelSpace (hp : AEMeasurable p μ) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ.map p = ∫⁻ ω, f (p ω) ∂μ := by
  have h : MeasurePreserving (hp.mk p) μ (μ.map p) :=
    ⟨hp.measurable_mk, (Measure.map_congr hp.ae_eq_mk).symm⟩
  rw [← h.lintegral_comp_of_standardBorel]
  exact lintegral_congr_ae (hp.ae_eq_mk.mono fun ω hω ↦ by simp only [hω])

/-- **Tonelli's theorem along a measure-preserving map out of a product of three spaces.** If `T`
carries `(μ.prod ν).prod ρ` to `τ`, with `ν` and `ρ` s-finite, then the integral of an almost
everywhere measurable function against `τ` is an iterated integral over the three factors. -/
theorem MeasurePreserving.lintegral_lintegral_lintegral_comp {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} {ρ : Measure γ} {τ : Measure δ} [SFinite ν] [SFinite ρ]
    {T : (α × β) × γ → δ} (hT : MeasurePreserving T ((μ.prod ν).prod ρ) τ) {f : δ → ℝ≥0∞}
    (hf : AEMeasurable f τ) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, f (T ((a, b), c)) ∂ρ ∂ν ∂μ = ∫⁻ d, f d ∂τ := by
  have h := hf.comp_quasiMeasurePreserving hT.quasiMeasurePreserving
  rw [← hT.lintegral_comp' hf]
  exact ((lintegral_prod _ h).trans (lintegral_prod _ h.lintegral_prod_right')).symm

end MeasureTheory
