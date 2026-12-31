/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import TauCeti.MeasureTheory.MeasurableSpace.Analytic

/-!
# Lower integrals under measure-preserving maps

Mathlib's change of variables `MeasureTheory.MeasurePreserving.lintegral_comp` asks for the
integrand to be measurable. If the map starts from a standard Borel space and takes values in a
countably separated measurable space, and the target measure is s-finite, no measurability of the
integrand is needed: analytic sets are null-measurable for every s-finite measure.

If the source of the map is a product of three spaces, then Tonelli's theorem turns the integral
over the source into an iterated integral.

## Main results

* `MeasureTheory.MeasurePreserving.lintegral_comp_of_standardBorel`: composing with a
  measure-preserving map out of a standard Borel space, into a countably separated space with an
  s-finite measure, preserves the lower integral of every function, measurable or not.
* `MeasureTheory.MeasurePreserving.lintegral_lintegral_lintegral_comp`: Tonelli's theorem along a
  measure-preserving map out of a product of three spaces.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- A measure-preserving map from a standard Borel space to a countably separated measurable space
with an s-finite measure preserves the lower integral of every function `g`, measurable or not. -/
theorem MeasurePreserving.lintegral_comp_of_standardBorel {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [MeasurableSpace β] [MeasurableSpace.CountablySeparated β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α → β} (hf : MeasurePreserving f μ ν)
    (g : β → ℝ≥0∞) : ∫⁻ x, g (f x) ∂μ = ∫⁻ y, g y ∂ν := by
  obtain ⟨_, _, _, _⟩ := exists_opensMeasurableSpace_of_countablySeparated β
  refine le_antisymm ?_ (by simpa only [hf.map_eq] using lintegral_map_le g hf.aemeasurable)
  obtain ⟨u, hu, hle, heq⟩ := exists_measurable_le_lintegral_eq μ fun x ↦ g (f x)
  -- The supremum of the minorant `u` over the fibres of `f` has analytic superlevel sets.
  let w (y : β) : ℝ≥0∞ := ⨆ x ∈ f ⁻¹' {y}, u x
  have hw : NullMeasurable w ν := nullMeasurable_of_Ioi fun c ↦ by
    have h : w ⁻¹' Set.Ioi c = f '' (u ⁻¹' Set.Ioi c) := by
      ext y
      simp [w, lt_iSup_iff, and_comm]
    rw [h]
    exact ((hu measurableSet_Ioi).analyticSet_image hf.measurable).nullMeasurableSet ν
  have hle_w (x : α) : u x ≤ w (f x) := le_biSup u (s := f ⁻¹' {f x}) rfl
  have hw_le (y : β) : w y ≤ g y := iSup₂_le fun x (hx : f x = y) ↦ hx ▸ hle x
  calc ∫⁻ x, g (f x) ∂μ = ∫⁻ x, u x ∂μ := heq
    _ ≤ ∫⁻ x, w (f x) ∂μ := lintegral_mono hle_w
    _ = ∫⁻ y, w y ∂ν := hf.lintegral_comp' hw.aemeasurable
    _ ≤ ∫⁻ y, g y ∂ν := lintegral_mono hw_le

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
