/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Pushforward integrals of weighted measures on standard Borel carriers

This file gives `MeasureTheory.lintegral_map_withDensity_of_injOn`: the pushforward Lebesgue
integral of a weighted measure `μ.withDensity d` under a map `f` that is measurable and injective
on a standard Borel carrier `s` of `d`, into a countably separated codomain, valid for any
nonnegative integrand without measurability assumptions. It sits in `Constructions/Polish/`
because the proof uses Lusin–Souslin (`Measurable.measurableEmbedding`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- **Pushforward integral of a weighted measure into a countably separated codomain**, for an
a.e.-measurable, a.e.-finite density and a map measurable and injective on a standard Borel carrier
of the density, valid for any nonnegative integrand `g` without measurability assumptions. -/
theorem lintegral_map_withDensity_of_injOn
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace.CountablySeparated β]
    {μ : Measure α} {s : Set α} [StandardBorelSpace s]
    {d : α → ℝ≥0∞} (hd : AEMeasurable d μ) (hfin : ∀ᵐ x ∂μ, d x < ∞)
    (hvan : ∀ᵐ x ∂μ, d x ≠ 0 → x ∈ s)
    {f : α → β} (hf_meas : Measurable (s.domRestrict f)) (hf_inj : Set.InjOn f s)
    (g : β → ℝ≥0∞) :
    ∫⁻ y, g y ∂(μ.withDensity d).map f = ∫⁻ x, d x * g (f x) ∂μ := by
  rw [lintegral_map_of_measurableEmbedding_domRestrict ((ae_withDensity_iff' hd).2 hvan)
    (hf_meas.measurableEmbedding hf_inj.injective),
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hd hfin]
  simp only [Pi.mul_apply]

end MeasureTheory
