/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Universal
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Bounded densities of dominated vector measures

Let `μ` be a positive measure, `X` a real normed space with the Radon–Nikodým property with respect
to `μ`, and `ν` an `X`-valued vector measure of finite variation dominated by a multiple of `μ`,
`‖ν s‖ ≤ C * μ s` for every measurable `s`. Then `ν` has a density with respect to `μ`. This file
shows that the density can be chosen strongly measurable and bounded by `C` at every point, not only
almost everywhere.

If `μ` is finite, then the variation of `ν` is automatically finite, and the intrinsic
Radon–Nikodým property of `X` implies the property with respect to `μ`. In particular, if `X` has
the Radon–Nikodým property and `‖ν s‖ ≤ μ s` for every measurable `s`, with `μ` finite, then `ν` has
a density with values in the closed unit ball. For an arbitrary `μ` the intrinsic property is not
enough: if `μ` gives infinite mass to a single point `a`, then the Dirac measure at `a` is dominated
by `μ`, but every `μ`-integrable function vanishes at `a`.

The σ-algebra is arbitrary. For the predictable σ-algebra on `time × Ω`, a density of this kind is a
predictable process bounded by `1`; such densities represent a process of finite variation as an
integral with respect to an increasing process.

## Main results

* `TauCeti.HasRNPWith.exists_withDensityᵥ_eq_of_forall_eNorm_le`: a vector measure of finite
  variation with `‖ν s‖ₑ ≤ C * μ s` has a strongly measurable density bounded by `C`, if `X` has the
  Radon–Nikodým property with respect to `μ`.
* `TauCeti.HasRNP.exists_withDensityᵥ_eq_of_forall_eNorm_le`: if `X` has the Radon–Nikodým property,
  a vector measure dominated by a finite measure has a strongly measurable density bounded by `1`.

## References

* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American Mathematical
  Society, 1977, Chapter III.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §15.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {S X : Type*} [MeasurableSpace S] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Let `X` have the Radon–Nikodým property with respect to `μ`. A vector measure `ν` of finite
variation with `‖ν s‖ₑ ≤ C * μ s` for every measurable `s` has a strongly measurable density with
respect to `μ` whose norm is at most `C` everywhere. The measure `μ` is arbitrary. -/
theorem HasRNPWith.exists_withDensityᵥ_eq_of_forall_eNorm_le {μ : Measure S}
    (hX : HasRNPWith X μ) (ν : VectorMeasure S X) [IsFiniteMeasure ν.variation] {C : ℝ≥0}
    (hν : ∀ s, MeasurableSet s → ‖ν s‖ₑ ≤ C * μ s) :
    ∃ f : S → X, StronglyMeasurable f ∧ (∀ x, ‖f x‖ ≤ C) ∧ μ.withDensityᵥ f = ν := by
  have hle : ν.variation ≤ (C : ℝ≥0∞) • μ := VectorMeasure.variation_le_of_forall_eNorm_le hν
  have hac : ν.variation ≪ μ :=
    (Measure.absolutelyContinuous_of_le hle).trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
  by_cases hc : CompleteSpace X
  swap
  · exact ⟨0, stronglyMeasurable_zero, by simp, by
      rw [hX.eq_zero_of_not_completeSpace hc ν hac, withDensityᵥ_zero]⟩
  obtain ⟨g, hg, rfl⟩ := hX.exists_density ν hac
  -- The bound on the variation bounds the density almost everywhere; replace it by `0` elsewhere.
  have hgC : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ C := (Measure.variation_withDensityᵥ_le_smul_iff hg).1 hle
  let g' : S → X := hg.aestronglyMeasurable.mk g
  have hg' : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hgg' : g =ᵐ[μ] g' := hg.aestronglyMeasurable.ae_eq_mk
  refine ⟨{x | ‖g' x‖ ≤ C}.indicator g',
    hg'.indicator (hg'.norm.measurable measurableSet_Iic), fun x => ?_, ?_⟩
  · by_cases hx : ‖g' x‖ ≤ C <;> simp [hx]
  · refine WithDensityᵥEq.congr_ae ?_
    filter_upwards [hgg', hgC] with x hx hxC
    have hx' : ‖g' x‖ ≤ C := by
      rw [← hx]
      exact_mod_cast hxC
    simp [hx', hx]

/-- **Densities of dominated vector measures.** Let `X` have the Radon–Nikodým property. A vector
measure `ν` with `‖ν s‖ₑ ≤ μ s` for every measurable `s`, where `μ` is a finite measure on an
arbitrary measurable space, has a strongly measurable density with respect to `μ` whose norm is at
most `1` everywhere. -/
theorem HasRNP.exists_withDensityᵥ_eq_of_forall_eNorm_le (hX : HasRNP X) (μ : Measure S)
    [IsFiniteMeasure μ] (ν : VectorMeasure S X) (hν : ∀ s, MeasurableSet s → ‖ν s‖ₑ ≤ μ s) :
    ∃ f : S → X, StronglyMeasurable f ∧ (∀ x, ‖f x‖ ≤ 1) ∧ μ.withDensityᵥ f = ν := by
  have : IsFiniteMeasure ν.variation :=
    isFiniteMeasure_of_le μ (VectorMeasure.variation_le_of_forall_eNorm_le hν)
  simpa using (hX.hasRNPWith μ).exists_withDensityᵥ_eq_of_forall_eNorm_le ν (C := 1) (by simpa)

end TauCeti
