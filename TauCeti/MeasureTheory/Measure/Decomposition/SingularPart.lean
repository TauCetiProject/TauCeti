/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# The singular part and densities

Let `μ` and `ν` be dominated by a measure `ξ`, such that `μ` has a Lebesgue decomposition with
respect to `ν` and `ν` has one with respect to `ξ` (for instance when all three are σ-finite). Then
the singular part of `μ` with respect to `ν` is the restriction of `μ` to the set where the density
of `ν` with respect to `ξ` vanishes
(`MeasureTheory.Measure.singularPart_eq_restrict_setOf_rnDeriv_eq_zero`).

## Densities that the singular part does not see

When `μ` has a Lebesgue decomposition with respect to `ν`, the masses of the absolutely continuous
part and of the singular part add up to the mass of `μ`
(`MeasureTheory.Measure.lintegral_rnDeriv_add_singularPart_univ`). The other results are about
integrals to which the singular part does not contribute.

Let `g` be a density with `μ.withDensity g ≪ ν`: every `ν`-null set is `g μ`-null. The
singular part `μ.singularPart ν` lives on a `ν`-null set, so it carries no `g`-mass either
(`MeasureTheory.Measure.withDensity_singularPart_eq_zero`).

The rest of this paragraph assumes that `μ` has a Lebesgue decomposition with respect to `ν`
(`μ.HaveLebesgueDecomposition ν`, for instance when both are σ-finite); without one, Mathlib's
`μ.rnDeriv ν` and `μ.singularPart ν` are both `0`. For an almost everywhere measurable `g` the
condition is then characterized: `μ.withDensity g ≪ ν` exactly when `g` vanishes almost
everywhere for the singular part
(`MeasureTheory.Measure.withDensity_absolutelyContinuous_iff_ae_singularPart_eq_zero`), so the
condition passes from `g` to any density vanishing wherever `g` does. In the Lebesgue decomposition
`ν.withDensity (μ.rnDeriv ν) + μ.singularPart ν = μ`, only the absolutely continuous part then
contributes to integrals of `g`, and
`∫⁻ x, μ.rnDeriv ν x * g x ∂ν = ∫⁻ x, g x ∂μ`
(`MeasureTheory.lintegral_rnDeriv_mul_of_withDensity_absolutelyContinuous`). This
generalises `MeasureTheory.lintegral_rnDeriv_mul`, which asks `μ ≪ ν`, to the weaker condition
that every `ν`-null set is `g μ`-null.

For a function `f` with values in a normed space, the condition on `‖f‖ₑ` makes `f` vanish almost
everywhere for the singular part
(`MeasureTheory.Measure.ae_singularPart_eq_zero_of_withDensity_eNorm`), so `f` is integrable
against it (`MeasureTheory.integrable_singularPart_of_withDensity_eNorm`) with integral `0`
(`MeasureTheory.integral_singularPart_eq_zero`).

This is the form of the support condition of importance sampling: a proposal `ν` may miss part of
the target `μ`, as long as the integrand vanishes there.

The file also records that the singular part of an s-finite measure is s-finite
(`MeasureTheory.Measure.singularPart.instSFinite`), and that the singular part of `μ` with respect
to `ν` is the restriction of `μ` to a measurable `ν`-null set
(`MeasureTheory.Measure.exists_singularPart_eq_restrict`).

## Provenance

`MeasureTheory.Measure.singularPart_eq_restrict_setOf_rnDeriv_eq_zero` is adapted from Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/ForMathlib/MeasureTheory/Measure/Decomposition/RadonNikodym.lean` by Rémy Degenne and
Lorenzo Luccioli, declaration `singularPart_eq_restrict_rnDeriv_add_eq_zero`, stated there for
`ξ = μ + ν`. That file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds).
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {g : α → ℝ≥0∞}

namespace Measure

/-- When `μ` has a Lebesgue decomposition with respect to `ν`, the masses of its absolutely
continuous part and of its singular part add up to the mass of `μ`. -/
theorem lintegral_rnDeriv_add_singularPart_univ (μ ν : Measure α)
    [μ.HaveLebesgueDecomposition ν] :
    ∫⁻ x, μ.rnDeriv ν x ∂ν + μ.singularPart ν Set.univ = μ Set.univ := by
  conv_rhs => rw [← rnDeriv_add_singularPart μ ν]
  simp

/-- The singular part of an s-finite measure is s-finite. -/
instance singularPart.instSFinite [SFinite μ] : SFinite (μ.singularPart ν) :=
  sfinite_of_absolutelyContinuous (singularPart_le μ ν).absolutelyContinuous

/-- The singular part of `μ` with respect to `ν` is the restriction of `μ` to a measurable `ν`-null
set. -/
theorem exists_singularPart_eq_restrict (μ ν : Measure α) :
    ∃ s, MeasurableSet s ∧ ν s = 0 ∧ μ.singularPart ν = μ.restrict s := by
  by_cases h : μ.HaveLebesgueDecomposition ν
  · have hs := (mutuallySingular_singularPart μ ν).symm
    exact ⟨hs.nullSet, hs.measurableSet_nullSet, hs.measure_nullSet,
      singularPart_eq_restrict hs.measure_compl_nullSet hs.measure_nullSet⟩
  · exact ⟨∅, .empty, measure_empty, by
      rw [singularPart_of_not_haveLebesgueDecomposition h, restrict_empty]⟩

/-- If `μ` and `ν` are dominated by `ξ`, `μ` has a Lebesgue decomposition with respect to `ν` and
`ν` has one with respect to `ξ` (for instance when all three are σ-finite), the singular part of `μ`
with respect to `ν` is the restriction of `μ` to the set where the density of `ν` with respect to
`ξ` vanishes. -/
theorem singularPart_eq_restrict_setOf_rnDeriv_eq_zero {ξ : Measure α}
    [μ.HaveLebesgueDecomposition ν] [ν.HaveLebesgueDecomposition ξ] (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    μ.singularPart ν = μ.restrict {x | ν.rnDeriv ξ x = 0} := by
  have hN : MeasurableSet {x | ν.rnDeriv ξ x = 0} :=
    measurable_rnDeriv ν ξ (measurableSet_singleton 0)
  have hνN : ν {x | ν.rnDeriv ξ x = 0} = 0 :=
    measure_eq_zero_iff_ae_notMem.2 ((rnDeriv_pos hν).mono fun _ hx ↦ hx.ne')
  refine singularPart_eq_restrict ?_ hνN
  -- outside of this set, `μ` is absolutely continuous with respect to `ν`
  have hac : μ.restrict {x | ν.rnDeriv ξ x = 0}ᶜ ≪ ν :=
    (absolutelyContinuous_iff_ae_rnDeriv_ne_zero (absolutelyContinuous_restrict.trans hμ) hν).2
      (ae_restrict_mem hN.compl)
  rw [← restrict_apply_univ, ← singularPart_restrict μ ν hN.compl, singularPart_eq_zero_of_ac hac]
  simp

/-- If `μ.withDensity g ≪ ν`, the singular part of `μ` with respect to `ν` carries no `g`-mass. -/
theorem withDensity_singularPart_eq_zero (h : μ.withDensity g ≪ ν) :
    (μ.singularPart ν).withDensity g = 0 := by
  refine eq_zero_of_absolutelyContinuous_of_mutuallySingular ?_
    (mutuallySingular_singularPart μ ν).withDensity
  refine AbsolutelyContinuous.trans (AbsolutelyContinuous.mk fun s hs hμs ↦ ?_) h
  rw [withDensity_apply _ hs] at hμs ⊢
  exact nonpos_iff_eq_zero.1
    ((lintegral_mono' (restrict_mono le_rfl (singularPart_le μ ν)) le_rfl).trans hμs.le)

/-- If `μ.withDensity g ≪ ν`, the integral of `g` against the singular part of `μ` with respect to
`ν` vanishes. -/
theorem lintegral_singularPart_eq_zero (h : μ.withDensity g ≪ ν) :
    ∫⁻ x, g x ∂μ.singularPart ν = 0 := by
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    withDensity_singularPart_eq_zero h, FunLike.coe_zero, Pi.zero_apply]

/-- If `μ.withDensity g ≪ ν` for an almost everywhere measurable `g`, then `g` vanishes almost
everywhere for the singular part of `μ` with respect to `ν`. -/
theorem ae_singularPart_eq_zero (hg : AEMeasurable g μ) (h : μ.withDensity g ≪ ν) :
    g =ᵐ[μ.singularPart ν] 0 :=
  (lintegral_eq_zero_iff' (hg.mono_measure (singularPart_le μ ν))).1
    (lintegral_singularPart_eq_zero h)

/-- When `μ` has a Lebesgue decomposition with respect to `ν`, for an almost everywhere measurable
`g`, the measure `μ.withDensity g` is absolutely continuous with respect to `ν` exactly when `g`
vanishes almost everywhere for the singular part of `μ` with respect to `ν`. -/
theorem withDensity_absolutelyContinuous_iff_ae_singularPart_eq_zero
    [μ.HaveLebesgueDecomposition ν] (hg : AEMeasurable g μ) :
    μ.withDensity g ≪ ν ↔ g =ᵐ[μ.singularPart ν] 0 := by
  refine ⟨ae_singularPart_eq_zero hg, fun h ↦ ?_⟩
  have hμ : μ.withDensity g = (ν.withDensity (μ.rnDeriv ν)).withDensity g := by
    conv_lhs => rw [← rnDeriv_add_singularPart μ ν]
    rw [withDensity_add_measure, withDensity_congr_ae h, withDensity_zero, add_zero]
  rw [hμ]
  exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)

/-- If every `ν`-null set is `‖f‖ μ`-null, then `f` vanishes almost everywhere for the singular part
of `μ` with respect to `ν`. -/
theorem ae_singularPart_eq_zero_of_withDensity_eNorm {E : Type*} [NormedAddCommGroup E]
    {f : α → E} (hf : AEStronglyMeasurable f (μ.singularPart ν))
    (h : μ.withDensity (‖f ·‖ₑ) ≪ ν) : f =ᵐ[μ.singularPart ν] 0 := by
  filter_upwards [(lintegral_eq_zero_iff' hf.eNorm).1 (lintegral_singularPart_eq_zero h)]
    with x hx
  simpa using hx

end Measure

open Measure

/-- If `μ` has a Lebesgue decomposition with respect to `ν` and every `ν`-null set is `g μ`-null,
for an almost everywhere measurable `g`, then integrating `g` against `μ` is integrating
`μ.rnDeriv ν * g` against `ν`. For `μ ≪ ν` this is `MeasureTheory.lintegral_rnDeriv_mul`. -/
theorem lintegral_rnDeriv_mul_of_withDensity_absolutelyContinuous [μ.HaveLebesgueDecomposition ν]
    (hg : AEMeasurable g μ) (h : μ.withDensity g ≪ ν) :
    ∫⁻ x, μ.rnDeriv ν x * g x ∂ν = ∫⁻ x, g x ∂μ := by
  conv_rhs => rw [← rnDeriv_add_singularPart μ ν]
  rw [lintegral_add_measure, lintegral_singularPart_eq_zero h, add_zero,
    lintegral_withDensity_eq_lintegral_mul₀' (μ := ν) (measurable_rnDeriv μ ν).aemeasurable
      (hg.mono_measure (withDensity_rnDeriv_le μ ν))]
  simp only [Pi.mul_apply]

/-- If every `ν`-null set is `‖f‖ μ`-null, then `f` is integrable against the singular part of `μ`
with respect to `ν`. -/
theorem integrable_singularPart_of_withDensity_eNorm {E : Type*} [NormedAddCommGroup E]
    {f : α → E} (hf : AEStronglyMeasurable f (μ.singularPart ν))
    (h : μ.withDensity (‖f ·‖ₑ) ≪ ν) : Integrable f (μ.singularPart ν) :=
  (integrable_zero α E _).congr (ae_singularPart_eq_zero_of_withDensity_eNorm hf h).symm

/-- If every `ν`-null set is `‖f‖ μ`-null, the integral of `f` against the singular part
of `μ` with respect to `ν` vanishes. -/
theorem integral_singularPart_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → E} (h : μ.withDensity (‖f ·‖ₑ) ≪ ν) : ∫ x, f x ∂μ.singularPart ν = 0 := by
  by_cases hf : AEStronglyMeasurable f (μ.singularPart ν)
  · exact integral_eq_zero_of_ae (ae_singularPart_eq_zero_of_withDensity_eNorm hf h)
  · exact integral_non_aestronglyMeasurable hf

end MeasureTheory
