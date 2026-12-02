/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Densities that the singular part does not see

Let `g` be a density with `μ.withDensity g ≪ ν`: every `ν`-null set carries no `g μ`-mass. The
singular part `μ.singularPart ν` lives on a `ν`-null set, so it carries no `g`-mass either
(`MeasureTheory.Measure.withDensity_singularPart_eq_zero`). For an almost everywhere measurable
`g` this characterizes the condition: `μ.withDensity g ≪ ν` exactly when `g` vanishes almost
everywhere for the singular part
(`MeasureTheory.Measure.withDensity_absolutelyContinuous_iff_ae_singularPart_eq_zero`), so the
condition passes from `g` to any density vanishing wherever `g` does. In the Lebesgue decomposition
`ν.withDensity (μ.rnDeriv ν) + μ.singularPart ν = μ`, only the absolutely continuous part then
contributes to integrals of `g`, and
`∫⁻ x, μ.rnDeriv ν x * g x ∂ν = ∫⁻ x, g x ∂μ`
(`MeasureTheory.Measure.lintegral_rnDeriv_mul_of_withDensity_absolutelyContinuous`). This
generalises `MeasureTheory.lintegral_rnDeriv_mul`, which asks `μ ≪ ν`, to the weaker condition
that `ν` charges every set on which `g μ` lives. For a function `f` with values in a normed space,
the condition on `‖f‖ₑ` makes the Bochner integral of `f` against the singular part vanish
(`MeasureTheory.Measure.integral_singularPart_eq_zero`).

This is the form of the support condition of importance sampling: a proposal `ν` may miss part of
the target `μ`, as long as the integrand vanishes there.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {g : α → ℝ≥0∞}

/-- If `μ.withDensity g ≪ ν`, the singular part of `μ` with respect to `ν` carries no `g`-mass. -/
theorem withDensity_singularPart_eq_zero (h : μ.withDensity g ≪ ν) :
    (μ.singularPart ν).withDensity g = 0 := by
  refine eq_zero_of_absolutelyContinuous_of_mutuallySingular ?_
    (mutuallySingular_singularPart μ ν).withDensity
  refine AbsolutelyContinuous.trans (AbsolutelyContinuous.mk fun s hs hμs ↦ ?_) h
  rw [withDensity_apply _ hs] at hμs ⊢
  exact le_antisymm ((lintegral_mono' (restrict_mono le_rfl (singularPart_le μ ν)) le_rfl).trans
    hμs.le) bot_le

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

/-- For an almost everywhere measurable `g`, the measure `μ.withDensity g` is absolutely continuous
with respect to `ν` exactly when `g` vanishes almost everywhere for the singular part of `μ` with
respect to `ν`. -/
theorem withDensity_absolutelyContinuous_iff_ae_singularPart_eq_zero
    [μ.HaveLebesgueDecomposition ν] (hg : AEMeasurable g μ) :
    μ.withDensity g ≪ ν ↔ g =ᵐ[μ.singularPart ν] 0 := by
  refine ⟨ae_singularPart_eq_zero hg, fun h ↦ ?_⟩
  have hμ : μ.withDensity g = (ν.withDensity (μ.rnDeriv ν)).withDensity g := by
    conv_lhs => rw [← rnDeriv_add_singularPart μ ν]
    rw [withDensity_add_measure, withDensity_congr_ae h, withDensity_zero, add_zero]
  rw [hμ]
  exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)

/-- If `ν` charges every set on which `g μ` lives, then integrating `g` against `μ` is integrating
`μ.rnDeriv ν * g` against `ν`. For `μ ≪ ν` this is `MeasureTheory.lintegral_rnDeriv_mul`. -/
theorem lintegral_rnDeriv_mul_of_withDensity_absolutelyContinuous [μ.HaveLebesgueDecomposition ν]
    (hg : AEMeasurable g μ) (h : μ.withDensity g ≪ ν) :
    ∫⁻ x, μ.rnDeriv ν x * g x ∂ν = ∫⁻ x, g x ∂μ := by
  conv_rhs => rw [← rnDeriv_add_singularPart μ ν]
  rw [lintegral_add_measure, lintegral_singularPart_eq_zero h, add_zero,
    lintegral_withDensity_eq_lintegral_mul₀' (μ := ν) (measurable_rnDeriv μ ν).aemeasurable
      (hg.mono_measure (withDensity_rnDeriv_le μ ν))]
  rfl

/-- If `ν` charges every set on which `‖f‖ μ` lives, the integral of `f` against the singular part
of `μ` with respect to `ν` vanishes. -/
theorem integral_singularPart_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → E} (h : μ.withDensity (‖f ·‖ₑ) ≪ ν) : ∫ x, f x ∂μ.singularPart ν = 0 := by
  by_cases hf : AEStronglyMeasurable f (μ.singularPart ν)
  · refine integral_eq_zero_of_ae ?_
    have hzero := (lintegral_eq_zero_iff' hf.eNorm).1 (lintegral_singularPart_eq_zero h)
    filter_upwards [hzero] with x hx
    simpa using hx
  · exact integral_non_aestronglyMeasurable hf

end MeasureTheory.Measure
