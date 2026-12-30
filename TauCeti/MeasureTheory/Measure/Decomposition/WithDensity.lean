/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Lebesgue decomposition of a measure with respect to one of its weighted measures

Let `f` be an almost everywhere measurable density with values in `[0, ∞]`. The weighted measure
`μ.withDensity f` is absolutely continuous with respect to `μ`. This file describes `μ` with respect
to `μ.withDensity f`, where the zeros and the infinities of `f` matter.

* `MeasureTheory.withDensity_withDensity_inv`: weighting by `f` and then by `f⁻¹` restricts `μ` to
  the set where `f` is neither `0` nor `∞`. This contains Mathlib's
  `MeasureTheory.withDensity_inv_same₀`, for which `f` is almost everywhere in `(0, ∞)`.
* `MeasureTheory.absolutelyContinuous_withDensity_self_iff`: `μ ≪ μ.withDensity f` if and only if
  `f` is almost everywhere nonzero. For the density `f⁻¹` the condition is that `f` is almost
  everywhere finite (`MeasureTheory.absolutelyContinuous_withDensity_inv_self_iff`).
* `MeasureTheory.Measure.restrict_add_withDensity_withDensity_inv` and
  `MeasureTheory.Measure.restrict_mutuallySingular_withDensity`: if `f` is almost everywhere finite,
  `μ` is the sum of its restriction to `{f = 0}`, which is singular with respect to
  `μ.withDensity f`, and of the measure with density `f⁻¹` with respect to `μ.withDensity f`.
* `MeasureTheory.Measure.singularPart_self_withDensity`: if `f` is almost everywhere finite, the
  singular part of `μ` with respect to `μ.withDensity f` is the restriction of `μ` to `{f = 0}`.
* `MeasureTheory.Measure.rnDeriv_self_withDensity`: if `μ.withDensity f` is σ-finite, the density of
  `μ` with respect to `μ.withDensity f` is `f⁻¹`.
* `MeasureTheory.Measure.withDensity_inv_rnDeriv`: if `μ ≪ ν`, weighting `μ` by the inverse of its
  density with respect to `ν` restricts `ν` to the set where this density is nonzero.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {f : α → ℝ≥0∞}

/-- Weighting a measure by `f` and then by `f⁻¹` restricts it to the set where `f` is neither `0`
nor `∞`. -/
theorem withDensity_withDensity_inv (hf : AEMeasurable f μ) :
    (μ.withDensity f).withDensity f⁻¹ = μ.restrict {x | f x ≠ 0 ∧ f x ≠ ∞} := by
  have hs : NullMeasurableSet {x | f x ≠ 0 ∧ f x ≠ ∞} μ :=
    hf.nullMeasurable ((measurableSet_singleton 0).compl.inter (measurableSet_singleton ∞).compl)
  rw [← withDensity_mul₀ hf hf.inv, ← withDensity_one (μ := μ.restrict _),
    ← withDensity_indicator₀ hs]
  congr with x
  by_cases h0 : f x = 0
  · simp [h0]
  by_cases htop : f x = ∞ <;> simp [h0, htop, ENNReal.mul_inv_cancel]

/-- If `f` is almost everywhere finite, weighting a measure by `f` and then by `f⁻¹` restricts it to
the set where `f` is nonzero. -/
theorem withDensity_withDensity_inv_of_ae_ne_top (hf : AEMeasurable f μ)
    (hf_top : ∀ᵐ x ∂μ, f x ≠ ∞) :
    (μ.withDensity f).withDensity f⁻¹ = μ.restrict {x | f x ≠ 0} := by
  rw [withDensity_withDensity_inv hf]
  refine Measure.restrict_congr_set ?_
  filter_upwards [hf_top] with x hx
  exact and_iff_left hx

/-- A measure is absolutely continuous with respect to its weighted measure by `f` if and only if
`f` is almost everywhere nonzero. -/
theorem absolutelyContinuous_withDensity_self_iff (hf : AEMeasurable f μ) :
    μ ≪ μ.withDensity f ↔ ∀ᵐ x ∂μ, f x ≠ 0 := by
  refine ⟨fun h ↦ h.ae_le ?_, withDensity_absolutelyContinuous' hf⟩
  exact (ae_withDensity_iff' hf).2 (ae_of_all _ fun _ ↦ id)

/-- A measure is absolutely continuous with respect to its weighted measure by `f⁻¹` if and only if
`f` is almost everywhere finite. -/
theorem absolutelyContinuous_withDensity_inv_self_iff (hf : AEMeasurable f μ) :
    μ ≪ μ.withDensity (fun x ↦ (f x)⁻¹) ↔ ∀ᵐ x ∂μ, f x ≠ ∞ := by
  simpa using absolutelyContinuous_withDensity_self_iff hf.fun_inv

/-- If a weighted measure is σ-finite, its density is almost everywhere finite. -/
theorem ae_ne_top_of_sigmaFinite_withDensity (hf : AEMeasurable f μ)
    [SigmaFinite (μ.withDensity f)] : ∀ᵐ x ∂μ, f x ≠ ∞ :=
  ae_of_forall_lintegral_ne_top_ae_restrict fun _ _ hs ↦
    (ae_lt_top' hf.restrict hs).mono fun _ hx ↦ hx.ne

namespace Measure

/-- If `f` is almost everywhere finite, `μ` is the sum of its restriction to the zeros of `f` and of
the measure with density `f⁻¹` with respect to `μ.withDensity f`. The first term is singular with
respect to `μ.withDensity f` (`MeasureTheory.Measure.restrict_mutuallySingular_withDensity`). -/
theorem restrict_add_withDensity_withDensity_inv (hf : AEMeasurable f μ)
    (hf_top : ∀ᵐ x ∂μ, f x ≠ ∞) :
    μ.restrict {x | f x = 0} + (μ.withDensity f).withDensity f⁻¹ = μ := by
  rw [withDensity_withDensity_inv_of_ae_ne_top hf hf_top]
  exact restrict_add_restrict_compl₀ (hf.nullMeasurable (measurableSet_singleton 0))

/-- The restriction of `μ` to the zeros of `f` is singular with respect to `μ.withDensity f`. -/
theorem restrict_mutuallySingular_withDensity (hf : AEMeasurable f μ) :
    μ.restrict {x | f x = 0} ⟂ₘ μ.withDensity f := by
  refine .mk (s := {x | f x ≠ 0}) (t := {x | f x = 0}) ?_ ?_ fun x _ ↦ em' (f x = 0)
  · rw [restrict_apply₀' (nullMeasurableSet_eq_fun hf aemeasurable_const)]
    exact measure_mono_null (fun x hx ↦ hx.1 hx.2) measure_empty
  · rw [withDensity_apply_eq_zero' hf]
    exact measure_mono_null (fun x hx ↦ hx.1 hx.2) measure_empty

/-- If `f` is almost everywhere finite, the singular part of `μ` with respect to `μ.withDensity f`
is the restriction of `μ` to the zeros of `f`. -/
theorem singularPart_self_withDensity (hf : AEMeasurable f μ) (hf_top : ∀ᵐ x ∂μ, f x ≠ ∞) :
    μ.singularPart (μ.withDensity f) = μ.restrict {x | f x = 0} := by
  refine (eq_singularPart hf.measurable_mk.inv (restrict_mutuallySingular_withDensity hf) ?_).symm
  rw [withDensity_congr_ae (g := f⁻¹), restrict_add_withDensity_withDensity_inv hf hf_top]
  filter_upwards [(withDensity_absolutelyContinuous μ f).ae_le hf.ae_eq_mk] with x hx
  simp [hx]

/-- If `μ.withDensity f` is σ-finite, the density of `μ` with respect to it is `f⁻¹`. -/
theorem rnDeriv_self_withDensity (hf : AEMeasurable f μ) [SigmaFinite (μ.withDensity f)] :
    μ.rnDeriv (μ.withDensity f) =ᵐ[μ.withDensity f] f⁻¹ :=
  (eq_rnDeriv₀ (hf.inv.mono_ac (withDensity_absolutelyContinuous _ _))
    (restrict_mutuallySingular_withDensity hf)
    (restrict_add_withDensity_withDensity_inv hf
      (ae_ne_top_of_sigmaFinite_withDensity hf)).symm).symm

/-- If `μ ≪ ν`, weighting `μ` by the inverse of its density with respect to `ν` restricts `ν` to the
set where this density is nonzero. -/
theorem withDensity_inv_rnDeriv [SigmaFinite μ] [μ.HaveLebesgueDecomposition ν] (h : μ ≪ ν) :
    μ.withDensity (μ.rnDeriv ν)⁻¹ = ν.restrict {x | μ.rnDeriv ν x ≠ 0} := by
  have := withDensity_withDensity_inv_of_ae_ne_top (measurable_rnDeriv μ ν).aemeasurable
    (rnDeriv_ne_top μ ν)
  rwa [withDensity_rnDeriv_eq μ ν h] at this

end Measure

end MeasureTheory
