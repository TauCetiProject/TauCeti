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
to `μ.withDensity f`, where the zeros and the infinities of `f` matter. The criterion for
`μ ≪ μ.withDensity f` is `MeasureTheory.absolutelyContinuous_self_withDensity_iff`.

* `MeasureTheory.Measure.restrict_add_withDensity_withDensity_inv` and
  `MeasureTheory.Measure.restrict_mutuallySingular_withDensity`: if `f` is almost everywhere finite,
  `μ` is the sum of its restriction to `{f = 0}`, which is singular with respect to
  `μ.withDensity f`, and of the measure with density `f⁻¹` with respect to `μ.withDensity f`.
* `MeasureTheory.Measure.singularPart_self_withDensity`: if `f` is almost everywhere finite, the
  singular part of `μ` with respect to `μ.withDensity f` is the restriction of `μ` to `{f = 0}`.
* `MeasureTheory.Measure.rnDeriv_self_withDensity`: if `μ.withDensity f` is σ-finite, the density of
  `μ` with respect to `μ.withDensity f` is `f⁻¹`, almost everywhere for `μ.withDensity f`.
* `MeasureTheory.Measure.singularPart_self_withDensity_inv`: if `f` is almost everywhere nonzero,
  the singular part of `μ` with respect to `μ.withDensity f⁻¹` is the restriction of `μ` to
  `{f = ∞}`.
* `MeasureTheory.Measure.rnDeriv_self_withDensity_inv`: if `μ.withDensity f⁻¹` is σ-finite, the
  density of `μ` with respect to it is `f`, almost everywhere for `μ.withDensity f⁻¹`. If `f` is
  `μ`-almost everywhere finite, this holds `μ`-almost everywhere
  (`MeasureTheory.Measure.rnDeriv_self_withDensity_inv_of_ae_ne_top`).
* `MeasureTheory.Measure.withDensity_inv_rnDeriv`: if `μ` is σ-finite, has a Lebesgue decomposition
  with respect to `ν` and satisfies `μ ≪ ν`, weighting `μ` by the inverse of its density with
  respect to `ν` restricts `ν` to the set where this density is nonzero.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {f : α → ℝ≥0∞}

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

/-- If `μ.withDensity f` is σ-finite, the density of `μ` with respect to it is `f⁻¹`, almost
everywhere for `μ.withDensity f`. -/
theorem rnDeriv_self_withDensity (hf : AEMeasurable f μ) [SigmaFinite (μ.withDensity f)] :
    μ.rnDeriv (μ.withDensity f) =ᵐ[μ.withDensity f] f⁻¹ :=
  (eq_rnDeriv₀ (hf.inv.mono_ac (withDensity_absolutelyContinuous _ _))
    (restrict_mutuallySingular_withDensity hf)
    (restrict_add_withDensity_withDensity_inv hf
      (ae_ne_top_of_sigmaFinite_withDensity hf)).symm).symm

/-- If `f` is almost everywhere nonzero, the singular part of `μ` with respect to the measure with
density `f⁻¹` is the restriction of `μ` to the set where `f` is infinite. -/
theorem singularPart_self_withDensity_inv (hf : AEMeasurable f μ) (hf_zero : ∀ᵐ x ∂μ, f x ≠ 0) :
    μ.singularPart (μ.withDensity fun x ↦ (f x)⁻¹) = μ.restrict {x | f x = ∞} := by
  simpa using singularPart_self_withDensity hf.fun_inv (by simpa using hf_zero)

/-- If the measure with density `f⁻¹` with respect to `μ` is σ-finite, the density of `μ` with
respect to it is `f`, almost everywhere for this measure. The function `f` may be infinite on a set
of positive measure for `μ`. -/
theorem rnDeriv_self_withDensity_inv (hf : AEMeasurable f μ)
    [SigmaFinite (μ.withDensity fun x ↦ (f x)⁻¹)] :
    μ.rnDeriv (μ.withDensity fun x ↦ (f x)⁻¹) =ᵐ[μ.withDensity fun x ↦ (f x)⁻¹] f := by
  filter_upwards [rnDeriv_self_withDensity hf.fun_inv] with x hx
  simpa using hx

/-- If the measure with density `f⁻¹` with respect to `μ` is σ-finite and `f` is `μ`-almost
everywhere finite, the density of `μ` with respect to this measure is `f`, `μ`-almost everywhere. -/
theorem rnDeriv_self_withDensity_inv_of_ae_ne_top (hf : AEMeasurable f μ)
    [SigmaFinite (μ.withDensity fun x ↦ (f x)⁻¹)] (hf_top : ∀ᵐ x ∂μ, f x ≠ ∞) :
    μ.rnDeriv (μ.withDensity fun x ↦ (f x)⁻¹) =ᵐ[μ] f :=
  ((absolutelyContinuous_self_withDensity_inv_iff hf).2 hf_top).ae_eq
    (rnDeriv_self_withDensity_inv hf)

/-- If `μ` is σ-finite, has a Lebesgue decomposition with respect to `ν` and satisfies `μ ≪ ν`,
weighting `μ` by the inverse of its density with respect to `ν` restricts `ν` to the set where this
density is nonzero. -/
theorem withDensity_inv_rnDeriv [SigmaFinite μ] [μ.HaveLebesgueDecomposition ν] (h : μ ≪ ν) :
    μ.withDensity (μ.rnDeriv ν)⁻¹ = ν.restrict {x | μ.rnDeriv ν x ≠ 0} := by
  have := withDensity_withDensity_inv_of_ae_ne_top (measurable_rnDeriv μ ν).aemeasurable
    (rnDeriv_ne_top μ ν)
  rwa [withDensity_rnDeriv_eq μ ν h] at this

end Measure

end MeasureTheory
