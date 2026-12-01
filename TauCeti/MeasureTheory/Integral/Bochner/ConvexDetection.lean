/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Integral.WeakIntegralConvex

/-!
# Detecting convex constraints by set averages

An integrable function takes values almost everywhere in a closed convex set if all of its
averages over measurable sets of finite positive measure belong to that set. For a semifinite
measure this holds for every closed convex set. For arbitrary measures the set must contain
zero: an integrable function vanishes outside a sigma-finite support, but averages cannot
detect values on a purely infinite part of the measure.

The semifinite statement is the special case of the convex detection theorem for weak set
averages, `TauCeti.ae_mem_of_weak_set_averages` in
`TauCeti.MeasureTheory.Integral.WeakIntegralConvex`: a Bochner set average is a weak set average.
Localization to a sigma-finite support supplies the statement for arbitrary measures.

## References

* Hytönen, van Neerven, Veraar and Weis, *Analysis in Banach Spaces*, Volume I,
  Propositions 1.2.13–1.2.14.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure α} {f : α → E} {C : Set E}

/-- On a semifinite measure space, averages on all measurable sets of finite positive measure
detect membership in a closed convex set. Semifiniteness is stated explicitly as the existence
of a measurable subset of finite positive measure in every measurable nonnull set. -/
theorem ae_mem_of_set_averages
    (hμ : ∀ s, MeasurableSet s → μ s ≠ 0 →
      ∃ t ⊆ s, MeasurableSet t ∧ μ t ≠ 0 ∧ μ t < ∞)
    (hf : Integrable f μ) (hC : Convex ℝ C) (hCc : IsClosed C)
    (hav : ∀ s, MeasurableSet s → μ s ≠ 0 → μ s < ∞ → (⨍ x in s, f x ∂μ) ∈ C) :
    ∀ᵐ x ∂μ, f x ∈ C :=
  ae_mem_of_weak_set_averages (𝕜 := ℝ) hμ hf.aestronglyMeasurable
    (fun ℓ ↦ ℓ.integrable_comp hf) hC hCc fun s hs h0 hfin ↦
      ⟨_, hav s hs h0 hfin, fun ℓ ↦ by
        rw [setAverage_eq, setAverage_eq, map_smul, ℓ.integral_comp_comm hf.integrableOn]⟩

private theorem ae_mem_of_set_averages_restrict
    (hf : Integrable f μ) (hC : Convex ℝ C) (hCc : IsClosed C)
    (hav : ∀ s, MeasurableSet s → μ s ≠ 0 → μ s < ∞ → (⨍ x in s, f x ∂μ) ∈ C)
    {t : Set α} (ht : MeasurableSet t) (hfin : μ t < ∞) :
    ∀ᵐ x ∂μ.restrict t, f x ∈ C := by
  have : IsFiniteMeasure (μ.restrict t) := ⟨by simpa using hfin⟩
  refine ae_mem_of_set_averages (fun s hs h0 ↦ ⟨s, subset_rfl, hs, h0, measure_lt_top _ _⟩)
    hf.integrableOn hC hCc fun s hs hzero hsfin ↦ ?_
  rw [Measure.restrict_apply hs] at hzero hsfin
  rw [Measure.restrict_restrict hs]
  exact hav (s ∩ t) (hs.inter ht) hzero hsfin

/-- For an arbitrary measure, set averages detect a closed convex constraint containing zero.
The zero condition handles the complement of the integrable function's sigma-finite support. -/
theorem ae_mem_of_set_averages_of_zero_mem
    (hf : Integrable f μ) (hC : Convex ℝ C) (hCc : IsClosed C) (hzero : (0 : E) ∈ C)
    (hav : ∀ s, MeasurableSet s → μ s ≠ 0 → μ s < ∞ → (⨍ x in s, f x ∂μ) ∈ C) :
    ∀ᵐ x ∂μ, f x ∈ C := by
  let hfm := hf.aefinStronglyMeasurable
  have : SigmaFinite (μ.restrict hfm.sigmaFiniteSet) := hfm.sigmaFinite_restrict
  refine ae_of_ae_restrict_of_ae_restrict_compl hfm.sigmaFiniteSet ?_ ?_
  · refine ae_of_forall_measure_lt_top_ae_restrict _ fun s hs hsfin ↦ ?_
    rw [Measure.restrict_apply hs] at hsfin
    rw [Measure.restrict_restrict hs]
    exact ae_mem_of_set_averages_restrict hf hC hCc hav (hs.inter hfm.measurableSet) hsfin
  · filter_upwards [hfm.ae_eq_zero_compl] with x hx
    simpa only [hx, Pi.zero_apply] using hzero

end TauCeti

/-- If all finite-measure set integrals of an integrable function belong to a closed submodule,
then its values belong to that submodule almost everywhere, for an arbitrary measure. -/
theorem Submodule.ae_mem_of_setIntegral_mem
    {𝕜 α E : Type*} [RCLike 𝕜] [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (S : Submodule 𝕜 E) (hS : IsClosed (S : Set E))
    {μ : Measure α} {f : α → E} (hf : Integrable f μ)
    (hint : ∀ s, MeasurableSet s → μ s < ∞ → (∫ x in s, f x ∂μ) ∈ S) :
    ∀ᵐ x ∂μ, f x ∈ S := by
  refine TauCeti.ae_mem_of_set_averages_of_zero_mem hf (S.restrictScalars ℝ).convex hS
    S.zero_mem
    fun s hs _ hfin ↦ ?_
  rw [setAverage_eq]
  exact (S.restrictScalars ℝ).smul_mem _ (hint s hs hfin)
