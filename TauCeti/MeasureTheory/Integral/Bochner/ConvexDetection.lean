/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Integral.WeakIntegralConvex

/-!
# Detecting convex constraints by set averages

An integrable function takes values almost everywhere in a closed convex set if all of its
averages over measurable sets of finite positive measure belong to that set. For a semifinite
measure this holds for every closed convex set. For arbitrary measures the set must contain
zero: an integrable function vanishes outside a sigma-finite support, but averages cannot
detect values on a purely infinite part of the measure.

Both statements are special cases of the convex detection theorems for weak set averages,
`TauCeti.ae_mem_of_weak_set_averages` and `TauCeti.ae_mem_of_weak_set_averages_of_zero_mem` in
`TauCeti.MeasureTheory.Integral.WeakIntegralConvex`: a Bochner set average is a weak set average.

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

/-- For an arbitrary measure, set averages detect a closed convex constraint containing zero.
The zero condition handles the complement of the integrable function's sigma-finite support. -/
theorem ae_mem_of_set_averages_of_zero_mem
    (hf : Integrable f μ) (hC : Convex ℝ C) (hCc : IsClosed C) (hzero : (0 : E) ∈ C)
    (hav : ∀ s, MeasurableSet s → μ s ≠ 0 → μ s < ∞ → (⨍ x in s, f x ∂μ) ∈ C) :
    ∀ᵐ x ∂μ, f x ∈ C :=
  ae_mem_of_weak_set_averages_of_zero_mem (𝕜 := ℝ) hf.aestronglyMeasurable
    (fun ℓ ↦ ℓ.integrable_comp hf) hC hCc hzero fun s hs h0 hfin ↦
      ⟨_, hav s hs h0 hfin, fun ℓ ↦ by
        rw [setAverage_eq, setAverage_eq, map_smul, ℓ.integral_comp_comm hf.integrableOn]⟩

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
