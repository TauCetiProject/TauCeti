/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.AE
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Measure.Atlas

/-!
# Null sets of an open subset of a normed space

Let `E` be a finite-dimensional real normed space and `Ω ⊆ E` open, seen as a manifold with the
charts it inherits from `E`. The chartwise almost-everywhere filter `TauCeti.Manifold.ae` of `Ω`
is the filter of any additive Haar measure of `E` restricted to `Ω`
(`TauCeti.Manifold.ae_opens_iff`, and `TauCeti.Manifold.ae_opens_coe_iff` for a property of the
points of `E`).
-/

public section

open MeasureTheory TopologicalSpace
open scoped Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- A property holds almost everywhere on the open submanifold `Ω` of `E` exactly when it holds
almost everywhere on `Ω` for an additive Haar measure of `E`. -/
theorem ae_opens_iff (μ : Measure E) [μ.IsAddHaarMeasure] {P : Ω → Prop} :
    (∀ᶠ x in ae 𝓘(ℝ, E) Ω, P x) ↔ ∀ᵐ y ∂μ.restrict (Ω : Set E), ∀ hy : y ∈ Ω, P ⟨y, hy⟩ := by
  rw [ae_iff_of_isAddHaarMeasure μ, ae_restrict_iff' Ω.isOpen.measurableSet]
  refine ⟨fun h ↦ ?_, fun h x₀ ↦ ?_⟩
  · rcases (Ω : Set E).eq_empty_or_nonempty with hΩ | ⟨x₀, hx₀⟩
    · exact .of_forall fun y hy ↦ absurd hy (hΩ ▸ Set.notMem_empty y)
    filter_upwards [h ⟨x₀, hx₀⟩] with y hy _ hyΩ
    rw [← Opens.extChartAt_opens_model_space_symm_apply (𝕜 := ℝ) ⟨x₀, hx₀⟩ hyΩ]
    exact hy (by rwa [Opens.extChartAt_opens_target])
  · filter_upwards [h] with y hy hyΩ
    rw [Opens.extChartAt_opens_target] at hyΩ
    rw [Opens.extChartAt_opens_model_space_symm_apply x₀ hyΩ]
    exact hy hyΩ hyΩ

/-- A property of the points of `E` holds almost everywhere on the open submanifold `Ω` exactly
when it holds almost everywhere on `Ω` for an additive Haar measure of `E`. -/
theorem ae_opens_coe_iff (μ : Measure E) [μ.IsAddHaarMeasure] {P : E → Prop} :
    (∀ᶠ x : Ω in ae 𝓘(ℝ, E) Ω, P x) ↔ ∀ᵐ y ∂μ.restrict (Ω : Set E), P y := by
  rw [ae_opens_iff μ]
  exact Filter.eventually_congr
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦ ⟨fun h ↦ h hy, fun h _ ↦ h⟩)

end TauCeti.Manifold
