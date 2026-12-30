/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Bochner integrals over finitely many disjoint sets

For an integrable function `g ≥ 0`, the integrals over finitely many pairwise almost everywhere
disjoint null-measurable sets add up to at most the integral over the whole space. The values may
lie in any ordered Banach space whose positive cone is closed. For lower integrals see
`TauCeti.tsum_setLIntegral_le_setLIntegral_iUnion₀`, and for real functions and sets that overlap at
most `K` times see `MeasureTheory.sum_setIntegral_le_of_card_filter_le`.

## Main statements

* `MeasureTheory.Integrable.sum_setIntegral_le_integral`: `∑ i ∈ s, ∫_{t i} g ≤ ∫ g` for an
  integrable `g ≥ 0` and pairwise almost everywhere disjoint sets `t i`.
-/

public section

open Set

namespace MeasureTheory

variable {α ι E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
  [ClosedIciTopology E]

/-- The integrals of an integrable and almost everywhere nonnegative function over finitely many
pairwise almost everywhere disjoint null-measurable sets add up to at most its integral. -/
theorem Integrable.sum_setIntegral_le_integral {g : α → E} (hg : Integrable g μ)
    (h0 : 0 ≤ᵐ[μ] g) (s : Finset ι) {t : ι → Set α} (ht : ∀ i ∈ s, NullMeasurableSet (t i) μ)
    (hd : (s : Set ι).Pairwise (Function.onFun (AEDisjoint μ) t)) :
    ∑ i ∈ s, ∫ x in t i, g x ∂μ ≤ ∫ x, g x ∂μ := by
  have hU : NullMeasurableSet (⋃ i ∈ s, t i) μ := s.nullMeasurableSet_biUnion ht
  calc ∑ i ∈ s, ∫ x in t i, g x ∂μ = ∫ x in ⋃ i ∈ s, t i, g x ∂μ :=
        (TauCeti.MeasureTheory.integral_biUnion_finset₀ s hd ht hg.integrableOn).symm
    _ = ∫ x, (⋃ i ∈ s, t i).indicator g x ∂μ := (integral_indicator₀ hU).symm
    _ ≤ ∫ x, g x ∂μ := integral_mono_ae (hg.indicator₀ hU) hg <|
        h0.mono fun _ h ↦ indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ h

end MeasureTheory
