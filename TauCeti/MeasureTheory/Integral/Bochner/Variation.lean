/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Variation of Bochner integrals

The variation of an integral is at most the integral of the variations. It suffices to
compare sums of successive distances along each finite sequence of points.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrating a sequence of functions bounds the sum of successive distances between
their integrals by the integral of the corresponding sum. -/
theorem sum_edist_integral_le_lintegral {g : ℕ → α → E} {n : ℕ}
    (hg : ∀ i ≤ n, Integrable (g i) μ) :
    ∑ i ∈ Finset.range n, edist (∫ z, g (i + 1) z ∂μ) (∫ z, g i z ∂μ) ≤
      ∫⁻ z, ∑ i ∈ Finset.range n, edist (g (i + 1) z) (g i z) ∂μ := by
  have hi (i : ℕ) (h : i ∈ Finset.range n) :=
    And.intro (hg (i + 1) (Finset.mem_range.mp h)) (hg i (Finset.mem_range.mp h).le)
  rw [lintegral_finsetSum' _ fun i h ↦ (hi i h).1.aestronglyMeasurable.edist
    (hi i h).2.aestronglyMeasurable]
  exact Finset.sum_le_sum fun i h ↦ edist_integral_le_lintegral_edist (hi i h).1 (hi i h).2

/-- The variation of an integral is at most the integral of the variations, provided the
sections are integrable at every point of the set where variation is measured. -/
theorem eVariationOn_integral_le_lintegral {ι : Type*} [LinearOrder ι] {F : α → ι → E}
    {S : Set ι} (hF : ∀ x ∈ S, Integrable (fun z ↦ F z x) μ) :
    eVariationOn (fun x ↦ ∫ z, F z x ∂μ) S ≤ ∫⁻ z, eVariationOn (F z) S ∂μ := by
  refine iSup_le ?_
  rintro ⟨n, a, ha, haS⟩
  exact (sum_edist_integral_le_lintegral (g := fun i z ↦ F z (a i))
    (n := n) (fun i _ ↦ hF _ (haS i))).trans (lintegral_mono fun _ ↦ eVariationOn.sum_le ha haS)

end TauCeti
