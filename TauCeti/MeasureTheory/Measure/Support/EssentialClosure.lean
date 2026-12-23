/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Essential closure

The essential closure of a set relative to a measure is the support of the restriction of the
measure to the set. When open sets are measurable, it consists of the points whose every open
neighbourhood meets the set in positive measure. Essential closure depends only on the set up to
almost-everywhere equality.
For Lebesgue measure on the real line this is the essential closure used to describe the
absolutely continuous spectrum.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, first edition, AMS, 2009,
  Section 3.2, (3.79).
-/

public section

open Set Topology Filter
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]

/-- The essential closure of a set with respect to a measure is the support of the measure
restricted to the set. -/
noncomputable def essentialClosure (μ : Measure X) (s : Set X) : Set X := (μ.restrict s).support

/-- The essential closure is the topological support of the restricted measure. -/
theorem essentialClosure_eq_support_restrict (μ : Measure X) (s : Set X) :
    μ.essentialClosure s = (μ.restrict s).support := (rfl)

/-- A point belongs to the essential closure if every open neighbourhood meets the set in
positive measure. -/
theorem mem_essentialClosure_iff [OpensMeasurableSpace X]
    {μ : Measure X} {s : Set X} {x : X} : x ∈ μ.essentialClosure s ↔
    ∀ U : Set X, IsOpen U → x ∈ U → 0 < μ (U ∩ s) := by
  rw [essentialClosure_eq_support_restrict, (nhds_basis_opens x).mem_measureSupport]
  refine forall_congr' fun U ↦ ⟨fun h hU hx ↦ ?_, fun h ⟨hx, hU⟩ ↦ ?_⟩
  · simpa only [restrict_apply hU.measurableSet] using h ⟨hx, hU⟩
  · rw [restrict_apply hU.measurableSet]
    exact h hU hx

/-- The essential closure is closed. -/
theorem isClosed_essentialClosure (μ : Measure X) (s : Set X) :
    IsClosed (μ.essentialClosure s) := by
  rw [essentialClosure_eq_support_restrict]
  exact isClosed_support

/-- The essential closure lies in the ordinary closure. -/
theorem essentialClosure_subset_closure [OpensMeasurableSpace X] (μ : Measure X) (s : Set X) :
    μ.essentialClosure s ⊆ closure s := by
  rw [essentialClosure_eq_support_restrict]
  exact support_restrict_subset.trans inter_subset_left

/-- Almost-everywhere equal sets have the same essential closure. -/
theorem essentialClosure_congr {μ : Measure X} {s t : Set X} (h : s =ᵐ[μ] t) :
    μ.essentialClosure s = μ.essentialClosure t := by
  rw [essentialClosure_eq_support_restrict, essentialClosure_eq_support_restrict,
    restrict_congr_set h]

/-- The support of a weighted measure is the essential closure of the positive set of its
almost-everywhere measurable density. -/
theorem support_withDensity_eq_essentialClosure {μ : Measure X} {h : X → ℝ≥0∞}
    (hh : AEMeasurable h μ) :
    (μ.withDensity h).support = μ.essentialClosure {x | 0 < h x} := by
  rw [essentialClosure_eq_support_restrict]
  have heq : {x | 0 < h x} = {x | h x ≠ 0} := by
    ext x
    simp only [mem_ofPred_eq, pos_iff_ne_zero]
  rw [heq]
  have hae : MeasureTheory.ae (μ.withDensity h) = MeasureTheory.ae (μ.restrict {x | h x ≠ 0}) := by
    ext s
    exact ae_withDensity_iff_ae_restrict' hh
  exact subset_antisymm hae.le.absolutelyContinuous_of_ae.support_mono
    hae.ge.absolutelyContinuous_of_ae.support_mono

end MeasureTheory.Measure
