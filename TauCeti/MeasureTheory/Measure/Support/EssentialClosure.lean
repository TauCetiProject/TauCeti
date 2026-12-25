/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity.Restrict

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

/-- A point lies in the essential closure exactly when every member of a measurable
neighbourhood basis meets the set in positive measure. -/
theorem _root_.Filter.HasBasis.mem_essentialClosure_iff {ι : Sort*} {p : ι → Prop}
    {U : ι → Set X} {x : X} {μ : Measure X} {s : Set X} (hl : (𝓝 x).HasBasis p U)
    (hU : ∀ i, p i → MeasurableSet (U i)) :
    x ∈ μ.essentialClosure s ↔ ∀ i, p i → 0 < μ (U i ∩ s) := by
  rw [essentialClosure_eq_support_restrict, hl.mem_measureSupport]
  exact forall₂_congr fun i hi ↦ by rw [restrict_apply (hU i hi)]

/-- A point belongs to the essential closure exactly when every open neighbourhood meets the set in
positive measure. -/
theorem mem_essentialClosure_iff [OpensMeasurableSpace X]
    {μ : Measure X} {s : Set X} {x : X} : x ∈ μ.essentialClosure s ↔
    ∀ U : Set X, IsOpen U → x ∈ U → 0 < μ (U ∩ s) := by
  rw [(nhds_basis_opens x).mem_essentialClosure_iff fun _ h ↦ h.2.measurableSet]
  exact forall_congr' fun _ ↦ ⟨fun h hU hx ↦ h ⟨hx, hU⟩, fun h ⟨hx, hU⟩ ↦ h hU hx⟩

/-- On the real line, a point belongs to the essential closure exactly when every open interval
centred at it meets the set in positive measure. -/
theorem mem_essentialClosure_iff_forall_Ioo {μ : Measure ℝ} {s : Set ℝ} {x : ℝ} :
    x ∈ μ.essentialClosure s ↔ ∀ ε > 0, 0 < μ (Ioo (x - ε) (x + ε) ∩ s) := by
  simpa only [Real.ball_eq_Ioo] using
    (Metric.nhds_basis_ball (x := x)).mem_essentialClosure_iff (μ := μ) (s := s)
      fun _ _ ↦ measurableSet_ball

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

/-- Essential closure respects almost-everywhere inclusion. -/
theorem essentialClosure_mono {μ : Measure X} {s t : Set X} (h : s ≤ᵐ[μ] t) :
    μ.essentialClosure s ⊆ μ.essentialClosure t := by
  simpa only [essentialClosure_eq_support_restrict] using support_mono (restrict_mono_ae h)

/-- The essential closure of the empty set is empty. -/
@[simp]
theorem essentialClosure_empty (μ : Measure X) : μ.essentialClosure ∅ = ∅ := by
  rw [essentialClosure_eq_support_restrict, restrict_empty, support_zero]

/-- The essential closure of the whole space is the support of the measure. -/
@[simp]
theorem essentialClosure_univ (μ : Measure X) : μ.essentialClosure univ = μ.support := by
  rw [essentialClosure_eq_support_restrict, restrict_univ]

/-- The essential closure of a binary union is the union of the essential closures. -/
theorem essentialClosure_union (μ : Measure X) (s t : Set X) :
    μ.essentialClosure (s ∪ t) = μ.essentialClosure s ∪ μ.essentialClosure t := by
  simp only [essentialClosure_eq_support_restrict]
  refine subset_antisymm ?_ (union_subset ?_ ?_)
  · rw [← support_add]
    exact support_mono (restrict_union_le s t)
  · exact support_mono (μ.restrict_mono_set subset_union_left)
  · exact support_mono (μ.restrict_mono_set subset_union_right)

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
  have hae := ae_withDensity_eq_ae_restrict hh
  exact subset_antisymm hae.le.absolutelyContinuous_of_ae.support_mono
    hae.ge.absolutelyContinuous_of_ae.support_mono

end MeasureTheory.Measure
