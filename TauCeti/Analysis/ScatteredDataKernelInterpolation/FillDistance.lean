/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Fill distance

The fill distance `fillDistance domain centres` takes the supremum of `Metric.infEDist`
over the domain. It is infinite for empty centres on a nonempty domain
(`fillDistance_empty`) and zero when the centres contain the domain
(`fillDistance_eq_zero_of_subset`).

## References

* H. Wendland, *Scattered Data Approximation*, Definition 1.4.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {α : Type*} [PseudoEMetricSpace α]

/-- The fill distance from `domain` to `centres` is the supremum over `domain`
of the infimal extended distance to `centres` (Wendland, Definition 1.4). -/
noncomputable def fillDistance (domain centres : Set α) : ℝ≥0∞ :=
  ⨆ x ∈ domain, Metric.infEDist x centres

@[simp]
theorem fillDistance_def (domain centres : Set α) :
    fillDistance domain centres = ⨆ x ∈ domain, Metric.infEDist x centres := by
  simp only [fillDistance]

/-- The fill distance on a nonempty `domain` is infinite when the set of centres is empty. -/
theorem fillDistance_empty {domain : Set α} (h : domain.Nonempty) : fillDistance domain ∅ = ∞ := by
  obtain ⟨x, hx⟩ := h
  rw [fillDistance_def]
  have hxle : Metric.infEDist x ∅ ≤ ⨆ x ∈ domain, Metric.infEDist x ∅ :=
    le_iSup₂ (f := fun y (_ : y ∈ domain) => Metric.infEDist y ∅) x hx
  rw [Metric.infEDist_empty] at hxle
  exact top_le_iff.mp hxle

/-- The fill distance is zero if `centres` contains `domain`. -/
theorem fillDistance_eq_zero_of_subset {domain centres : Set α} (h : domain ⊆ centres) :
    fillDistance domain centres = 0 := by
  have hzero (x : α) (hx : x ∈ domain) : Metric.infEDist x centres = 0 :=
    Metric.infEDist_zero_of_mem (h hx)
  rw [fillDistance_def]
  exact nonpos_iff_eq_zero.mp (iSup₂_le fun x hx => (hzero x hx).le)

end TauCeti
