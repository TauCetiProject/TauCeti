/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Euclidean
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic

/-!
# Euclidean varifolds from measurable plane fields

The varifold of a plane field `P` over a position measure `μ` on an open set `W` is the image of
`μ` under `x ↦ (x, P x)`, that is, `TauCeti.graphPlan P μ`. Its evaluation, integral, marginal,
linearity and restriction formulas, and its finiteness on compact sets, are those of
`TauCeti.graphPlan`. This module computes its weight and its restriction to an open subset.

The plane-field and rectifiable-varifold constructions are adapted from Riccardo Brasca's
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/9345c162f51f890d33c595777a7136b9092dad5f/ForTauCeti/Geometry/MeasureTheory/Varifold/RectifiablePlane.lean).

## Main results

* `Euclidean.weight_graphPlan`: the weight of a plane field's varifold is its position measure.
* `Euclidean.restrictOpens_graphPlan`: restricting a plane field's varifold to an open subset
  restricts its position measure and its plane field.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §38.
-/

public section

open MeasureTheory Set TopologicalSpace TauCeti

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] {k : ℕ} {W : Opens E}

/-- The weight of an a.e. measurable plane field's varifold is its position measure on `E`. -/
@[simp]
theorem weight_graphPlan {μ : Measure W} {P : W → grassmannian ℝ E k} (hP : AEMeasurable P μ) :
    weight (graphPlan P μ) = μ.map Subtype.val := by
  -- `Measure.fst` is by definition the pushforward along `Prod.fst`.
  rw [weight_eq_map_map_fst, ← Measure.fst, fst_graphPlan hP]

/-- Restricting an a.e. measurable plane field's varifold to an open subset restricts its position
measure and its plane field along the inclusion. -/
theorem restrictOpens_graphPlan [BorelSpace E] {W' : Opens E} (h : W' ≤ W) {μ : Measure W}
    {P : W → grassmannian ℝ E k} (hP : AEMeasurable P μ) :
    restrictOpens (graphPlan P μ) h =
      graphPlan (P ∘ inclusion h) (μ.comap (inclusion h)) := by
  have he := W'.isOpen.measurableSet.measurableEmbedding_inclusion h
  have hP' : AEMeasurable (P ∘ inclusion h) (μ.comap (inclusion h)) := by
    refine AEMeasurable.comp_measurable ?_ he.measurable
    rw [he.map_comap]
    exact hP.restrict
  ext s hs
  rw [restrictOpens_apply, graphPlan_apply hP
    ((measurableEmbedding_inclusion_prodMap h).measurableSet_image' hs),
    graphPlan_apply hP' hs, he.comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨y, Q⟩, hy, hx⟩
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(y, P (inclusion h y)), hy, rfl⟩

end Euclidean
