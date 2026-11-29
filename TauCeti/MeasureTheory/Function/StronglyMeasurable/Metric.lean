/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Strong measurability and the metric of the target

A function with separable range is strongly measurable if its distance from every
fixed point is measurable. This criterion allows norming scalar evaluations to detect
strong measurability without assuming completeness of the target.

Conversely, the separable range of a strongly measurable function makes it nearly constant on
a subset of positive measure of any measurable set of positive measure
(`MeasureTheory.StronglyMeasurable.exists_subset_measure_ne_zero_forall_dist_le`). Testing an
integral representation on such sets recovers essential suprema.
-/

public section

open MeasureTheory Set Metric TopologicalSpace

namespace TauCeti

/-- Strong measurability is equivalent to separability of the range and measurability of
all distance functions. The target need not carry a chosen measurable structure. -/
theorem stronglyMeasurable_iff_measurable_dist {α E : Type*} [MeasurableSpace α]
    [PseudoMetricSpace E] (f : α → E) :
    StronglyMeasurable f ↔ IsSeparable (range f) ∧
      ∀ x, Measurable (fun a ↦ dist (f a) x) := by
  refine ⟨fun hf ↦ ⟨hf.isSeparable_range, fun x ↦ ?_⟩, fun ⟨hs, hd⟩ ↦ ?_⟩
  · exact ((continuous_id.dist continuous_const).comp_stronglyMeasurable hf).measurable
  · have := hs.secondCountableTopology
    let g : α → range f := rangeFactorization f
    borelize ↥(range f)
    have hg : Measurable g := by
      refine measurable_of_isOpen fun U hU ↦ ?_
      let I := {p : range f × ℝ // ball p.1 p.2 ⊆ U}
      have hcover : (⋃ p : I, ball p.val.1 p.val.2) = U := by
        refine Subset.antisymm (iUnion_subset fun p ↦ p.property) ?_
        intro x hx
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
        exact mem_iUnion.mpr ⟨⟨(x, r), hball⟩, mem_ball_self hr⟩
      obtain ⟨t, ht, htc⟩ := eq_open_union_countable
        (fun p : I ↦ ball p.val.1 p.val.2) (fun _ ↦ isOpen_ball)
      simp only [← hcover, ← htc, preimage_iUnion]
      refine MeasurableSet.biUnion ht fun p _ ↦ ?_
      exact measurableSet_lt (hd p.val.1) measurable_const
    exact continuous_subtypeVal.comp_stronglyMeasurable hg.stronglyMeasurable

end TauCeti

namespace MeasureTheory.StronglyMeasurable

/-- A strongly measurable function is nearly constant on a subset of positive measure of any
measurable set of positive measure: for every `ε > 0` there are a measurable `A ⊆ B` with
`μ A ≠ 0` and a point `a₀ ∈ A` such that `f a` lies within `ε` of `f a₀` for every `a ∈ A`. -/
theorem exists_subset_measure_ne_zero_forall_dist_le {α E : Type*} [MeasurableSpace α]
    [PseudoMetricSpace E] {μ : Measure α} {f : α → E} (hf : StronglyMeasurable f) {B : Set α}
    (hB : MeasurableSet B) (hB0 : μ B ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ⊆ B, MeasurableSet A ∧ μ A ≠ 0 ∧ ∃ a₀ ∈ A, ∀ a ∈ A, dist (f a) (f a₀) ≤ ε := by
  obtain ⟨D, -, hDc, hD⟩ := hf.isSeparable_range.exists_countable_dense_subset
  -- The sets where `f` is within `ε / 2` of a point of the countable dense set `D` cover `B`.
  let A : E → Set α := fun d ↦ B ∩ {a | dist (f a) d ≤ ε / 2}
  have hA : ∀ d, MeasurableSet (A d) := fun d ↦
    hB.inter (_root_.measurableSet_le
      ((continuous_id.dist continuous_const).comp_stronglyMeasurable hf).measurable
      measurable_const)
  have hcover : B ⊆ ⋃ d ∈ D, A d := by
    intro a ha
    obtain ⟨d, hd, hdist⟩ := Metric.mem_closure_iff.1 (hD (mem_range_self a)) (ε / 2)
      (half_pos hε)
    exact mem_biUnion hd ⟨ha, hdist.le⟩
  obtain ⟨d, -, hd⟩ : ∃ d ∈ D, μ (A d) ≠ 0 := by
    by_contra! h
    exact hB0 (measure_mono_null hcover ((measure_biUnion_null_iff hDc).2 h))
  obtain ⟨a₀, ha₀⟩ := nonempty_of_measure_ne_zero hd
  refine ⟨A d, inter_subset_left, hA d, hd, a₀, ha₀, fun a ha ↦ ?_⟩
  calc dist (f a) (f a₀) ≤ dist (f a) d + dist (f a₀) d := dist_triangle_right _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add ha.2 ha₀.2
    _ = ε := add_halves ε

end MeasureTheory.StronglyMeasurable
