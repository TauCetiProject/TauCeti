/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Strong measurability from distance and scalar tests

A function with separable range is strongly measurable if its distance from every
fixed point is measurable (`TauCeti.stronglyMeasurable_iff_measurable_dist`), or equivalently into a
pseudometrizable space if every postcomposition with a continuous real-valued function is measurable
(`TauCeti.stronglyMeasurable_of_forall_continuous_real`). These criteria allow scalar evaluations to
detect strong measurability without assuming completeness of the target.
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

/-- A map with separable range into a pseudometrizable space is strongly measurable whenever every
postcomposition with a continuous real-valued function is measurable. -/
theorem stronglyMeasurable_of_forall_continuous_real {X E : Type*} [MeasurableSpace X]
    [TopologicalSpace E] [PseudoMetrizableSpace E] {f : X → E} (hsep : IsSeparable (range f))
    (hreal : ∀ g : E → ℝ, Continuous g → Measurable (g ∘ f)) : StronglyMeasurable f := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  borelize E
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨?_, hsep⟩
  rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed]
  refine measurable_generateFrom fun s hs_closed => ?_
  rcases eq_empty_or_nonempty s with rfl | hs_ne
  · simp
  · have hpre : f ⁻¹' s = ((fun e => Metric.infDist e s) ∘ f) ⁻¹' {0} := by
      ext x
      simp only [mem_preimage, Function.comp_apply, mem_singleton_iff,
        hs_closed.mem_iff_infDist_zero hs_ne]
    rw [hpre]
    exact (hreal _ (Metric.continuous_infDist_pt s)) (measurableSet_singleton 0)

end TauCeti
