/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.HomogeneousOrbit
public import TauCeti.Dynamics.Ergodic.Action.TimeAverageMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.ODE.PeriodicAveraging.Limit

/-!
# Equidistribution on a periodic orbit

`TauCeti.equidistributes_of_return` gives equidistribution for a point that returns
to itself after a positive time. The invariant probability is the image of
normalized length over a period. The parameter subgroup need not be closed.

## References

* Dave Witte Morris, *Introduction to Arithmetic Groups* (2015, version 6),
  Definition 20.3.2 and Theorem 20.3.3, pp. 412–413, for the equidistribution conclusion.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {q : ℝ → X} {p : ℝ}

/-- A shift of the time origin preserves the law of a periodic trajectory. -/
theorem measurePreserving_timeAverageMeasure_of_periodic [HasOuterApproxClosed X]
    (hq : Continuous q) (hp : 0 < p) (hper : Function.Periodic q p)
    {F : X → X} (hc : Continuous F) {s : ℝ} (he : ∀ t, F (q t) = q (s + t)) :
    MeasurePreserving F (timeAverageMeasure q p) (timeAverageMeasure q p) := by
  have := isProbabilityMeasure_timeAverageMeasure hq.measurable hp
  refine ⟨hc.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  rw [integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_timeAverageMeasure (f := fun x ↦ f (F x)) hq.measurable hp.le
      (f.continuous.comp hc).measurable,
    integral_timeAverageMeasure hq.measurable hp.le f.continuous.measurable,
    interval_average_eq_div, interval_average_eq_div]
  have h : Function.Periodic (fun t ↦ f (q t)) p := fun t ↦ congrArg f (hper t)
  simp only [he]
  rw [intervalIntegral.integral_comp_add_left (fun t ↦ f (q t)) s, add_zero,
    h.intervalIntegral_add_eq s 0, zero_add]

variable {G : Type*} [Group G] [MulAction G X] {u : ℝ → G} {x : X}

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A return to the starting point gives a period of the entire trajectory. -/
theorem periodic_smul_of_return (hmul : ∀ s t, u (s + t) = u s * u t) (hx : u p • x = x) :
    Function.Periodic (fun t ↦ u t • x) p := by
  intro t
  simp only [hmul, mul_smul, hx]

variable [TopologicalSpace G] [ContinuousSMul G X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The trajectory of a periodic point is compact. -/
theorem isCompact_range_of_return (hu : Continuous u) (hmul : ∀ s t, u (s + t) = u s * u t)
    (hp : 0 < p) (hx : u p • x = x) : IsCompact (range (fun t ↦ u t • x)) := by
  rw [← (periodic_smul_of_return hmul hx).image_Icc hp 0]
  exact isCompact_Icc.image (hu.smul continuous_const)

variable [IsTopologicalGroup G]

/-- A periodic trajectory equidistributes on its own orbit. The closure of the image
subgroup is a closed connected witness even if the image itself is not closed. -/
theorem equidistributes_of_return [T2Space X] [HasOuterApproxClosed X] [FirstCountableTopology G]
    (hu : Continuous u) (hmul : ∀ s t, u (s + t) = u s * u t)
    (hp : 0 < p) (hx : u p • x = x) : Equidistributes u x := by
  let H := Subgroup.oneParameterRange u hmul
  let L := H.topologicalClosure
  let q := fun t ↦ u t • x
  have hq : Continuous q := hu.smul continuous_const
  have hν := isProbabilityMeasure_timeAverageMeasure hq.measurable hp
  have hL : ConnectedSpace L := by
    apply isConnected_iff_connectedSpace.mp
    simp only [L, H, Subgroup.topologicalClosure_coe, Subgroup.coe_oneParameterRange]
    exact (isConnected_range hu).closure
  have hmem (t : ℝ) : u t ∈ L :=
    H.le_topologicalClosure (Subgroup.mem_oneParameterRange_self u hmul t)
  have hc : IsClosed (range q) := (isCompact_range_of_return hu hmul hp hx).isClosed
  have heq : MulAction.orbit L x = range q := by
    have h : MapsTo (· • x) (H : Set G) (range q) := by
      intro g hg
      obtain ⟨t, rfl⟩ := (Subgroup.mem_oneParameterRange u hmul).mp hg
      exact ⟨t, rfl⟩
    refine Set.Subset.antisymm ?_ fun _ ⟨t, ht⟩ ↦ ⟨⟨u t, hmem t⟩, ht⟩
    rintro _ ⟨l, rfl⟩
    exact hc.closure_subset (h.closure (continuous_id.smul continuous_const) l.property)
  have hper := periodic_smul_of_return hmul hx
  refine Equidistributes.of_orbit H.isClosed_topologicalClosure hL hmem
    (hc.closure_eq.trans heq.symm) (timeAverageMeasure q p) ?_ ?_ ?_
  · rw [heq]
    exact timeAverageMeasure_compl_eq_zero hq.measurable hc.measurableSet Set.Subset.rfl _
  · have hsub : H ≤ (timeAverageMeasure q p).smulStabilizer G := by
      intro g hg
      obtain ⟨s, rfl⟩ := (Subgroup.mem_oneParameterRange u hmul).mp hg
      apply Measure.mem_smulStabilizer.mpr
      exact measurePreserving_timeAverageMeasure_of_periodic hq hp hper
        (continuous_const_smul (u s)) (s := s) fun t ↦ by simp only [q, hmul, mul_smul]
    exact fun l ↦ (Measure.mem_smulStabilizer (g := (l : G))).mp
      (H.topologicalClosure_minimal hsub
        ((timeAverageMeasure q p).isClosed_smulStabilizer G) l.property)
  · intro f hf _
    rw [integral_timeAverageMeasure hq.measurable hp.le hf.measurable]
    have h := ((hper.comp f).tendstoUniformly_intervalAverage hp.ne').tendsto_at 0
    simpa only [PeriodicAveraging.mean_def, zero_add, Function.comp_apply] using h

end TauCeti
