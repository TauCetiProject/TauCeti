/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Homogeneous.Orbit
public import TauCeti.Dynamics.Ergodic.TimeAverage.Periodic
import TauCeti.Analysis.ODE.PeriodicAveraging.Limit
import TauCeti.GroupTheory.Subgroup.OneParameterRange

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

/-- The orbit under the closure of a subgroup lies in the closure of the orbit. -/
theorem Subgroup.orbit_topologicalClosure_subset_closure {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (H : Subgroup G) (x : X) :
    MulAction.orbit H.topologicalClosure x ⊆ _root_.closure (MulAction.orbit H x) := by
  have h : MapsTo (· • x) (H : Set G) (MulAction.orbit H x) :=
    fun g hg ↦ MulAction.mem_orbit x (⟨g, hg⟩ : H)
  rintro y ⟨g, he⟩
  have hg : g.val ∈ _root_.closure (H : Set G) := by
    rw [← Subgroup.topologicalClosure_coe]
    exact g.property
  rw [← he]
  dsimp only
  rw [Subgroup.smul_def]
  exact h.closure (continuous_id.smul continuous_const) hg

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {p : ℝ}

variable {G : Type*} [Group G] [MulAction G X] {u : ℝ → G} {x : X}

variable [TopologicalSpace G] [ContinuousSMul G X]

variable [IsTopologicalGroup G]

/-- A periodic trajectory equidistributes on its own orbit. -/
theorem equidistributes_of_return [T2Space X] [HasOuterApproxClosed X] [FirstCountableTopology G]
    (hu : Continuous u) (hmul : ∀ s t, u (s + t) = u s * u t)
    (hp : 0 < p) (hx : u p • x = x) : Equidistributes u x := by
  let H := TauCeti.oneParameterRange u hmul
  let L := H.topologicalClosure
  let q := fun t ↦ u t • x
  have hq : Continuous q := hu.smul continuous_const
  have hν := isProbabilityMeasure_flowEmpiricalMeasure hq.measurable hp
  have hL : ConnectedSpace L := by
    apply isConnected_iff_connectedSpace.mp
    simp only [L, H, Subgroup.topologicalClosure_coe, TauCeti.coe_oneParameterRange]
    exact (isConnected_range hu).closure
  have hmem (t : ℝ) : u t ∈ L :=
    H.le_topologicalClosure (TauCeti.mem_oneParameterRange_self u hmul t)
  have hper := periodic_smul_of_return hmul hx
  have hc : IsClosed (range q) := (hper.compact_of_continuous hp.ne' hq).isClosed
  have heq : MulAction.orbit L x = range q := by
    refine Set.Subset.antisymm ?_ fun _ ⟨t, ht⟩ ↦ ⟨⟨u t, hmem t⟩, ht⟩
    have h := H.orbit_topologicalClosure_subset_closure x
    rw [show MulAction.orbit H x = range q from orbit_oneParameterRange u hmul x,
      hc.closure_eq] at h
    exact h
  refine Equidistributes.of_orbit H.isClosed_topologicalClosure hL hmem
    (hc.closure_eq.trans heq.symm) (flowEmpiricalMeasure q p) ?_ ?_ ?_
  · rw [heq]
    exact flowEmpiricalMeasure_compl_eq_zero hq.measurable hc.measurableSet Set.Subset.rfl _
  · have hsub : H ≤ (flowEmpiricalMeasure q p).smulStabilizer G := by
      intro g hg
      obtain ⟨s, rfl⟩ := (TauCeti.mem_oneParameterRange u hmul).mp hg
      apply Measure.mem_smulStabilizer.mpr
      exact measurePreserving_flowEmpiricalMeasure_of_periodic hq.measurable hper
        (measurable_const_smul (u s)) (s := s) fun t ↦ by
          simp only [q, add_comm t s, hmul, mul_smul]
    intro l
    simp only [Subgroup.smul_def]
    exact (Measure.mem_smulStabilizer (g := (l : G))).mp
      (Measure.topologicalClosure_le_smulStabilizer hsub l.property)
  · intro f hf _
    rw [integral_flowEmpiricalMeasure hq.measurable hp.le hf.measurable]
    have h := ((hper.comp f).tendstoUniformly_intervalAverage hp.ne').tendsto_at 0
    simpa only [PeriodicAveraging.mean_def, zero_add, Function.comp_apply] using h

end TauCeti
