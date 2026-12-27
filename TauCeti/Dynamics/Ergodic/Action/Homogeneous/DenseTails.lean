/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.OmegaLimit
public import TauCeti.Dynamics.Ergodic.Action.Homogeneous.Orbit
import TauCeti.Dynamics.Ergodic.EmpiricalMeasure.Flow.ClusterPt
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Dense tails of equidistributed paths

The invariant probability in `TauCeti.Equidistributes` has support equal to the
closed orbit. Every forward tail is dense in this orbit. This identifies the
orbit from the points that the path approaches at arbitrarily large times.

## References

* Dave Witte Morris, *Introduction to Arithmetic Groups* (2015, version 6),
  Definition 20.3.2 and Theorem 20.3.3, pp. 412–413, for equidistribution.
-/

public section

open Filter MeasureTheory MulAction Set

namespace TauCeti

/-- The omega limit of an equidistributed path is the closed orbit of finite
volume of a closed connected subgroup that contains the path in the group. -/
theorem Equidistributes.exists_omegaLimit_eq_orbit
    {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [RegularSpace X] [LocallyCompactSpace X] [LindelofSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {u : ℝ → G} {x : X} (h : Equidistributes u x) :
    ∃ H : Subgroup G, IsClosed (H : Set G) ∧ ConnectedSpace H ∧
      H.HasClosedFiniteVolumeOrbit x ∧ (∀ t, u t ∈ H) ∧
      omegaLimit atTop (fun t z ↦ u t • z) {x} = orbit H x := by
  obtain ⟨H, hc, hh, hu, ho, _, μ, hp, hμ, hi, hg⟩ := equidistributes_iff.mp h
  refine ⟨H, hc, hh, ⟨ho, μ, hp, hμ, hi⟩, hu, Subset.antisymm ?_ ?_⟩
  · intro y hy
    rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hy
    exact ho.mem_of_mapClusterPt hy
      (Eventually.of_forall fun t ↦ ⟨⟨_, hu t⟩, Subgroup.mk_smul (u t) (hu t) x⟩)
  have : SMulInvariantMeasure H X μ := SMulInvariantMeasure.of_measurePreserving hi
  obtain ⟨z, hz⟩ := Set.nonempty_coe_sort.mp (inferInstance : Nonempty μ.support)
  have hzx := Measure.support_subset_of_isClosed ho (μ := μ) hμ hz
  have hsub : orbit H x ⊆ μ.support := by
    rw [← orbit_eq_iff.mpr hzx]
    exact Measure.orbit_subset_support hz
  intro y hy
  rw [mem_omegaLimit_singleton_iff_mapClusterPt]
  exact mapClusterPt_of_tendsto_intervalAverage le_rfl hg (hsub hy)

end TauCeti
