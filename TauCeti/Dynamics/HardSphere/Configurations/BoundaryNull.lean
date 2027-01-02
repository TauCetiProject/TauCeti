/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations
public import TauCeti.Dynamics.HardSphere.Configurations.CollisionNull

/-!
# The hard-core configuration boundary has measure zero

The difference between the closed and open hard-core sets lies in the union of the
pair contact loci, so it is null when the position spheres of the contact radius are null.

In Gallagher, Saint-Raymond and Texier, *From Newton to Boltzmann*, §4.1, the open hard-core set is
the domain of the free flow, and the particles are reflected at its boundary. The results here
concern this boundary only. They are not Proposition 4.1.1 there, which says that the initial
configurations leading to a pathological trajectory form a null set.
-/

public section

open MeasureTheory Metric Set

namespace MeasureTheory.Measure

open HardSphere

variable {X V : Type*} [PseudoMetricSpace X]
  {ε : ℝ} {N : ℕ}

variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace V]

/-- The difference between the closed and open hard-core sets is null under the sphere-null
hypothesis. -/
theorem measure_hardCoreSet_sdiff_openHardCoreSet_eq_zero (μ : Measure X) (ν : Measure V)
    [SigmaFinite μ] [SigmaFinite ν] (hSphere : ∀ x, μ (sphere x ε) = 0) :
    (Measure.pi fun _ : Fin N ↦ μ.prod ν)
      (hardCoreSet ε N \ openHardCoreSet ε N) = 0 :=
  measure_mono_null hardCoreSet_sdiff_openHardCoreSet_subset_anyContact
    (μ.pi_anyContact_eq_zero ν hSphere N)

/-- The frontier of the closed hard-core set is null under the sphere-null hypothesis. -/
theorem measure_frontier_hardCoreSet_eq_zero [TopologicalSpace V]
    (μ : Measure X) (ν : Measure V) [SigmaFinite μ] [SigmaFinite ν]
    (hSphere : ∀ x, μ (sphere x ε) = 0) :
    (Measure.pi fun _ : Fin N ↦ μ.prod ν) (frontier (hardCoreSet ε N)) = 0 := by
  rw [frontier, (isClosed_hardCoreSet ε N).closure_eq]
  apply measure_mono_null _ (measure_hardCoreSet_sdiff_openHardCoreSet_eq_zero μ ν hSphere)
  exact sdiff_subset_sdiff_right ((isOpen_openHardCoreSet ε N).subset_interior_iff.mpr
    openHardCoreSet_subset_hardCoreSet)

end MeasureTheory.Measure

namespace HardSphere

variable {ε : ℝ}

/-- The closed Euclidean hard-core set has a Lebesgue-null frontier at positive radius. -/
theorem volume_frontier_hardCoreSet_euclidean (d N : ℕ) (hε : 0 < ε) :
    volume (frontier (hardCoreSet ε N : Set
      (Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) = 0 :=
  Measure.measure_frontier_hardCoreSet_eq_zero volume volume
    (fun x ↦ Measure.addHaar_sphere_of_ne_zero volume x hε.ne')

end HardSphere
