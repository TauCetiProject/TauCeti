/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitLift.Finite
public import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# Haar measure from an orbit lift

Let a σ-compact locally compact group act on a space with a nonzero invariant measure
finite on compact sets. Suppose the measure is carried by one orbit with a measurable
section. If the orbit map at the chosen point is continuous and the stabilizer is discrete,
the lift is a Haar measure. No measurability of the action outside that orbit is required.

## References

For the orbit measure argument see G. A. Margulis and G. M. Tomanov,
*Invariant measures for actions of unipotent groups over local fields on homogeneous spaces*,
Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open MeasureTheory

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SigmaCompactSpace G]
  [TopologicalSpace X] [MeasurableSpace X]
  [MulAction G X] {μ : Measure X} {y : X}
  [SMulInvariantMeasure G X μ] [DiscreteTopology (stabilizer G y)]

/-- Let `G` be a σ-compact locally compact group. If the orbit map at `y` is continuous and
the stabilizer is discrete, the lift of a nonzero invariant measure finite on compact sets
is a Haar measure on `G`. -/
theorem OrbitLift.isHaarMeasure_measure [MeasurableSpace G] [BorelSpace G]
    [IsFiniteMeasureOnCompacts μ] [NeZero μ] (a : OrbitLift G y μ)
    (hc : Continuous (fun g : G ↦ g • y)) : a.measure.IsHaarMeasure := by
  have : Countable (stabilizer G y) :=
    Set.countable_univ_iff.mp
      ((stabilizer G y).locallyFinite_singleton.countable_univ fun _ ↦ Set.singleton_nonempty _)
  have := a.isLocallyFiniteMeasure_measure hc
  have := a.neZero_measure
  have : a.measure.IsMulLeftInvariant :=
    ⟨fun g ↦ a.map_mul_left_eq_self (measurable_const_mul g)
      (fun _ hs ↦ SMulInvariantMeasure.measure_preimage_smul g hs)⟩
  obtain ⟨K, hK, hμK⟩ := a.measure.exists_isCompact_measure_ne_zero (NeZero.ne _)
  have : a.measure.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact K hK hμK
  exact {}

end MulAction
