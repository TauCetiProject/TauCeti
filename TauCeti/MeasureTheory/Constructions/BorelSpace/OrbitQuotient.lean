/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.MeasureTheory.Group.Action
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# The Borel σ-algebra on the orbit space of a proper action

Let a topological group `H` act properly on a second countable locally compact Hausdorff space `X`.
The orbit space `MulAction.orbitRel.Quotient H X` carries the quotient topology and the quotient
σ-algebra. This file shows that the quotient σ-algebra is the Borel σ-algebra, and that a measure on
the orbit space that is finite on compact sets is regular, so it is a Radon measure.

For a subgroup `Γ` of a topological group `G`, the right translations of `Γ \ G` are measurable.

## Main results

* `MulAction.borelSpace_orbitRel_quotient`: the quotient σ-algebra is the Borel σ-algebra.
* `MeasureTheory.Measure.regular_of_isFiniteMeasureOnCompacts_orbitRel_quotient`: measures finite on
  compact sets are regular.
* `MulAction.measurableConstSMul_mulOpposite_orbitRel_quotient`: right translations of `Γ \ G` are
  measurable.

All have additive versions.
-/

public section

open MeasureTheory MulAction

/-- For a subgroup `Γ` of a topological group `G` with its Borel σ-algebra, the right translations
of `Γ \ G` are measurable. The general instances imply this one. Recording it for this shape of
action keeps instance search short when `G` is a concrete group with many structures, such as the
units of a quaternion algebra over the adeles. -/
@[to_additive /-- For an additive subgroup `Γ` of a topological additive group `G` with its Borel
σ-algebra, the right translations of `Γ \ G` are measurable. -/]
instance MulAction.measurableConstSMul_mulOpposite_orbitRel_quotient {G : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) :
    MeasurableConstSMul Gᵐᵒᵖ (orbitRel.Quotient Γ G) :=
  inferInstance

variable {H X : Type*} [Group H] [MulAction H X] [TopologicalSpace H] [TopologicalSpace X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X]

/-- The quotient σ-algebra on the orbit space of a proper action on a second countable locally
compact Hausdorff space is the Borel σ-algebra. -/
@[to_additive /-- The quotient σ-algebra on the orbit space of a proper additive action on a second
countable locally compact Hausdorff space is the Borel σ-algebra. -/]
instance MulAction.borelSpace_orbitRel_quotient [ProperSMul H X] :
    BorelSpace (orbitRel.Quotient H X) := by
  have : SecondCountableTopology (Quotient (orbitRel H X)) :=
    ContinuousConstSMul.secondCountableTopology
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace X
  exact Quotient.borelSpace

namespace MeasureTheory.Measure

/-- On the orbit space of a proper action, a measure that is finite on compact sets is regular, so
it is a Radon measure. -/
@[to_additive regular_of_isFiniteMeasureOnCompacts_addOrbitRel_quotient /-- On the orbit space of a
proper additive action, a measure that is finite on compact sets is regular, so it is a Radon
measure. -/]
instance regular_of_isFiniteMeasureOnCompacts_orbitRel_quotient [ProperSMul H X]
    (ρ : Measure (orbitRel.Quotient H X)) [IsFiniteMeasureOnCompacts ρ] : ρ.Regular := by
  have h_quot : IsOpenQuotientMap (Quotient.mk (orbitRel H X)) := isOpenQuotientMap_quotientMk
  have : LocallyCompactSpace (orbitRel.Quotient H X) := h_quot.locallyCompactSpace
  have : SecondCountableTopology (orbitRel.Quotient H X) :=
    ContinuousConstSMul.secondCountableTopology
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace (orbitRel.Quotient H X)
  infer_instance

end MeasureTheory.Measure
