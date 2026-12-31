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
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# The Borel σ-algebra on the orbit space of a proper action

Let a topological group `H` act properly on a second countable locally compact Hausdorff space `X`.
The orbit space `MulAction.orbitRel.Quotient H X` carries the quotient topology and the quotient
σ-algebra. This file shows that the quotient σ-algebra is the Borel σ-algebra, and that a measure on
the orbit space that is finite on compact sets is regular, so it is a Radon measure.

## Main results

* `MulAction.borelSpace_orbitRel_quotient`: the quotient σ-algebra is the Borel σ-algebra.
* `MeasureTheory.Measure.regular_of_isFiniteMeasureOnCompacts_orbitRel_quotient`: measures finite on
  compact sets are regular.
* `MulAction.orbitRel.Quotient.instMeasurableConstSMulOfBorelSpace`: for any action by continuous
  maps that commutes with that of `H`, the induced action on the orbit space is by Borel maps. No
  properness is needed.

All have additive versions.
-/

public section

open MeasureTheory MulAction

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

/-- An action on `X` by continuous maps that commutes with the action of `H` descends to an action
by measurable maps on the orbit space with its Borel σ-algebra. Here `X` carries no σ-algebra; for
the quotient σ-algebra see `MulAction.orbitRel.Quotient.instMeasurableConstSMul`. -/
@[to_additive /-- An additive action on `X` by continuous maps that commutes with the additive
action of `H` descends to an additive action by measurable maps on the orbit space with its Borel
σ-algebra. Here `X` carries no σ-algebra; for the quotient σ-algebra see
`AddAction.orbitRel.Quotient.instMeasurableConstVAdd`. -/]
instance MulAction.orbitRel.Quotient.instMeasurableConstSMulOfBorelSpace {H L X : Type*} [Group H]
    [MulAction H X] [TopologicalSpace X] [SMul L X] [SMulCommClass L H X] [ContinuousConstSMul L X]
    [MeasurableSpace (orbitRel.Quotient H X)] [BorelSpace (orbitRel.Quotient H X)] :
    MeasurableConstSMul L (orbitRel.Quotient H X) :=
  ⟨fun l ↦ have h : Continuous fun q : orbitRel.Quotient H X ↦ l • q :=
      isQuotientMap_quot_mk.continuous_iff.2 (continuous_quot_mk.comp (continuous_const_smul l))
    h.measurable⟩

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
