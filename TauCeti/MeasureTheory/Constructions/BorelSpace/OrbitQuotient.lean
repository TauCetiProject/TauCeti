/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Algebra.ProperAction.Basic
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

Both have additive versions.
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
