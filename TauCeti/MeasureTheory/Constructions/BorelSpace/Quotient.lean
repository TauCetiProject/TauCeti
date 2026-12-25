/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Open sets of a quotient are measurable

Mathlib gives the quotient of a measurable space by an equivalence relation the σ-algebra of the
sets with measurable preimage, and the quotient of a topological space the topology of the sets
with open preimage. So if the open sets of a space are measurable, then the open sets of each of its
quotients are measurable. In general the quotient σ-algebra is larger than the Borel σ-algebra of
the quotient; Mathlib's `Quotient.borelSpace` shows that they agree for a second countable `T₀`
quotient of a Polish space.

## Main results

* `Quotient.opensMeasurableSpace`: the open sets of a quotient are measurable.
-/

public section

/-- If the open sets of `X` are measurable, then so are the open sets of a quotient of `X`, for the
quotient topology and the quotient σ-algebra. -/
instance Quotient.opensMeasurableSpace {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {s : Setoid X} : OpensMeasurableSpace (Quotient s) :=
  ⟨MeasurableSpace.generateFrom_le fun _ hU ↦
    measurableSet_quotient.2 (hU.preimage continuous_quotient_mk').measurableSet⟩
