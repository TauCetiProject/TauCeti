/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Topology.Algebra.Group.ConjClasses

/-!
# The Borel σ-algebra on conjugacy classes

For a monoid `M` with a topology, `ConjClasses M` carries the Borel σ-algebra of the quotient
topology. No compatibility between multiplication and the topology is required.
-/

public section

variable {M : Type*} [Monoid M] [TopologicalSpace M]

/-- The Borel σ-algebra for the quotient topology on conjugacy classes. -/
instance instMeasurableSpaceConjClasses : MeasurableSpace (ConjClasses M) := borel _

/-- Conjugacy classes carry their Borel measurable structure by definition. -/
instance instBorelSpaceConjClasses : BorelSpace (ConjClasses M) := ⟨rfl⟩
