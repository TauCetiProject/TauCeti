/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Topology.Algebra.Group.Subgroup
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# The Borel σ-algebra on `SL(n, ℝ)` and `PSL(n, ℝ)`

The special linear group `SL(n, ℝ)` carries the topology induced from the matrices. This file
equips it with the Borel σ-algebra of that topology, so it is a Borel space by definition. This is
the measurable structure on which Haar measures of `SL(n, ℝ)` live.

The projective special linear group `PSL(n, ℝ) = SL(n, ℝ) ⧸ Z` is the quotient by the centre `Z`
of `SL(n, ℝ)`. It carries the quotient σ-algebra, which is its Borel σ-algebra since `SL(n, ℝ)` is
Polish and `Z` is closed.

## Main definitions

* `Matrix.SpecialLinearGroup.instMeasurableSpace`, `instBorelSpace`: the Borel measurable
  structure of `SL(n, ℝ)`.

## Main results

* `Matrix.ProjectiveSpecialLinearGroup.instBorelSpace`: the quotient σ-algebra of `PSL(n, ℝ)` is
  its Borel σ-algebra.
-/

public section

namespace Matrix.SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Borel measurable structure of `SL(n, ℝ)`. -/
instance instMeasurableSpace : MeasurableSpace (SpecialLinearGroup n ℝ) := borel _

/-- `SL(n, ℝ)` carries its Borel measurable structure. -/
instance instBorelSpace : BorelSpace (SpecialLinearGroup n ℝ) := ⟨rfl⟩

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The quotient σ-algebra of `PSL(n, ℝ)` is its Borel σ-algebra: `SL(n, ℝ)` is Polish and its
centre is closed. -/
instance instBorelSpace {n : Type*} [Fintype n] [DecidableEq n] :
    BorelSpace (ProjectiveSpecialLinearGroup n ℝ) :=
  QuotientGroup.borelSpace

end Matrix.ProjectiveSpecialLinearGroup
