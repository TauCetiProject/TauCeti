/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Projective
public import TauCeti.MeasureTheory.Constructions.Polish.Units
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The Borel `σ`-algebra of `PU(p, q)`

A group of invertible matrices over `𝕜 = ℝ` or `ℂ` inherits a `σ`-algebra from the entries of the
matrices, and its quotients inherit the quotient `σ`-algebra, by instances of Mathlib. The first is
the Borel `σ`-algebra by `Units.borelSpace`. For `PU(p, q)`, the quotient of `U(p, q)` by its
centre, the second is the Borel `σ`-algebra: the projection is a continuous surjection from a Polish
space to a second countable Hausdorff space, and Suslin's theorem applies. So the results about Haar
measures and lattices of `PU(p, q)`, which are stated for an arbitrary `σ`-algebra equal to the
Borel one, apply to the `σ`-algebra given by the instances.

The instance for `PU(p, q)` is Mathlib's `QuotientGroup.borelSpace`. It is stated here because
instance search does not find it for arbitrary index types `p` and `q`: the resulting term exceeds
the default bound `synthInstance.maxSize`.

## Main results

* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.instBorelSpace`: the quotient `σ`-algebra of
  `PU(p, q)` is the Borel `σ`-algebra.
-/

public section

namespace TauCeti.Matrix

variable {𝕜 : Type*} [RCLike 𝕜]
  {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- **The quotient `σ`-algebra of `PU(p, q)` is the Borel `σ`-algebra.** -/
instance ProjectiveIndefiniteUnitaryGroup.instBorelSpace :
    BorelSpace (ProjectiveIndefiniteUnitaryGroup p q 𝕜) :=
  QuotientGroup.borelSpace

end TauCeti.Matrix
