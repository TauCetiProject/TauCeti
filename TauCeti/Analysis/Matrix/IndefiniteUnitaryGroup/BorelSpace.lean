/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Projective
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The Borel `σ`-algebra of `U(p, q)` and `PU(p, q)`

A group of invertible matrices over `𝕜 = ℝ` or `ℂ` inherits a `σ`-algebra from the entries of the
matrices, and its quotients inherit the quotient `σ`-algebra, by instances of Mathlib. For the
unitary group of a nondegenerate form the first is the Borel `σ`-algebra, because the group is
closed in the space of matrices. For `PU(p, q)`, the quotient of `U(p, q)` by its centre, the second
is the Borel `σ`-algebra: the projection is a continuous surjection from a Polish space to a second
countable Hausdorff space, and Suslin's theorem applies. So the results about Haar measures and
lattices of `PU(p, q)`, which are stated for an arbitrary `σ`-algebra equal to the Borel one, apply
to the `σ`-algebra given by the instances.

## Main results

* `Matrix.unitaryGroupOf.borelSpace`: the entrywise `σ`-algebra of a unitary group is the Borel
  `σ`-algebra.
* `TauCeti.Matrix.indefiniteUnitaryGroup.instBorelSpace`: the case of `U(p, q)`.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.instBorelSpace`: the quotient `σ`-algebra of
  `PU(p, q)` is the Borel `σ`-algebra.
-/

public section

open LieAlgebra.Orthogonal MeasureTheory Topology

variable {𝕜 : Type*} [RCLike 𝕜]

namespace Matrix.unitaryGroupOf

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- **The entrywise `σ`-algebra of the unitary group of an invertible matrix is the Borel
`σ`-algebra.** -/
theorem borelSpace (hA : IsUnit A) : BorelSpace (unitaryGroupOf A) := by
  have hm : BorelSpace (Matrix n n 𝕜) := inferInstanceAs (BorelSpace (n → n → 𝕜))
  refine ⟨?_⟩
  -- both structures are induced by the inclusion of the group in the space of matrices
  rw [(isClosedEmbedding_val hA).isInducing.eq_induced, borel_comap, ← hm.measurable_eq]
  exact MeasurableSpace.comap_comp

end Matrix.unitaryGroupOf

namespace TauCeti.Matrix

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- The entrywise `σ`-algebra of `U(p, q)` is the Borel `σ`-algebra. -/
instance indefiniteUnitaryGroup.instBorelSpace : BorelSpace (indefiniteUnitaryGroup p q 𝕜) :=
  Matrix.unitaryGroupOf.borelSpace isUnit_indefiniteDiagonal

/-- **The quotient `σ`-algebra of `PU(p, q)` is the Borel `σ`-algebra.** -/
instance ProjectiveIndefiniteUnitaryGroup.instBorelSpace :
    BorelSpace (ProjectiveIndefiniteUnitaryGroup p q 𝕜) :=
  have : PolishSpace (indefiniteUnitaryGroup p q 𝕜) :=
    (Matrix.unitaryGroupOf.isClosedEmbedding_val isUnit_indefiniteDiagonal).polishSpace
  QuotientGroup.borelSpace

end TauCeti.Matrix
