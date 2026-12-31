/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.GelfandInvariant.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.Alternating

/-!
# The matrix-unit relations in the enveloping algebra of `gl n`

The matrix `TauCeti.glGeneratorMatrix` of matrix-unit generators of `U(gl n)` satisfies the
matrix-unit commutator relations `Matrix.HasMatrixUnitLieRelations`. Hence the identities for
quantum minors of a family satisfying these relations hold in `U(gl n)`.

## Main results

* `TauCeti.hasMatrixUnitLieRelations_glGeneratorMatrix`: the matrix-unit relations for the
  generators of `U(gl n)`.
-/

public section

open Matrix UniversalEnvelopingAlgebra

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The matrix-unit generators of `U(gl n)` satisfy the matrix-unit relations. -/
theorem hasMatrixUnitLieRelations_glGeneratorMatrix (K : Type*) [CommRing K] (n : Type*)
    [Fintype n] [DecidableEq n] : (glGeneratorMatrix K n).HasMatrixUnitLieRelations := by
  have h := (hasMatrixUnitLieRelations_single (ι := n) K).map_of_commutator (ι K) fun X Y ↦ by
    simpa only [LieRing.of_associative_ring_bracket] using (ι K).map_lie X Y
  convert h using 1
  ext i j
  simp only [glGeneratorMatrix_apply, map_apply, of_apply]

end TauCeti
