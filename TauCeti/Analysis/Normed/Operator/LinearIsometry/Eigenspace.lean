/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import TauCeti.LinearAlgebra.Eigenspace.ContinuousLinearMap

/-!
# Eigenspaces of linear isometries

An eigenspace of a linear isometry `U` of a complete normed space, stated for the underlying linear
map `U.toLinearMap`, is complete (`LinearIsometry.completeSpace_eigenspace`). On a Hilbert space it
therefore has an orthogonal projection.
-/

public section

namespace LinearIsometry

variable {R E : Type*} [CommRing R] [NormedAddCommGroup E] [Module R E] [ContinuousConstSMul R E]
  [CompleteSpace E]

/-- An eigenspace of a linear isometry of a complete normed space is complete. -/
instance completeSpace_eigenspace (U : E →ₗᵢ[R] E) (μ : R) :
    CompleteSpace (Module.End.eigenspace U.toLinearMap μ) :=
  ContinuousLinearMap.completeSpace_eigenspace U.toContinuousLinearMap μ

end LinearIsometry
