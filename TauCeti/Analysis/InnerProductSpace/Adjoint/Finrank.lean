/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.LinearAlgebra.BilinearForm.ExteriorSquare

/-!
# The dimension of the space of skew-adjoint operators

On a real inner product space `E` of finite dimension `n`, the skew-adjoint operators form a real
vector space of dimension `n (n - 1) / 2`, the binomial coefficient `n.choose 2`. It is the space of
infinitesimal rotations of `E`. This is a case of the count for a symmetric bilinear form,
`LinearMap.BilinForm.finrank_skewAdjointSubmodule`.

## Main results

* `TauCeti.finrank_skewAdjoint_continuousLinearMap`: the skew-adjoint operators have dimension
  `n.choose 2`.
-/

public section

open Module

namespace TauCeti

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The skew-adjoint operators on a real inner product space of dimension `n` form a real vector
space of dimension `n (n - 1) / 2`. -/
theorem finrank_skewAdjoint_continuousLinearMap :
    finrank ℝ (skewAdjoint.submodule ℝ (E →L[ℝ] E)) = (finrank ℝ E).choose 2 := by
  rw [← LinearMap.BilinForm.finrank_skewAdjointSubmodule (bijective_innerₗ (E := E))
      (isSymm_innerₗ (E := E)) (IsRegular.of_ne_zero two_ne_zero).left,
    ← skewAdjointLieSubalgebra_toSubmodule, ← skewAdjoint.toSubmodule_lieSubalgebra]
  -- A Lie subalgebra and its underlying submodule have the same elements and module structure.
  exact (ContinuousLinearMap.skewAdjointLieSubalgebraInnerₗEquiv E).toLinearEquiv.finrank_eq

end TauCeti
