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
import TauCeti.LinearAlgebra.BilinearForm.SelfAdjoint

/-!
# Dimensions of the self-adjoint and skew-adjoint operators

On a real inner product space `E` of finite dimension `n`, the self-adjoint operators form a real
vector space of dimension `n (n + 1) / 2`, and the skew-adjoint operators one of dimension
`n (n - 1) / 2`, the binomial coefficient `n.choose 2`. The latter is the space of infinitesimal
rotations of `E`. Both are cases of the counts for a symmetric bilinear form,
`LinearMap.BilinForm.finrank_selfAdjointSubmodule` and
`LinearMap.BilinForm.finrank_skewAdjointSubmodule`.

## Main results

* `TauCeti.finrank_selfAdjoint_continuousLinearMap`: the self-adjoint operators have dimension
  `n (n + 1) / 2`.
* `TauCeti.finrank_skewAdjoint_continuousLinearMap`: the skew-adjoint operators have dimension
  `n.choose 2`.
-/

public section

open Module

namespace TauCeti

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The self-adjoint operators on a real inner product space of dimension `n` form a real vector
space of dimension `n (n + 1) / 2`. -/
theorem finrank_selfAdjoint_continuousLinearMap :
    finrank ℝ (selfAdjoint.submodule ℝ (E →L[ℝ] E)) = finrank ℝ E * (finrank ℝ E + 1) / 2 := by
  rw [← LinearMap.BilinForm.finrank_selfAdjointSubmodule isSymm_innerₗ
    (nondegenerate_inner (E := E))]
  refine (LinearEquiv.ofSubmodules LinearMap.toContinuousLinearMap _ _ ?_).finrank_eq.symm
  ext A
  -- Both conditions say that `⟪A x, y⟫ = ⟪x, A y⟫` for all `x` and `y`.
  rw [Submodule.mem_map_equiv, LinearMap.mem_selfAdjointSubmodule, LinearMap.IsSelfAdjoint,
    LinearMap.isAdjointPair_iff_comp_eq_compl₂, ← Submodule.mem_toAddSubgroup,
    selfAdjoint.toAddSubgroup_submodule, selfAdjoint.mem_iff, ← isSelfAdjoint_iff,
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, LinearMap.IsSymmetric, LinearMap.ext_iff₂]
  simp

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The skew-adjoint operators on a real inner product space of dimension `n` form a real vector
space of dimension `n (n - 1) / 2`. -/
theorem finrank_skewAdjoint_continuousLinearMap :
    finrank ℝ (skewAdjoint.submodule ℝ (E →L[ℝ] E)) = (finrank ℝ E).choose 2 := by
  rw [← LinearMap.BilinForm.finrank_skewAdjointSubmodule (bijective_innerₗ (E := E))
      (isSymm_innerₗ (E := E)),
    ← skewAdjointLieSubalgebra_toSubmodule, ← skewAdjoint.toSubmodule_lieSubalgebra]
  -- A Lie subalgebra and its underlying submodule have the same elements and module structure.
  exact (ContinuousLinearMap.skewAdjointLieSubalgebraInnerₗEquiv E).toLinearEquiv.finrank_eq

end TauCeti
