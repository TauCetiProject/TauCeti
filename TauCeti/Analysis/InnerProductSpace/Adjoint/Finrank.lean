/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.LinearAlgebra.BilinearForm.SelfAdjoint

/-!
# Dimensions of the self-adjoint and skew-adjoint operators

On a real inner product space `E` of finite dimension `n`, the self-adjoint operators form a real
vector space of dimension `n (n + 1) / 2`, and the skew-adjoint operators one of dimension
`n (n - 1) / 2`, the binomial coefficient `n.choose 2`. The latter is the space of infinitesimal
rotations of `E`.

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

/-- The skew-adjoint operators on a real inner product space of dimension `n` form a real vector
space of dimension `n (n - 1) / 2`. -/
theorem finrank_skewAdjoint_continuousLinearMap :
    finrank ℝ (skewAdjoint.submodule ℝ (E →L[ℝ] E)) = (finrank ℝ E).choose 2 := by
  -- `StarModule.decomposeProdAdjoint` is stated for the additive subgroups `selfAdjoint` and
  -- `skewAdjoint`. The submodules have the same carriers and the same module structure, so their
  -- finiteness instances apply to the subgroups.
  have : Module.Finite ℝ (selfAdjoint (E →L[ℝ] E)) :=
    inferInstanceAs (Module.Finite ℝ (selfAdjoint.submodule ℝ (E →L[ℝ] E)))
  have : Module.Finite ℝ (skewAdjoint (E →L[ℝ] E)) :=
    inferInstanceAs (Module.Finite ℝ (skewAdjoint.submodule ℝ (E →L[ℝ] E)))
  -- Every operator is uniquely the sum of a self-adjoint and a skew-adjoint one.
  have h : finrank ℝ (E →L[ℝ] E) = finrank ℝ (selfAdjoint.submodule ℝ (E →L[ℝ] E)) +
      finrank ℝ (skewAdjoint.submodule ℝ (E →L[ℝ] E)) :=
    (StarModule.decomposeProdAdjoint ℝ (E →L[ℝ] E)).finrank_eq.trans finrank_prod
  rw [finrank_selfAdjoint_continuousLinearMap,
    ← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := E)).finrank_eq,
    finrank_linearMap] at h
  generalize finrank ℝ E = n at h ⊢
  rw [Nat.choose_two_right]
  have h1 := Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
  have h2 := Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
  rcases n with _ | n
  · simpa using h.symm
  · simp only [Nat.add_sub_cancel] at h1 h2 ⊢
    nlinarith

end TauCeti
