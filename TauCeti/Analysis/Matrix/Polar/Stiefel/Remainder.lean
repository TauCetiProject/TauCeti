/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.Polar.Stiefel.Basic
import TauCeti.Analysis.InnerProductSpace.Polar.FunctionOfModulus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.Real.Sqrt
import TauCeti.LinearAlgebra.Matrix.Gram.Stiefel

/-!
# Quadratic remainder of the Stiefel polar retraction

At a matrix `X` with orthonormal columns, the polar retraction of a tangent step `Z`
differs from the straight step `X + Z` by at most half the squared norm of `Z`,
both in Frobenius norm and in Euclidean operator norm. No step-size restriction is
needed. The Frobenius estimate controls the first-order error when pulling a smooth
cost back to the tangent space.

The polar retraction is as in N. Boumal, *An Introduction to Optimization on Smooth
Manifolds*, §7.3, (7.24). Writing `A = X + Z` and `U` for its polar factor, we
factor `A - U` as `U (|A| - 1)`. The eigenvalues of `|A| - 1` are exactly
`√(1 + σᵢ(Z)²) - 1`.
-/

public section

open scoped Matrix.Norms.Frobenius
open TauCeti

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) {Z : Matrix m n ℝ}

/-- The squared Frobenius distance from the polar retraction to the straight step
is the sum of the squared excesses of the step's singular values over one. -/
theorem frobenius_norm_polarFactor_add_sub_sub_sq_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    ‖(X + Z).polarFactor - X - Z‖ ^ 2 =
      ∑ i ∈ Finset.range (Fintype.card n),
        (√(1 + (toEuclideanLin Z).singularValues i ^ 2) - 1) ^ 2 := by
  have hinj := (injective_toEuclideanLin_iff _).2 (X.add_mulVec_injective_of_tangent hX hZ)
  rw [← sub_add_eq_sub_sub, norm_sub_rev, ← frobenius_toEuclideanLin, map_sub,
    toEuclideanLin_polarFactor]
  rw [LinearMap.sub_polarFactor_eq_polarFactor_comp_cfc,
    LinearMap.sq_frobenius_polarFactor_comp_cfc, LinearMap.finrank_range_of_inj hinj,
    finrank_euclideanSpace]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [X.singularValues_toEuclideanLin_add_of_tangent hX hZ (Finset.mem_range.mp hi)]

/-- The Frobenius error of the polar retraction relative to the straight step is
at most half the squared Frobenius norm of the tangent vector. -/
theorem frobenius_norm_polarFactor_add_sub_sub_le_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    ‖(X + Z).polarFactor - X - Z‖ ≤ ‖Z‖ ^ 2 / 2 := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [X.frobenius_norm_polarFactor_add_sub_sub_sq_of_tangent hX hZ,
    Z.frobenius_norm_sq_eq_sum_sq_singularValues_of_min_le (min_le_right _ _),
    Finset.sum_div]
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
    (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ by positivity)
  refine pow_le_pow_left₀ ?_ (Real.sqrt_one_add_sq_sub_one_le_sq_div_two _) 2
  exact sub_nonneg.mpr (Real.one_le_sqrt_one_add_sq _)

/-- The Euclidean operator-norm error of the polar retraction relative to the straight
step is at most half the squared operator norm of the tangent vector. -/
theorem opNorm_polarFactor_add_sub_sub_le_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    ‖(toEuclideanLin ((X + Z).polarFactor - X - Z)).toContinuousLinearMap‖ ≤
      ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 2 / 2 := by
  rw [← sub_add_eq_sub_sub, map_sub, toEuclideanLin_polarFactor,
    ← UnitarilyInvariantSeminorm.opNorm_apply, ← neg_sub, map_neg_eq_map]
  rw [LinearMap.sub_polarFactor_eq_polarFactor_comp_cfc, LinearMap.opNorm_polarFactor_comp_cfc]
  refine Real.iSup_le (fun i ↦ ?_) (by positivity)
  have hi : i.val < Fintype.card n := by
    simpa using i.isLt.trans_le (toEuclideanLin (X + Z)).finrank_range_le
  rw [abs_of_nonneg (sub_nonneg.mpr (X.one_le_singularValues_toEuclideanLin_add_of_tangent
    hX hZ hi)), X.singularValues_toEuclideanLin_add_of_tangent hX hZ hi]
  refine (Real.sqrt_one_add_sq_sub_one_le_sq_div_two _).trans ?_
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ((toEuclideanLin Z).singularValues_nonneg _)
    ((toEuclideanLin Z).singularValues_antitone (Nat.zero_le _)) 2) (by norm_num)

end Matrix
