/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.Polar.NewtonSchulz
public import TauCeti.Analysis.Matrix.Polar.Stiefel.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.Real.Sqrt
import TauCeti.LinearAlgebra.Matrix.Gram.Stiefel

/-!
# Newton–Schulz iterates at a Stiefel tangent step

Let `X` be a real matrix with orthonormal columns, `Z` tangent at `X` (`Xᵀ Z + Zᵀ X = 0`), and
`R` the polar factor of `X + Z`, the polar retraction of `Z`. The cubic Newton–Schulz step
`Ψ A = ½ A (3 - Aᵀ A)` (`Matrix.newtonSchulz`) uses only matrix products. This file compares its
iterates `Ψ^[k] (X + Z)` with `R`.

The singular values of `X + Z` are `tᵢ = √(1 + sᵢ²)`, where `sᵢ` are those of `Z`, so they lie
in `[1, √3]` once `‖Z‖_op ≤ √2`. On matrices the step `Ψ` is the odd polynomial step with the
cubic coefficients (`Matrix.oddStep_cubicCoeffs`), so it acts on the singular values through the
scalar map `g(t) = (3t - t³)/2`, which sends `[1, √3]` into `[0, 1]`. Hence:

* the Gram matrix of `Ψ^[k] (X + Z)` is the function `t ↦ (g^[k](√t))²` of `1 + Zᵀ Z`;
* if `‖Z‖_op < √2`, every iterate has the polar factor `R` and full column rank, and the bound is
  sharp: if `‖Z‖_op = √2`, then `Ψ (X + Z)` loses rank, because `g(√3) = 0`;
* if `‖Z‖_op ≤ √2`, every iterate after the first has operator norm at most `1`;
* the errors are `‖Ψ^[k] (X + Z) - R‖_F² = ∑ᵢ (g^[k](tᵢ) - 1)²` and
  `‖Ψ^[k] (X + Z) - R‖_op = maxᵢ |g^[k](tᵢ) - 1|`, for every `k` and without any bound on `Z`;
* if `‖Z‖_op ≤ √2` and `k ≥ 1`, then `|g^[k](tᵢ) - 1| ≤ ((2 + √3)/8) sᵢ⁴`, which gives
  `‖Ψ^[k] (X + Z) - R‖_F ≤ ((2 + √3)/8) ‖Z‖_op² ‖Z‖_F²` and
  `‖Ψ^[k] (X + Z) - R‖_op ≤ ((2 + √3)/8) ‖Z‖_op⁴`.

So one Newton–Schulz step can replace the polar retraction at the cost of a quartic error in the
step. Operator norms are written `‖(toEuclideanLin A).toContinuousLinearMap‖`; `‖A‖` is the
Frobenius norm.

## References

* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, §7.3, (7.23) and (7.24), for
  the polar retraction.
* Y. Su and W. Huang, *An inexact Riemannian gradient descent algorithm on the Stiefel manifold
  with one Newton–Schulz iteration*, arXiv:2608.22774v1, for the use of one Newton–Schulz step in
  place of the polar retraction.
-/

public section

open scoped Matrix.Norms.Frobenius
open TauCeti

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) {Z : Matrix m n ℝ}

/-- The singular values of a Stiefel tangent step below the column dimension are at most
`√(1 + ‖Z‖_op²)`. -/
private theorem singularValues_toEuclideanLin_add_le_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) {i : ℕ} (hi : i < Fintype.card n) :
    (toEuclideanLin (X + Z)).singularValues i ≤
      √(1 + ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 2) := by
  rw [X.singularValues_toEuclideanLin_add_of_tangent hX hZ hi,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  gcongr
  · exact (toEuclideanLin Z).singularValues_nonneg i
  · exact (toEuclideanLin Z).singularValues_antitone (Nat.zero_le i)

/-- The singular values of a Stiefel tangent step below the column dimension lie in `[1, √3]`
when `‖Z‖_op ≤ √2`. -/
private theorem singularValues_toEuclideanLin_add_mem_Icc_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZ2 : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ≤ √2) {i : ℕ}
    (hi : i < Fintype.card n) :
    (toEuclideanLin (X + Z)).singularValues i ∈ Set.Icc 1 √3 := by
  refine ⟨X.one_le_singularValues_toEuclideanLin_add_of_tangent hX hZ hi,
    (X.singularValues_toEuclideanLin_add_le_of_tangent hX hZ hi).trans (Real.sqrt_le_sqrt ?_)⟩
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hZ2 2
  rw [Real.sq_sqrt zero_le_two] at h2
  linarith

/-- The singular values of a Stiefel tangent step below the column dimension lie in `[1, √3)`
when `‖Z‖_op < √2`. -/
private theorem singularValues_toEuclideanLin_add_mem_Ico_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZ2 : ‖(toEuclideanLin Z).toContinuousLinearMap‖ < √2) {i : ℕ}
    (hi : i < Fintype.card n) :
    (toEuclideanLin (X + Z)).singularValues i ∈ Set.Ico 1 √3 := by
  refine ⟨X.one_le_singularValues_toEuclideanLin_add_of_tangent hX hZ hi,
    (X.singularValues_toEuclideanLin_add_le_of_tangent hX hZ hi).trans_lt
      (Real.sqrt_lt_sqrt (by positivity) ?_)⟩
  have h2 := pow_lt_pow_left₀ hZ2 (norm_nonneg _) two_ne_zero
  rw [Real.sq_sqrt zero_le_two] at h2
  linarith

/-- The Gram matrix of the `k`-th Newton–Schulz iterate of a Stiefel tangent step is the function
`t ↦ (g^[k](√t))²` of `1 + Zᵀ Z`, for the cubic map `g(t) = (3t - t³)/2`. -/
theorem transpose_newtonSchulz_iterate_add_mul_self_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) (k : ℕ) :
    (newtonSchulz^[k] (X + Z))ᵀ * newtonSchulz^[k] (X + Z) =
      cfc (fun t ↦ ((oddScalar cubicCoeffs)^[k] √t) ^ 2) (1 + Zᵀ * Z) := by
  rw [← oddStep_cubicCoeffs, ← X.transpose_add_mul_self_of_tangent hX hZ,
    ← conjTranspose_eq_transpose_of_trivial, ← conjTranspose_eq_transpose_of_trivial]
  exact conjTranspose_oddStep_iterate_mul_self _ k _

/-- **The Newton–Schulz iterates keep the polar retraction.** If `X` has orthonormal columns, `Z`
is tangent at `X` and `‖Z‖_op < √2`, then every Newton–Schulz iterate of `X + Z` has the same
polar factor as `X + Z`. -/
theorem polarFactor_newtonSchulz_iterate_add_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZ2 : ‖(toEuclideanLin Z).toContinuousLinearMap‖ < √2) (k : ℕ) :
    (newtonSchulz^[k] (X + Z)).polarFactor = (X + Z).polarFactor := by
  rw [← oddStep_cubicCoeffs]
  refine polarFactor_oddStep_iterate _ k _ fun j hj ↦ cubic_iterate_pos ?_ k
  refine X.singularValues_toEuclideanLin_add_mem_Ico_of_tangent hX hZ hZ2 ?_
  by_contra hjn
  exact hj (LinearMap.singularValues_of_finrank_le _ (by simpa using hjn))

/-- If `X` has orthonormal columns, `Z` is tangent at `X` and `‖Z‖_op < √2`, then every
Newton–Schulz iterate of `X + Z` has full column rank. -/
theorem mulVec_injective_newtonSchulz_iterate_add_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZ2 : ‖(toEuclideanLin Z).toContinuousLinearMap‖ < √2) (k : ℕ) :
    Function.Injective (newtonSchulz^[k] (X + Z)).mulVec := by
  rw [← injective_toEuclideanLin_iff, ← LinearMap.ker_eq_bot, ← LinearMap.ker_polarFactor,
    ← toEuclideanLin_polarFactor, X.polarFactor_newtonSchulz_iterate_add_of_tangent hX hZ hZ2,
    toEuclideanLin_polarFactor, LinearMap.ker_polarFactor, LinearMap.ker_eq_bot,
    injective_toEuclideanLin_iff]
  exact X.add_mulVec_injective_of_tangent hX hZ

/-- The bound `‖Z‖_op < √2` of `Matrix.polarFactor_newtonSchulz_iterate_add_of_tangent` and
`Matrix.mulVec_injective_newtonSchulz_iterate_add_of_tangent` is sharp: if `‖Z‖_op = √2`, then
`X + Z` has the singular value `√3`, which the cubic map `g` sends to `0`, and one Newton–Schulz
step of `X + Z` loses rank. -/
theorem not_injective_mulVec_newtonSchulz_add_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZ2 : ‖(toEuclideanLin Z).toContinuousLinearMap‖ = √2) :
    ¬ Function.Injective (newtonSchulz (X + Z)).mulVec := by
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero] at hZ2
  have hcard : 0 < Fintype.card n := by
    by_contra h
    rw [LinearMap.singularValues_of_finrank_le _ (by simp_all)] at hZ2
    exact (Real.sqrt_pos.2 two_pos).ne hZ2
  have hH := isHermitian_conjTranspose_mul_self Z
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  set v := ⇑(hH.eigenvectorBasis (e ⟨0, hcard⟩))
  have hval : hH.eigenvalues (e ⟨0, hcard⟩) = 2 := by
    rw [IsHermitian.eigenvalues, Equiv.symm_apply_apply,
      eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues]
    simp [hZ2]
  have hv : (Zᴴ * Z) *ᵥ v = (2 : ℝ) • v := by
    rw [← hval]
    exact hH.mulVec_eigenvectorBasis (e ⟨0, hcard⟩)
  have hv0 : v ≠ 0 := by
    simpa only [v, ne_eq, WithLp.ofLp_eq_zero] using
      hH.eigenvectorBasis.orthonormal.ne_zero (e ⟨0, hcard⟩)
  have h3 : (3 - (1 + Zᵀ * Z)) *ᵥ v = 0 := by
    rw [← conjTranspose_eq_transpose_of_trivial Z, sub_mulVec, add_mulVec, one_mulVec, hv,
      ofNat_mulVec]
    module
  have hΨ : newtonSchulz (X + Z) *ᵥ v = 0 := by
    rw [newtonSchulz_def, X.transpose_add_mul_self_of_tangent hX hZ, smul_mulVec,
      ← mulVec_mulVec, h3, mulVec_zero, smul_zero]
  exact fun hinj ↦ hv0 (hinj (hΨ.trans (mulVec_zero _).symm))

/-- If `X` has orthonormal columns, `Z` is tangent at `X` and `‖Z‖_op ≤ √2`, then every
Newton–Schulz iterate of `X + Z` after the first has operator norm at most `1`. -/
theorem opNorm_newtonSchulz_iterate_add_le_one_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZ2 : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ≤ √2) {k : ℕ} (hk : k ≠ 0) :
    ‖(toEuclideanLin (newtonSchulz^[k] (X + Z))).toContinuousLinearMap‖ ≤ 1 := by
  rw [← oddStep_cubicCoeffs, toEuclideanLin_oddStep_iterate,
    ← UnitarilyInvariantSeminorm.opNorm_apply, opNorm_oddStep_iterate]
  refine Real.iSup_le (fun i ↦ ?_) zero_le_one
  have hi : i.val < Fintype.card n := by
    simpa using i.isLt.trans_le (toEuclideanLin (X + Z)).finrank_range_le
  have h := cubic_iterate_mem_Icc
    (X.singularValues_toEuclideanLin_add_mem_Icc_of_tangent hX hZ hZ2 hi) hk
  have h0 := (mapsTo_oddScalar_cubicCoeffs_Icc_one_sqrt_three
    (X.singularValues_toEuclideanLin_add_mem_Icc_of_tangent hX hZ hZ2 hi)).1
  exact abs_le.2 ⟨by linarith [h.1], h.2⟩

/-- **Frobenius error of the Newton–Schulz iterates at a Stiefel tangent step.** The squared
Frobenius distance of the `k`-th iterate from the polar retraction is
`∑ᵢ (g^[k](√(1 + sᵢ²)) - 1)²`, the sum over the column indices, where `sᵢ` are the singular
values of `Z`. -/
theorem frobenius_norm_newtonSchulz_iterate_add_sub_polarFactor_sq_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) (k : ℕ) :
    ‖newtonSchulz^[k] (X + Z) - (X + Z).polarFactor‖ ^ 2 =
      ∑ i ∈ Finset.range (Fintype.card n),
        ((oddScalar cubicCoeffs)^[k] √(1 + (toEuclideanLin Z).singularValues i ^ 2) - 1) ^ 2 := by
  have hinj := (injective_toEuclideanLin_iff _).2 (X.add_mulVec_injective_of_tangent hX hZ)
  rw [← frobenius_toEuclideanLin, map_sub, toEuclideanLin_polarFactor, ← oddStep_cubicCoeffs,
    toEuclideanLin_oddStep_iterate, sq_frobenius_oddStep_iterate_sub_polarFactor,
    LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [X.singularValues_toEuclideanLin_add_of_tangent hX hZ (Finset.mem_range.mp hi)]

/-- **Operator-norm error of the Newton–Schulz iterates at a Stiefel tangent step.** The
operator-norm distance of the `k`-th iterate from the polar retraction is the largest value of
`|g^[k](√(1 + sᵢ²)) - 1|` over the column indices, where `sᵢ` are the singular values of `Z`. -/
theorem opNorm_newtonSchulz_iterate_add_sub_polarFactor_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) (k : ℕ) :
    ‖(toEuclideanLin (newtonSchulz^[k] (X + Z) - (X + Z).polarFactor)).toContinuousLinearMap‖ =
      ⨆ i : Fin (Fintype.card n),
        |(oddScalar cubicCoeffs)^[k] √(1 + (toEuclideanLin Z).singularValues i ^ 2) - 1| := by
  have hinj := (injective_toEuclideanLin_iff _).2 (X.add_mulVec_injective_of_tangent hX hZ)
  have hrank : Module.finrank ℝ (LinearMap.range (toEuclideanLin (X + Z))) = Fintype.card n := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace]
  rw [map_sub, toEuclideanLin_polarFactor, ← oddStep_cubicCoeffs, toEuclideanLin_oddStep_iterate,
    ← UnitarilyInvariantSeminorm.opNorm_apply, opNorm_oddStep_iterate_sub_polarFactor,
    ← (finCongr hrank).symm.iSup_comp]
  refine iSup_congr fun i ↦ ?_
  rw [finCongr_symm_apply_coe, X.singularValues_toEuclideanLin_add_of_tangent hX hZ i.isLt]

/-- If `X` has orthonormal columns, `Z` is tangent at `X` and `‖Z‖_op ≤ √2`, then each term of
the error of a Newton–Schulz iterate after the first is at most `((2 + √3)/8) sᵢ⁴`. -/
private theorem abs_cubic_iterate_singularValues_add_sub_one_le_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZ2 : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ≤ √2) {k : ℕ} (hk : k ≠ 0) {i : ℕ}
    (hi : i < Fintype.card n) :
    |(oddScalar cubicCoeffs)^[k] √(1 + (toEuclideanLin Z).singularValues i ^ 2) - 1| ≤
      (2 + √3) / 8 * (toEuclideanLin Z).singularValues i ^ 4 := by
  have h := X.singularValues_toEuclideanLin_add_mem_Icc_of_tangent hX hZ hZ2 hi
  rw [X.singularValues_toEuclideanLin_add_of_tangent hX hZ hi] at h
  refine (abs_cubic_iterate_sub_one_le h hk).trans_eq ?_
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- **The quartic Frobenius error of the Newton–Schulz iterates.** If `X` has orthonormal
columns, `Z` is tangent at `X`, `‖Z‖_op ≤ √2` and `k ≥ 1`, then the `k`-th Newton–Schulz iterate
of `X + Z` is within `((2 + √3)/8) ‖Z‖_op² ‖Z‖_F²` of the polar retraction in Frobenius
norm. -/
theorem frobenius_norm_newtonSchulz_iterate_add_sub_polarFactor_le_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZ2 : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ≤ √2) {k : ℕ} (hk : k ≠ 0) :
    ‖newtonSchulz^[k] (X + Z) - (X + Z).polarFactor‖ ≤
      (2 + √3) / 8 * ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 2 * ‖Z‖ ^ 2 := by
  set s := (toEuclideanLin Z).singularValues
  have hs0 : ‖(toEuclideanLin Z).toContinuousLinearMap‖ = s 0 :=
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [X.frobenius_norm_newtonSchulz_iterate_add_sub_polarFactor_sq_of_tangent hX hZ,
    Z.frobenius_norm_sq_eq_sum_sq_singularValues_of_min_le (min_le_right _ _), hs0]
  calc ∑ i ∈ Finset.range (Fintype.card n),
          ((oddScalar cubicCoeffs)^[k] √(1 + s i ^ 2) - 1) ^ 2
      ≤ ∑ i ∈ Finset.range (Fintype.card n), ((2 + √3) / 8) ^ 2 * s 0 ^ 4 * (s i ^ 2) ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        have h := X.abs_cubic_iterate_singularValues_add_sub_one_le_of_tangent hX hZ hZ2 hk hi'
        have hsi : s i ^ 4 ≤ s 0 ^ 4 :=
          pow_le_pow_left₀ ((toEuclideanLin Z).singularValues_nonneg i)
            ((toEuclideanLin Z).singularValues_antitone (Nat.zero_le i)) 4
        rw [← sq_abs]
        calc |(oddScalar cubicCoeffs)^[k] √(1 + s i ^ 2) - 1| ^ 2
            ≤ ((2 + √3) / 8 * s i ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
          _ = ((2 + √3) / 8) ^ 2 * s i ^ 4 * (s i ^ 2) ^ 2 := by ring
          _ ≤ ((2 + √3) / 8) ^ 2 * s 0 ^ 4 * (s i ^ 2) ^ 2 := by gcongr
    _ = ((2 + √3) / 8) ^ 2 * s 0 ^ 4 * ∑ i ∈ Finset.range (Fintype.card n), (s i ^ 2) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ ((2 + √3) / 8) ^ 2 * s 0 ^ 4 * (∑ i ∈ Finset.range (Fintype.card n), s i ^ 2) ^ 2 := by
        gcongr
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ by positivity
    _ = _ := by ring

/-- **The quartic operator-norm error of the Newton–Schulz iterates.** If `X` has orthonormal
columns, `Z` is tangent at `X`, `‖Z‖_op ≤ √2` and `k ≥ 1`, then the `k`-th Newton–Schulz iterate
of `X + Z` is within `((2 + √3)/8) ‖Z‖_op⁴` of the polar retraction in operator norm. -/
theorem opNorm_newtonSchulz_iterate_add_sub_polarFactor_le_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZ2 : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ≤ √2) {k : ℕ} (hk : k ≠ 0) :
    ‖(toEuclideanLin (newtonSchulz^[k] (X + Z) - (X + Z).polarFactor)).toContinuousLinearMap‖ ≤
      (2 + √3) / 8 * ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 4 := by
  rw [X.opNorm_newtonSchulz_iterate_add_sub_polarFactor_of_tangent hX hZ,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  refine Real.iSup_le (fun i ↦ ?_) (by positivity)
  refine (X.abs_cubic_iterate_singularValues_add_sub_one_le_of_tangent hX hZ hZ2 hk i.isLt).trans ?_
  gcongr
  · exact (toEuclideanLin Z).singularValues_nonneg _
  · exact (toEuclideanLin Z).singularValues_antitone (Nat.zero_le _)

end Matrix
