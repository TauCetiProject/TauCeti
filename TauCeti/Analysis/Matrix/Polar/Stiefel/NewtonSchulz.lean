/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.Polar.NewtonSchulz
public import TauCeti.Analysis.Matrix.Polar.Stiefel.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Real.Sqrt
import TauCeti.LinearAlgebra.Matrix.Gram.Stiefel

/-!
# Newton–Schulz steps at a Stiefel tangent step

Let `X` be a real matrix with orthonormal columns, let `Z` be tangent at `X`, and let
`R` be the polar factor of `X + Z`. Write `Ψ A = ½ A (3 - Aᵀ A)` for the cubic
Newton–Schulz step `Matrix.newtonSchulz`, `g(t) = (3t - t³)/2` for its scalar map, and
`tᵢ = √(1 + sᵢ²)` for the singular values of `X + Z`, where `s₀ ≥ s₁ ≥ ⋯` are the singular
values of `Z`. Since `Ψ` is the odd polynomial step with the cubic coefficients
(`Matrix.oddStep_cubicCoeffs`), its iterates act on the singular values alone:

* the Gram matrix of `Ψ^[k] (X + Z)` is the function `t ↦ (g^[k](√t))²` of `1 + Zᵀ Z`;
* the squared Frobenius distance from `Ψ^[k] (X + Z)` to `R` is `∑ᵢ (1 - g^[k](tᵢ))²`, and the
  operator-norm distance is the largest `|g^[k](tᵢ) - 1|`.

If moreover `‖Z‖_op ≤ √2`, every `tᵢ` lies in `[1, √3]`, which `g` maps into `[0, 1]`. Then
for `k ≥ 1` the iterate `Ψ^[k] (X + Z)` has operator norm at most `1`, and its errors
`eₖ(tᵢ) = 1 - g^[k](tᵢ)` against `R` are at most `e₁(tᵢ) ≤ ((2 + √3)/8) sᵢ⁴`. This gives

`‖Ψ^[k] (X + Z) - R‖_op ≤ ((2 + √3)/8) ‖Z‖_op⁴` and
`‖Ψ^[k] (X + Z) - R‖_F ≤ ((2 + √3)/8) ‖Z‖_op² ‖Z‖_F²`.

So one Newton–Schulz step replaces the polar retraction with an error of fourth order in the
step. If `‖Z‖_op < √2`, every `tᵢ` lies in `[1, √3)`, where the cubic iteration converges to
`1`, and `Ψ^[k] (X + Z)` has the same polar factor `R` as `X + Z` for every `k`. At
`‖Z‖_op = √2` some `tᵢ = √3`, which `g` sends to `0`.

## Main statements

* `Matrix.transpose_newtonSchulz_iterate_add_mul_self_of_tangent`: the Gram matrix of the
  iterates.
* `Matrix.polarFactor_newtonSchulz_iterate_add_of_tangent`: the iterates keep the polar factor.
* `Matrix.opNorm_newtonSchulz_iterate_add_le_one_of_tangent`: the iterates are contractions.
* `Matrix.frobenius_norm_newtonSchulz_iterate_add_sub_polarFactor_sq_of_tangent`,
  `Matrix.opNorm_newtonSchulz_iterate_add_sub_polarFactor_of_tangent`: the exact errors.
* `Matrix.frobenius_norm_newtonSchulz_iterate_add_sub_polarFactor_le_of_tangent`,
  `Matrix.opNorm_newtonSchulz_iterate_add_sub_polarFactor_le_of_tangent`: the quartic bounds.

## References

* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, §7.3, equations
  (7.23) and (7.24), for the polar retraction.
* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, arXiv:2409.20325,
  Appendix A, for the spectral form of the cubic Newton–Schulz iteration.
-/

public section

open scoped Matrix.Norms.Frobenius
open Set TauCeti

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) {Z : Matrix m n ℝ}

/-- If `‖Z‖_op ≤ √2`, the singular values `√(1 + sᵢ²)` of a Stiefel tangent step lie in
`[1, √3]`. -/
private lemma sqrt_one_add_sq_singularValues_mem_Icc
    (hZop : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ≤ √2) (i : ℕ) :
    √(1 + (toEuclideanLin Z).singularValues i ^ 2) ∈ Icc 1 √3 := by
  refine ⟨Real.one_le_sqrt_one_add_sq _, Real.sqrt_le_sqrt ?_⟩
  have hs := (UnitarilyInvariantSeminorm.opNorm_apply (toEuclideanLin Z) ▸
    (toEuclideanLin Z).singularValues_le_opNorm i).trans hZop
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [(toEuclideanLin Z).singularValues_nonneg i]

/-- For `k ≥ 1` and `‖Z‖_op ≤ √2`, the error `1 - g^[k](√(1 + sᵢ²))` of the cubic iteration
is nonnegative and at most `((2 + √3)/8) ‖Z‖_op² sᵢ²`. -/
private lemma one_sub_cubic_iterate_sqrt_one_add_sq_singularValues_mem_Icc
    (hZop : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ≤ √2) {k : ℕ} (hk : k ≠ 0) (i : ℕ) :
    1 - (oddScalar cubicCoeffs)^[k] √(1 + (toEuclideanLin Z).singularValues i ^ 2) ∈
      Icc 0 ((2 + √3) / 8 * ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 2 *
        (toEuclideanLin Z).singularValues i ^ 2) := by
  have ht := sqrt_one_add_sq_singularValues_mem_Icc hZop i
  have ht' : √(1 + (toEuclideanLin Z).singularValues i ^ 2) ∈ Icc 0 √3 :=
    ⟨zero_le_one.trans ht.1, ht.2⟩
  refine ⟨sub_nonneg.2 (cubic_iterate_mem_Icc ht' hk).2, ?_⟩
  refine (one_sub_cubic_iterate_le_one_sub_oddScalar ht' hk).trans <|
    (one_sub_oddScalar_cubicCoeffs_le_mul_sq_sq_sub_one ht).trans ?_
  rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, mul_assoc]
  have hs := (toEuclideanLin Z).singularValues_nonneg i
  have hsZ := UnitarilyInvariantSeminorm.opNorm_apply (toEuclideanLin Z) ▸
    (toEuclideanLin Z).singularValues_le_opNorm i
  gcongr
  rw [pow_two (_ ^ 2)]
  gcongr

/-- **The Gram matrix of the Newton–Schulz iterates at a Stiefel tangent step.** If `X` has
orthonormal columns and `Z` is tangent at `X`, the Gram matrix of `Ψ^[k] (X + Z)` is the
function `t ↦ (g^[k](√t))²` of `1 + Zᵀ Z`, taken in the continuous functional calculus, for
the cubic map `g`. No bound on the size of `Z` is needed. -/
theorem transpose_newtonSchulz_iterate_add_mul_self_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) (k : ℕ) :
    (newtonSchulz^[k] (X + Z))ᵀ * newtonSchulz^[k] (X + Z) =
      cfc (fun t ↦ ((oddScalar cubicCoeffs)^[k] √t) ^ 2) (1 + Zᵀ * Z) := by
  rw [← oddStep_cubicCoeffs, ← conjTranspose_eq_transpose_of_trivial,
    conjTranspose_oddStep_iterate_mul_self, conjTranspose_eq_transpose_of_trivial,
    X.transpose_add_mul_self_of_tangent hX hZ]

/-- **The Newton–Schulz iterates keep the polar retraction.** If `X` has orthonormal columns,
`Z` is tangent at `X` and `‖Z‖_op < √2`, then every Newton–Schulz iterate `Ψ^[k] (X + Z)` has
the same polar factor as `X + Z`. -/
theorem polarFactor_newtonSchulz_iterate_add_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZop : ‖(toEuclideanLin Z).toContinuousLinearMap‖ < √2) (k : ℕ) :
    (newtonSchulz^[k] (X + Z)).polarFactor = (X + Z).polarFactor := by
  rw [← oddStep_cubicCoeffs]
  refine polarFactor_oddStep_iterate _ _ _ fun j hj ↦ ?_
  have hjn : j < Fintype.card n := by
    by_contra h
    exact hj ((toEuclideanLin (X + Z)).singularValues_of_finrank_le (by simpa using h))
  rw [X.singularValues_toEuclideanLin_add_of_tangent hX hZ hjn]
  have h1 := Real.one_le_sqrt_one_add_sq ((toEuclideanLin Z).singularValues j)
  rcases eq_or_ne k 0 with rfl | hk
  · exact zero_lt_one.trans_le h1
  have hs := (UnitarilyInvariantSeminorm.opNorm_apply (toEuclideanLin Z) ▸
    (toEuclideanLin Z).singularValues_le_opNorm j).trans_lt hZop
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : √(1 + (toEuclideanLin Z).singularValues j ^ 2) < √3 :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith [(toEuclideanLin Z).singularValues_nonneg j])
  -- After the first step, which is positive on `(0, √3)`, the orbit does not decrease.
  have hpos := (mapsTo_oddScalar_cubicCoeffs_Ioo_zero_sqrt_three ⟨zero_lt_one.trans_le h1, ht⟩).1
  have hle := one_sub_cubic_iterate_le_one_sub_oddScalar ⟨zero_le_one.trans h1, ht.le⟩ hk
  linarith

/-- **The Newton–Schulz iterates are contractions.** If `X` has orthonormal columns, `Z` is
tangent at `X` and `‖Z‖_op ≤ √2`, then for `k ≥ 1` the iterate `Ψ^[k] (X + Z)` has Euclidean
operator norm at most `1`. -/
theorem opNorm_newtonSchulz_iterate_add_le_one_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZop : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ≤ √2) {k : ℕ} (hk : k ≠ 0) :
    ‖(toEuclideanLin (newtonSchulz^[k] (X + Z))).toContinuousLinearMap‖ ≤ 1 := by
  rw [← oddStep_cubicCoeffs, toEuclideanLin_oddStep_iterate,
    ← UnitarilyInvariantSeminorm.opNorm_apply, opNorm_oddStep_iterate]
  refine Real.iSup_le (fun i ↦ ?_) zero_le_one
  have hi : i.val < Fintype.card n := by
    simpa using i.isLt.trans_le (toEuclideanLin (X + Z)).finrank_range_le
  have ht := sqrt_one_add_sq_singularValues_mem_Icc hZop i
  rw [X.singularValues_toEuclideanLin_add_of_tangent hX hZ hi]
  have h := cubic_iterate_mem_Icc ⟨zero_le_one.trans ht.1, ht.2⟩ hk
  rw [abs_of_nonneg h.1]
  exact h.2

/-- **The Frobenius error of the Newton–Schulz iterates.** If `X` has orthonormal columns and
`Z` is tangent at `X`, the squared Frobenius distance from `Ψ^[k] (X + Z)` to the polar factor
of `X + Z` is `∑ᵢ (1 - g^[k](√(1 + sᵢ²)))²`, summed over the column dimension. -/
theorem frobenius_norm_newtonSchulz_iterate_add_sub_polarFactor_sq_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) (k : ℕ) :
    ‖newtonSchulz^[k] (X + Z) - (X + Z).polarFactor‖ ^ 2 =
      ∑ i ∈ Finset.range (Fintype.card n),
        (1 - (oddScalar cubicCoeffs)^[k] √(1 + (toEuclideanLin Z).singularValues i ^ 2)) ^ 2 := by
  have hinj := (injective_toEuclideanLin_iff _).2 (X.add_mulVec_injective_of_tangent hX hZ)
  rw [← frobenius_toEuclideanLin, map_sub, toEuclideanLin_polarFactor,
    ← oddStep_cubicCoeffs, toEuclideanLin_oddStep_iterate,
    sq_frobenius_oddStep_iterate_sub_polarFactor, LinearMap.finrank_range_of_inj hinj,
    finrank_euclideanSpace]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [X.singularValues_toEuclideanLin_add_of_tangent hX hZ (Finset.mem_range.mp hi)]
  ring

/-- **The operator-norm error of the Newton–Schulz iterates.** If `X` has orthonormal columns
and `Z` is tangent at `X`, the Euclidean operator-norm distance from `Ψ^[k] (X + Z)` to the
polar factor of `X + Z` is the largest value of `|g^[k](√(1 + sᵢ²)) - 1|` over the column
dimension. -/
theorem opNorm_newtonSchulz_iterate_add_sub_polarFactor_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) (k : ℕ) :
    ‖(toEuclideanLin (newtonSchulz^[k] (X + Z) - (X + Z).polarFactor)).toContinuousLinearMap‖ =
      ⨆ i : Fin (Fintype.card n),
        |(oddScalar cubicCoeffs)^[k] √(1 + (toEuclideanLin Z).singularValues i ^ 2) - 1| := by
  have hinj := (injective_toEuclideanLin_iff _).2 (X.add_mulVec_injective_of_tangent hX hZ)
  have hr : Module.finrank ℝ (LinearMap.range (toEuclideanLin (X + Z))) = Fintype.card n := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace]
  rw [map_sub, toEuclideanLin_polarFactor, ← oddStep_cubicCoeffs,
    toEuclideanLin_oddStep_iterate, ← UnitarilyInvariantSeminorm.opNorm_apply,
    opNorm_oddStep_iterate_sub_polarFactor, ← (finCongr hr).symm.iSup_comp]
  refine iSup_congr fun i ↦ ?_
  rw [finCongr_symm_apply_coe, X.singularValues_toEuclideanLin_add_of_tangent hX hZ i.isLt]

/-- **The quartic operator-norm bound for Newton–Schulz in place of the polar retraction.**
If `X` has orthonormal columns, `Z` is tangent at `X` and `‖Z‖_op ≤ √2`, then for `k ≥ 1` the
iterate `Ψ^[k] (X + Z)` lies within `((2 + √3)/8) ‖Z‖_op⁴` of the polar factor of `X + Z` in
Euclidean operator norm. -/
theorem opNorm_newtonSchulz_iterate_add_sub_polarFactor_le_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZop : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ≤ √2) {k : ℕ} (hk : k ≠ 0) :
    ‖(toEuclideanLin (newtonSchulz^[k] (X + Z) - (X + Z).polarFactor)).toContinuousLinearMap‖ ≤
      (2 + √3) / 8 * ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 4 := by
  rw [X.opNorm_newtonSchulz_iterate_add_sub_polarFactor_of_tangent hX hZ]
  refine Real.iSup_le (fun i ↦ ?_) (by positivity)
  have h := one_sub_cubic_iterate_sqrt_one_add_sq_singularValues_mem_Icc hZop hk i
  rw [abs_sub_comm, abs_of_nonneg h.1]
  refine h.2.trans ?_
  have hs := (toEuclideanLin Z).singularValues_nonneg i
  have hsZ := UnitarilyInvariantSeminorm.opNorm_apply (toEuclideanLin Z) ▸
    (toEuclideanLin Z).singularValues_le_opNorm i
  rw [show ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 4 =
    ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 2 * ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 2
    by ring, ← mul_assoc]
  gcongr

/-- **The quartic Frobenius bound for Newton–Schulz in place of the polar retraction.** If `X`
has orthonormal columns, `Z` is tangent at `X` and `‖Z‖_op ≤ √2`, then for `k ≥ 1` the iterate
`Ψ^[k] (X + Z)` lies within `((2 + √3)/8) ‖Z‖_op² ‖Z‖_F²` of the polar factor of `X + Z` in
Frobenius norm. -/
theorem frobenius_norm_newtonSchulz_iterate_add_sub_polarFactor_le_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZop : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ≤ √2) {k : ℕ} (hk : k ≠ 0) :
    ‖newtonSchulz^[k] (X + Z) - (X + Z).polarFactor‖ ≤
      (2 + √3) / 8 * ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 2 * ‖Z‖ ^ 2 := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [X.frobenius_norm_newtonSchulz_iterate_add_sub_polarFactor_sq_of_tangent hX hZ,
    Z.frobenius_norm_sq_eq_sum_sq_singularValues_of_min_le (min_le_right _ _),
    Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
    (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by positivity)
  have h := one_sub_cubic_iterate_sqrt_one_add_sq_singularValues_mem_Icc hZop hk i
  exact pow_le_pow_left₀ h.1 h.2 2

end Matrix
