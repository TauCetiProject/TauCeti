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
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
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

If `‖Z‖_op ≤ √3`, then `‖X + Z‖_op ≤ 2` and for `k ≥ 1` the iterate `Ψ^[k] (X + Z)` has operator
norm at most `1`. If moreover `‖Z‖_op ≤ √2`, every `tᵢ` lies in `[1, √3]`, which `g` maps into
`[0, 1]`. Then for `k ≥ 1` the errors `eₖ(tᵢ) = 1 - g^[k](tᵢ)` of `Ψ^[k] (X + Z)` against `R` are
at most `e₁(tᵢ) ≤ (3/8) sᵢ⁴`. This gives

`‖Ψ^[k] (X + Z) - R‖_op ≤ (3/8) ‖Z‖_op⁴` and
`‖Ψ^[k] (X + Z) - R‖_F ≤ (3/8) ‖Z‖_op² ‖Z‖_F²`.

So one Newton–Schulz step replaces the polar retraction with an error of fourth order in the
step. If `‖Z‖_op < √2`, every `tᵢ` lies in `[1, √3)`, where the cubic iteration converges to
`1`, and `Ψ^[k] (X + Z)` has full column rank and the same polar factor `R` as `X + Z` for every
`k`. This bound is sharp: at `‖Z‖_op = √2` some `tᵢ = √3`, which `g` sends to its fixed point `0`,
so `Ψ^[k] (X + Z)` loses rank for every `k ≥ 1`.

## Main statements

* `Matrix.transpose_newtonSchulz_iterate_add_mul_self_of_tangent`: the Gram matrix of the
  iterates.
* `Matrix.polarFactor_newtonSchulz_iterate_add_of_tangent`: the iterates keep the polar factor.
* `Matrix.newtonSchulz_iterate_add_mulVec_injective_of_tangent`,
  `Matrix.not_newtonSchulz_iterate_add_mulVec_injective_of_tangent_of_opNorm_eq_sqrt_two`: the
  iterates have full column rank if `‖Z‖_op < √2`, and lose rank after the first step if
  `‖Z‖_op = √2`.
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
* Y. Su and W. Huang, *An inexact Riemannian gradient descent algorithm on the Stiefel manifold
  with one Newton–Schulz iteration*, arXiv:2608.22774v1, for the use of one Newton–Schulz step in
  place of the polar retraction.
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
is nonnegative and at most `(3/8) ‖Z‖_op² sᵢ²`. -/
private lemma one_sub_cubic_iterate_sqrt_one_add_sq_singularValues_mem_Icc
    (hZop : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ≤ √2) {k : ℕ} (hk : k ≠ 0) (i : ℕ) :
    1 - (oddScalar cubicCoeffs)^[k] √(1 + (toEuclideanLin Z).singularValues i ^ 2) ∈
      Icc 0 (3 / 8 * ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 2 *
        (toEuclideanLin Z).singularValues i ^ 2) := by
  have ht := sqrt_one_add_sq_singularValues_mem_Icc hZop i
  have ht' : √(1 + (toEuclideanLin Z).singularValues i ^ 2) ∈ Icc 0 √3 :=
    ⟨zero_le_one.trans ht.1, ht.2⟩
  refine ⟨sub_nonneg.2 (cubic_iterate_mem_Icc ht' hk).2, ?_⟩
  refine (one_sub_cubic_iterate_le_one_sub_oddScalar ht' hk).trans <|
    (one_sub_oddScalar_cubicCoeffs_le_mul_sq_sq_sub_one ht.1).trans ?_
  rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, mul_assoc]
  have hs := (toEuclideanLin Z).singularValues_nonneg i
  have hsZ := UnitarilyInvariantSeminorm.opNorm_apply (toEuclideanLin Z) ▸
    (toEuclideanLin Z).singularValues_le_opNorm i
  gcongr
  rw [pow_two (_ ^ 2)]
  gcongr

/-- If `‖Z‖_op < √2`, the singular values of a Stiefel tangent step are less than `√3`. -/
private lemma singularValues_toEuclideanLin_add_lt_sqrt_three_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZop : ‖(toEuclideanLin Z).toContinuousLinearMap‖ < √2) (i : ℕ) :
    (toEuclideanLin (X + Z)).singularValues i < √3 := by
  refine (X.singularValues_toEuclideanLin_add_le_of_tangent hX hZ i).trans_lt
    (Real.sqrt_lt_sqrt (by positivity) ?_)
  have h2 := pow_lt_pow_left₀ hZop (norm_nonneg _) two_ne_zero
  rw [Real.sq_sqrt zero_le_two] at h2
  linarith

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
    (newtonSchulz^[k] (X + Z)).polarFactor = (X + Z).polarFactor :=
  polarFactor_newtonSchulz_iterate _
    (X.singularValues_toEuclideanLin_add_lt_sqrt_three_of_tangent hX hZ hZop) k

/-- If `X` has orthonormal columns, `Z` is tangent at `X` and `‖Z‖_op < √2`, then every
Newton–Schulz iterate of `X + Z` has full column rank. -/
theorem newtonSchulz_iterate_add_mulVec_injective_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZop : ‖(toEuclideanLin Z).toContinuousLinearMap‖ < √2) (k : ℕ) :
    Function.Injective (newtonSchulz^[k] (X + Z)).mulVec :=
  (newtonSchulz_iterate_mulVec_injective_iff _
    (X.singularValues_toEuclideanLin_add_lt_sqrt_three_of_tangent hX hZ hZop) k).2
    (X.add_mulVec_injective_of_tangent hX hZ)

/-- The bound `‖Z‖_op < √2` of `Matrix.polarFactor_newtonSchulz_iterate_add_of_tangent` and
`Matrix.newtonSchulz_iterate_add_mulVec_injective_of_tangent` is sharp: if `‖Z‖_op = √2`, then
`X + Z` has the singular value `√3`, which the cubic map `g` sends to its fixed point `0`, and
every Newton–Schulz iterate of `X + Z` after at least one step loses rank. -/
theorem not_newtonSchulz_iterate_add_mulVec_injective_of_tangent_of_opNorm_eq_sqrt_two
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZop : ‖(toEuclideanLin Z).toContinuousLinearMap‖ = √2) {k : ℕ} (hk : k ≠ 0) :
    ¬ Function.Injective (newtonSchulz^[k] (X + Z)).mulVec := by
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero] at hZop
  have hcard : 0 < Fintype.card n := by
    by_contra h
    rw [LinearMap.singularValues_of_finrank_le _ (by simpa using h)] at hZop
    exact (Real.sqrt_pos.2 two_pos).ne hZop
  refine not_newtonSchulz_iterate_mulVec_injective_of_singularValues_eq_sqrt_three (i := 0) ?_ hk
  rw [X.singularValues_toEuclideanLin_add_of_tangent hX hZ hcard, hZop, Real.sq_sqrt zero_le_two]
  norm_num

/-- **The Newton–Schulz iterates are contractions.** If `X` has orthonormal columns, `Z` is
tangent at `X` and `‖Z‖_op ≤ √3`, then for `k ≥ 1` the iterate `Ψ^[k] (X + Z)` has Euclidean
operator norm at most `1`. -/
theorem opNorm_newtonSchulz_iterate_add_le_one_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZop : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ≤ √3) {k : ℕ} (hk : k ≠ 0) :
    ‖(toEuclideanLin (newtonSchulz^[k] (X + Z))).toContinuousLinearMap‖ ≤ 1 := by
  refine opNorm_newtonSchulz_iterate_le_one ?_ hk
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  rcases Nat.eq_zero_or_pos (Fintype.card n) with hn | hn
  · rw [(toEuclideanLin (X + Z)).singularValues_of_finrank_le (by simp [hn])]
    exact zero_le_two
  · rw [X.singularValues_toEuclideanLin_add_of_tangent hX hZ hn]
    have hs := (UnitarilyInvariantSeminorm.opNorm_apply (toEuclideanLin Z) ▸
      (toEuclideanLin Z).singularValues_le_opNorm 0).trans hZop
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    exact Real.sqrt_le_iff.2 ⟨zero_le_two,
      by nlinarith [(toEuclideanLin Z).singularValues_nonneg 0]⟩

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
iterate `Ψ^[k] (X + Z)` lies within `(3/8) ‖Z‖_op⁴` of the polar factor of `X + Z` in
Euclidean operator norm. -/
theorem opNorm_newtonSchulz_iterate_add_sub_polarFactor_le_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZop : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ≤ √2) {k : ℕ} (hk : k ≠ 0) :
    ‖(toEuclideanLin (newtonSchulz^[k] (X + Z) - (X + Z).polarFactor)).toContinuousLinearMap‖ ≤
      3 / 8 * ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 4 := by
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
`Ψ^[k] (X + Z)` lies within `(3/8) ‖Z‖_op² ‖Z‖_F²` of the polar factor of `X + Z` in
Frobenius norm. -/
theorem frobenius_norm_newtonSchulz_iterate_add_sub_polarFactor_le_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0)
    (hZop : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ≤ √2) {k : ℕ} (hk : k ≠ 0) :
    ‖newtonSchulz^[k] (X + Z) - (X + Z).polarFactor‖ ≤
      3 / 8 * ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 2 * ‖Z‖ ^ 2 := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [X.frobenius_norm_newtonSchulz_iterate_add_sub_polarFactor_sq_of_tangent hX hZ,
    Z.frobenius_norm_sq_eq_sum_sq_singularValues_of_min_le (min_le_right _ _),
    Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
    (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by positivity)
  have h := one_sub_cubic_iterate_sqrt_one_add_sq_singularValues_mem_Icc hZop hk i
  exact pow_le_pow_left₀ h.1 h.2 2

end Matrix
