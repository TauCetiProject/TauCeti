/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm

/-!
# Hybrid subspace correction

A two-level subspace correction method combines an exact correction in a coarse space `U`, the
orthogonal projection `P₀` onto `U`, with a correction operator `T` that collects the local
corrections. The additive method uses the operator `P₀ + T`. The hybrid method treats the two levels
multiplicatively: a coarse correction, the correction by `T` and a second coarse correction are
applied one after the other. Its error operator is `(1 - P₀) (1 - T) (1 - P₀)`, so its
preconditioned operator is `P₀ + (1 - P₀) T (1 - P₀)`.

The hybrid operator splits along `V = U ⊕ Uᗮ`. It is the identity on `U` and the compression of `T`
on `Uᗮ`. A lower bound `c ≤ P₀ + T` for the additive method therefore gives `min 1 c` for the hybrid
one, and its norm is at most `max 1 ‖T‖`. If `T` is symmetric with `‖T‖ ≤ 1` and `c ≤ 1`, the hybrid
iteration contracts the norm by `1 - c`.

## Main definitions

* `ContinuousLinearMap.hybridCorrection`: the operator `P₀ + (1 - P₀) T (1 - P₀)`.

## Main results

* `ContinuousLinearMap.one_sub_hybridCorrection`: the factorization of the error operator.
* `ContinuousLinearMap.min_one_mul_norm_sq_le_re_inner_hybridCorrection`: the lower bound.
* `ContinuousLinearMap.norm_hybridCorrection_le`: the upper bound.
* `ContinuousLinearMap.norm_one_sub_hybridCorrection_le`: the contraction of the hybrid iteration.

## References

* A. Toselli, O. Widlund, *Domain Decomposition Methods — Algorithms and Theory*, Springer Series
  in Computational Mathematics 34, Springer, 2005, Chapter 2.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  (T : V →L[𝕜] V) (U : Submodule 𝕜 V) [U.HasOrthogonalProjection]

/-- The hybrid correction operator `P₀ + (1 - P₀) T (1 - P₀)`, where `P₀` is the orthogonal
projection onto the coarse space `U`: the correction by `T` between two exact coarse corrections. -/
noncomputable def hybridCorrection : V →L[𝕜] V :=
  U.starProjection + Uᗮ.starProjection * T * Uᗮ.starProjection

/-- The defining formula of the hybrid correction operator. -/
theorem hybridCorrection_def :
    T.hybridCorrection U = U.starProjection + Uᗮ.starProjection * T * Uᗮ.starProjection :=
  (rfl)

/-- The value of the hybrid correction operator at a vector. -/
@[simp]
theorem hybridCorrection_apply (x : V) :
    T.hybridCorrection U x =
      U.starProjection x + Uᗮ.starProjection (T (Uᗮ.starProjection x)) :=
  (rfl)

/-- **The error operator of the hybrid method** is the product of the error operators of a coarse
correction, of the correction by `T` and of a second coarse correction. -/
theorem one_sub_hybridCorrection :
    1 - T.hybridCorrection U = (1 - U.starProjection) * (1 - T) * (1 - U.starProjection) := by
  have h := Uᗮ.isIdempotentElem_starProjection.eq
  rw [hybridCorrection_def, ← sub_sub, ← U.starProjection_orthogonal', mul_sub, mul_one, sub_mul, h]

/-- The quadratic form of the hybrid operator is the energy of the coarse correction plus the
quadratic form of `T` at the component orthogonal to the coarse space. -/
theorem re_inner_hybridCorrection_apply_self (x : V) :
    RCLike.re ⟪T.hybridCorrection U x, x⟫_𝕜 = ‖U.starProjection x‖ ^ 2 +
      RCLike.re ⟪T (Uᗮ.starProjection x), Uᗮ.starProjection x⟫_𝕜 := by
  rw [hybridCorrection_apply, inner_add_left, map_add, U.re_inner_starProjection_eq_normSq x,
    Submodule.inner_starProjection_left_eq_right, U.starProjection_apply, Submodule.norm_coe]

variable {T}

/-- The hybrid operator of a positive correction is positive. -/
theorem IsPositive.hybridCorrection (hT : T.IsPositive) : (T.hybridCorrection U).IsPositive := by
  rw [hybridCorrection_def]
  exact (Submodule.isSymmetricProjection_starProjection U).isPositive.add
    (hT.conj_starProjection Uᗮ)

variable {U}

/-- **The lower bound of the hybrid method.** If the quadratic form of `T` is at least `c ‖x‖²` on
the orthogonal complement of the coarse space, as it is when `P₀ + T` is bounded below by `c`, then
the hybrid operator is bounded below by `min 1 c`. -/
theorem min_one_mul_norm_sq_le_re_inner_hybridCorrection {c : ℝ}
    (h : ∀ x ∈ Uᗮ, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜) (x : V) :
    min 1 c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T.hybridCorrection U x, x⟫_𝕜 := by
  have hz := h _ (Uᗮ.starProjection_apply_mem x)
  rw [re_inner_hybridCorrection_apply_self, U.norm_sq_eq_add_norm_sq_starProjection x]
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left 1 c) (sq_nonneg ‖U.starProjection x‖),
    mul_le_mul_of_nonneg_right (min_le_right 1 c) (sq_nonneg ‖Uᗮ.starProjection x‖)]

variable (T U) in
/-- **The upper bound of the hybrid method**: its norm is at most `max 1 ‖T‖`. The coarse space does
not add to the norm of `T`, as it does in the additive method. -/
theorem norm_hybridCorrection_le : ‖T.hybridCorrection U‖ ≤ max 1 ‖T‖ := by
  have hm : 0 ≤ max 1 ‖T‖ := zero_le_one.trans (le_max_left _ _)
  refine opNorm_le_bound _ hm fun x ↦ ?_
  set z := Uᗮ.starProjection x
  have hU : U.starProjection (T.hybridCorrection U x) = U.starProjection x := by
    rw [hybridCorrection_apply, map_add,
      U.starProjection_eq_self_iff.2 (U.starProjection_apply_mem x),
      U.starProjection_apply_eq_zero_iff.2 (Uᗮ.starProjection_apply_mem _), add_zero]
  have hUo : Uᗮ.starProjection (T.hybridCorrection U x) = Uᗮ.starProjection (T z) := by
    rw [hybridCorrection_apply, map_add,
      U.starProjection_orthogonal_apply_eq_zero (U.starProjection_apply_mem x), zero_add,
      Uᗮ.starProjection_eq_self_iff.2 (Uᗮ.starProjection_apply_mem _)]
  have hTz : ‖Uᗮ.starProjection (T z)‖ ≤ max 1 ‖T‖ * ‖z‖ :=
    (Uᗮ.norm_starProjection_apply_le _).trans (T.le_of_opNorm_le (le_max_right _ _) z)
  have hx : ‖U.starProjection x‖ ≤ max 1 ‖T‖ * ‖U.starProjection x‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [U.norm_sq_eq_add_norm_sq_starProjection, hU, hUo, mul_pow,
    U.norm_sq_eq_add_norm_sq_starProjection x, mul_add, ← mul_pow, ← mul_pow]
  gcongr

/-- **Contraction of the hybrid iteration.** If the correction `T` is symmetric with `‖T‖ ≤ 1`, and
its quadratic form is at least `c ‖x‖²` on the orthogonal complement of the coarse space, with
`c ≤ 1`, the error operator of the hybrid method has norm at most `1 - c`. -/
theorem norm_one_sub_hybridCorrection_le {c : ℝ} (hT : T.IsSymmetric) (hT1 : ‖T‖ ≤ 1)
    (hc : c ≤ 1) (h : ∀ x ∈ Uᗮ, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜) :
    ‖1 - T.hybridCorrection U‖ ≤ 1 - c := by
  have hsymm : (1 - T.hybridCorrection U).IsSymmetric := by
    intro x y
    have hTz := hT (Uᗮ.starProjection x) (Uᗮ.starProjection y)
    simp only [coe_coe] at hTz ⊢
    simp only [sub_apply, one_apply_eq_self, hybridCorrection_apply, inner_sub_left,
      inner_sub_right, inner_add_left, inner_add_right,
      Submodule.inner_starProjection_left_eq_right, hTz]
  refine norm_le_of_forall_norm_eq_one_abs_re_inner_map_self_le _ hsymm (sub_nonneg.2 hc)
    fun x hx ↦ ?_
  -- The quadratic form is `‖z‖² - ⟪T z, z⟫` for the component `z` of `x` orthogonal to `U`.
  have hz := h _ (Uᗮ.starProjection_apply_mem x)
  have hle := (le_abs_self _).trans (T.abs_re_inner_map_self_le_opNorm (Uᗮ.starProjection x))
  have hsq := U.norm_sq_eq_add_norm_sq_starProjection x
  have hTle := mul_le_mul_of_nonneg_right hT1 (sq_nonneg ‖Uᗮ.starProjection x‖)
  rw [sub_apply, one_apply_eq_self, inner_sub_left, map_sub, re_inner_hybridCorrection_apply_self,
    inner_self_eq_norm_sq, hsq, abs_le]
  rw [hx, one_pow] at hsq
  constructor <;> nlinarith [sq_nonneg ‖U.starProjection x‖]

end ContinuousLinearMap
