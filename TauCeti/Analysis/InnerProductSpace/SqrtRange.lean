/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.DouglasFactorization

/-!
# The range of the square root of a positive operator

For a positive bounded operator `C` on a Hilbert space `E` over `𝕜 = ℝ` or `ℂ`, this file studies
the range of the square root `C^{1/2} = cfc Real.sqrt C`. When `C` is the covariance operator of a
Gaussian measure on `E`, this range is the Cameron–Martin space of the measure.

Since `‖C^{1/2} x‖² = ⟪C x, x⟫`, Douglas's lemma describes the range by quadratic forms. It
contains `y` exactly when `|⟪y, x⟫|² ≤ K ⟪C x, x⟫` for some `K` and every `x`, and
`C₁^{1/2} E ⊆ C₂^{1/2} E` exactly when `⟪C₁ x, x⟫ ≤ K ⟪C₂ x, x⟫` for some `K` and every `x`.

## Main definitions

* `ContinuousLinearMap.sqrtRange C`: the range of `C^{1/2}`, a submodule of `E`.

## Main results

* `ContinuousLinearMap.sqrtRange_le_orthogonal_ker`: the range of `C^{1/2}` is orthogonal to its
  kernel.
* `ContinuousLinearMap.IsPositive.inner_cfc_sqrt_apply_cfc_sqrt_apply`,
  `ContinuousLinearMap.IsPositive.sq_norm_cfc_sqrt_apply`: `⟪C^{1/2} x, C^{1/2} y⟫ = ⟪C x, y⟫`,
  and `‖C^{1/2} x‖² = ⟪C x, x⟫`.
* `ContinuousLinearMap.IsPositive.mem_sqrtRange_iff_exists_sq_norm_inner_le`: membership in
  `sqrtRange C` as a bound by the quadratic form of `C`.
* `ContinuousLinearMap.IsPositive.sqrtRange_le_sqrtRange_iff`: inclusion of two such ranges as a
  bound between the quadratic forms.

## References

* A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451–559,
  Lemma 6.15, p. 531.
* R. G. Douglas, *On majorization, factorization, and range inclusion of operators on Hilbert
  space*, Proc. Amer. Math. Soc. 17 (1966), 413–415.
-/

public section

open RCLike
open scoped InnerProductSpace

namespace ContinuousLinearMap

/-- For nonnegative functions, a bound `f ≤ K g` for some `K` is a bound `f² ≤ K g²` for some
`K`. -/
private theorem exists_le_mul_iff_exists_sq_le_mul {α : Type*} {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) :
    (∃ K, ∀ x, f x ≤ K * g x) ↔ ∃ K, ∀ x, f x ^ 2 ≤ K * g x ^ 2 := by
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨K ^ 2, fun x ↦ ?_⟩, fun ⟨K, hK⟩ ↦ ⟨√K, fun x ↦ ?_⟩⟩
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (hf x) (hK x) 2
  · rw [← Real.sqrt_sq (hf x), ← Real.sqrt_sq (hg x), ← Real.sqrt_mul' K (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hK x)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- The range of the square root `C^{1/2} = cfc Real.sqrt C` of an operator `C` on a Hilbert
space. It is meant for positive `C`; for the covariance operator of a Gaussian measure it is the
Cameron–Martin space of the measure. -/
noncomputable def sqrtRange (C : E →L[𝕜] E) : Submodule 𝕜 E :=
  (cfc Real.sqrt C).range

theorem sqrtRange_def (C : E →L[𝕜] E) : C.sqrtRange = (cfc Real.sqrt C).range :=
  (rfl)

theorem mem_sqrtRange_iff {C : E →L[𝕜] E} {y : E} :
    y ∈ C.sqrtRange ↔ ∃ x, cfc Real.sqrt C x = y :=
  .rfl

/-- The values of `C^{1/2}` lie in its range. -/
@[simp]
theorem cfc_sqrt_apply_mem_sqrtRange (C : E →L[𝕜] E) (x : E) :
    cfc Real.sqrt C x ∈ C.sqrtRange :=
  mem_sqrtRange_iff.2 ⟨x, rfl⟩

/-- The range of `C^{1/2}` is orthogonal to its kernel, since `C^{1/2}` is self-adjoint. -/
theorem sqrtRange_le_orthogonal_ker (C : E →L[𝕜] E) :
    C.sqrtRange ≤ (cfc Real.sqrt C).kerᗮ := by
  rintro _ ⟨x, rfl⟩ y hy
  have hself : adjoint (cfc Real.sqrt C) = cfc Real.sqrt C := IsSelfAdjoint.cfc.adjoint_eq
  have hy : cfc Real.sqrt C y = 0 := LinearMap.mem_ker.1 hy
  rw [coe_coe, ← adjoint_inner_left, hself, hy, inner_zero_left]

/-- The square root of the operator `0` has range `0`. -/
@[simp]
theorem sqrtRange_zero : (0 : E →L[𝕜] E).sqrtRange = ⊥ := by
  rw [sqrtRange_def, cfc_apply_zero, Real.sqrt_zero, map_zero]
  exact LinearMap.range_zero

namespace IsPositive

variable {C C₁ C₂ : E →L[𝕜] E}

/-- `⟪C^{1/2} x, C^{1/2} y⟫ = ⟪C x, y⟫` for a positive operator `C`. -/
theorem inner_cfc_sqrt_apply_cfc_sqrt_apply (hC : C.IsPositive) (x y : E) :
    ⟪cfc Real.sqrt C x, cfc Real.sqrt C y⟫_𝕜 = ⟪C x, y⟫_𝕜 := by
  conv_rhs => rw [← hC.adjoint_comp_cfc_sqrt]
  rw [comp_apply, adjoint_inner_left]

/-- `‖C^{1/2} x‖² = ⟪C x, x⟫` for a positive operator `C`. -/
theorem sq_norm_cfc_sqrt_apply (hC : C.IsPositive) (x : E) :
    ‖cfc Real.sqrt C x‖ ^ 2 = re ⟪C x, x⟫_𝕜 := by
  rw [← hC.inner_cfc_sqrt_apply_cfc_sqrt_apply, inner_self_eq_norm_sq]

/-- For a positive operator `C`, a vector `y` lies in the range of `C^{1/2}` exactly when the
functional `⟪y, ·⟫` is bounded by the quadratic form of `C`: `|⟪y, x⟫|² ≤ K ⟪C x, x⟫` for some
`K` and every `x`. -/
theorem mem_sqrtRange_iff_exists_sq_norm_inner_le (hC : C.IsPositive) {y : E} :
    y ∈ C.sqrtRange ↔ ∃ K : ℝ, ∀ x, ‖⟪y, x⟫_𝕜‖ ^ 2 ≤ K * re ⟪C x, x⟫_𝕜 := by
  have key : y ∈ C.sqrtRange ↔ (toSpanSingleton 𝕜 y).range ≤ (cfc Real.sqrt C).range := by
    rw [sqrtRange_def]
    refine ⟨fun h ↦ ?_, fun h ↦ h ⟨1, by simp⟩⟩
    rintro _ ⟨c, rfl⟩
    exact Submodule.smul_mem _ c h
  rw [key, range_le_range_iff_exists_norm_adjoint_le]
  have hadj (x : E) : ‖adjoint (toSpanSingleton 𝕜 y) x‖ = ‖⟪y, x⟫_𝕜‖ := by
    rw [adjoint_toSpanSingleton]
    simp
  have hself : adjoint (cfc Real.sqrt C) = cfc Real.sqrt C := IsSelfAdjoint.cfc.adjoint_eq
  simp_rw [hadj, hself, ← hC.sq_norm_cfc_sqrt_apply]
  exact exists_le_mul_iff_exists_sq_le_mul (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _

/-- For positive operators `C₁` and `C₂`, the range of `C₁^{1/2}` is contained in the range of
`C₂^{1/2}` exactly when `⟪C₁ x, x⟫ ≤ K ⟪C₂ x, x⟫` for some `K` and every `x`. -/
theorem sqrtRange_le_sqrtRange_iff (h₁ : C₁.IsPositive) (h₂ : C₂.IsPositive) :
    C₁.sqrtRange ≤ C₂.sqrtRange ↔
      ∃ K : ℝ, ∀ x, re ⟪C₁ x, x⟫_𝕜 ≤ K * re ⟪C₂ x, x⟫_𝕜 := by
  rw [sqrtRange_def, sqrtRange_def, range_le_range_iff_exists_norm_adjoint_le]
  have hself (C : E →L[𝕜] E) : adjoint (cfc Real.sqrt C) = cfc Real.sqrt C :=
    IsSelfAdjoint.cfc.adjoint_eq
  simp_rw [hself, ← h₁.sq_norm_cfc_sqrt_apply,
    ← h₂.sq_norm_cfc_sqrt_apply]
  exact exists_le_mul_iff_exists_sq_le_mul (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _

end IsPositive

end ContinuousLinearMap
