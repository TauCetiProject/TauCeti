/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.Symmetric.Basic

/-!
# Order comparison of operators from pointwise norm bounds

For symmetric operators `T` and `W` on an inner product space over `𝕜 = ℝ` or `ℂ` and `0 ≤ b`, the
pointwise bound `‖W x‖ ≤ b ‖T x‖` for every `x` is the operator inequality `W² ≤ b² T²`.

If `A` is positive and `‖W x‖ ≤ ‖A x‖` for every `x`, then `W ≤ A`, so `W² ≤ A²` implies `W ≤ A`.
This is the operator monotonicity of the square root. In finite dimension there is a direct
argument: if `(A - W) x = μ x` with `μ < 0` and `x ≠ 0`, then
`‖W x‖² = ‖A x‖² - 2 μ re ⟪A x, x⟫ + μ² ‖x‖² > ‖A x‖²`. For a positive operator `T`, the bound
`‖W x‖ ≤ b ‖T x‖` therefore gives `± W ≤ b T`, and `T + W` is positive if `b ≤ 1`.

## Main results

* `LinearMap.IsSymmetric.comp_self_le_smul_comp_self_iff`: `W² ≤ b² T²` if and only if
  `‖W x‖ ≤ b ‖T x‖` for every `x`.
* `LinearMap.IsPositive.le_of_norm_apply_le`: if `‖W x‖ ≤ ‖A x‖` for every `x`, then `W ≤ A`.
* `LinearMap.IsPositive.abs_re_inner_apply_self_le`: if `‖W x‖ ≤ b ‖T x‖` for every `x`, then
  `|re ⟪W x, x⟫| ≤ b re ⟪T x, x⟫`.
* `LinearMap.IsPositive.add_of_norm_apply_le`: if moreover `b ≤ 1`, then `T + W` is positive.

## References

* T. Kato, *Notes on some inequalities for linear operators*, Math. Ann. 125 (1952), 208–212, for
  the passage from `‖W x‖ ≤ ‖A x‖` to the quadratic forms.
-/

public section

open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A T W : E →ₗ[𝕜] E} {b : ℝ}

/-- For symmetric operators, the relative bound `‖W x‖ ≤ b ‖T x‖` for every `x` is the operator
inequality `W² ≤ b² T²`. -/
theorem IsSymmetric.comp_self_le_smul_comp_self_iff (hT : T.IsSymmetric) (hW : W.IsSymmetric)
    (hb : 0 ≤ b) :
    W ∘ₗ W ≤ ((b ^ 2 : ℝ) : 𝕜) • (T ∘ₗ T) ↔ ∀ x, ‖W x‖ ≤ b * ‖T x‖ := by
  have hsq {S : E →ₗ[𝕜] E} (hS : S.IsSymmetric) : (S ∘ₗ S).IsSymmetric := fun x y ↦ by
    simp only [comp_apply, hS (S x) y, hS x (S y)]
  have hform {S : E →ₗ[𝕜] E} (hS : S.IsSymmetric) (x : E) :
      RCLike.re ⟪S (S x), x⟫_𝕜 = ‖S x‖ ^ 2 := by
    rw [hS (S x) x, inner_self_eq_norm_sq]
  rw [le_def, IsPositive,
    and_iff_right (((hsq hT).smul (RCLike.conj_ofReal _)).sub (hsq hW))]
  refine forall_congr' fun x ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, comp_apply, inner_sub_left, map_sub,
    inner_smul_real_left, RCLike.smul_re, hform hT, hform hW, sub_nonneg, ← mul_pow]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero

variable [FiniteDimensional 𝕜 E]

/-- If `A` is positive, `W` is symmetric and `‖W x‖ ≤ ‖A x‖` for every `x`, then `W ≤ A`. In other
words `W² ≤ A²` implies `W ≤ A`. -/
theorem IsPositive.le_of_norm_apply_le (hA : A.IsPositive) (hW : W.IsSymmetric)
    (h : ∀ x, ‖W x‖ ≤ ‖A x‖) : W ≤ A := by
  have hAW := hA.isSymmetric.sub hW
  refine ⟨hAW, fun x ↦ ?_⟩
  rw [hAW.re_inner_apply_self_eq_sum_eigenvalues_mul_sq rfl]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (not_lt.1 fun hμ ↦ ?_) (sq_nonneg _)
  -- An eigenvector `e` of `A - W` for a negative eigenvalue `μ` satisfies `W e = A e - μ e`,
  -- so `‖W e‖² = ‖A e‖² - 2 μ re ⟪A e, e⟫ + μ² > ‖A e‖²`.
  set e := hAW.eigenvectorBasis rfl i
  set μ := hAW.eigenvalues rfl i
  have he : A e - W e = (μ : 𝕜) • e := hAW.apply_eigenvectorBasis rfl i
  have hWe : ‖W e‖ ^ 2 = ‖A e‖ ^ 2 - 2 * (μ * RCLike.re ⟪A e, e⟫_𝕜) + μ ^ 2 := by
    have hWe' : W e = A e - (μ : 𝕜) • e := by rw [← he, sub_sub_cancel]
    have hnorm : ‖(μ : 𝕜) • e‖ ^ 2 = μ ^ 2 := by
      rw [norm_smul, (hAW.eigenvectorBasis rfl).norm_eq_one, mul_one, RCLike.norm_ofReal, sq_abs]
    rw [hWe', @norm_sub_sq 𝕜, hnorm, inner_smul_real_right, RCLike.smul_re]
  have hle := pow_le_pow_left₀ (norm_nonneg _) (h e) 2
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hμ.le (neg_nonpos.2 (hA.re_inner_nonneg_left e)),
    pow_pos (neg_pos.2 hμ) 2]

/-- A symmetric operator `W` with `‖W x‖ ≤ b ‖T x‖` for a positive operator `T` satisfies
`|re ⟪W x, x⟫| ≤ b re ⟪T x, x⟫`. -/
theorem IsPositive.abs_re_inner_apply_self_le (hT : T.IsPositive) (hW : W.IsSymmetric)
    (hb : 0 ≤ b) (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖) (x : E) :
    |RCLike.re ⟪W x, x⟫_𝕜| ≤ b * RCLike.re ⟪T x, x⟫_𝕜 := by
  have hbT : ((b : 𝕜) • T).IsPositive := hT.smul_of_nonneg (by simpa using hb)
  have hnorm (x : E) : ‖((b : 𝕜) • T) x‖ = b * ‖T x‖ := by
    rw [LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hb]
  have h₁ := (hbT.le_of_norm_apply_le hW fun x ↦ (h x).trans_eq (hnorm x).symm).2 x
  have h₂ := (hbT.le_of_norm_apply_le hW.neg fun x ↦ by
    simpa only [LinearMap.neg_apply, norm_neg, hnorm] using h x).2 x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, inner_sub_left,
    inner_neg_left, map_sub, map_neg, inner_smul_real_left, RCLike.smul_re] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A relatively bounded symmetric perturbation of a positive operator with constant `b ≤ 1` is
positive. -/
theorem IsPositive.add_of_norm_apply_le (hT : T.IsPositive) (hW : W.IsSymmetric)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (h : ∀ x, ‖W x‖ ≤ b * ‖T x‖) : (T + W).IsPositive := by
  refine ⟨hT.isSymmetric.add hW, fun x ↦ ?_⟩
  rw [LinearMap.add_apply, inner_add_left, map_add]
  nlinarith [(abs_le.1 (hT.abs_re_inner_apply_self_le hW hb h x)).1, hT.re_inner_nonneg_left x]

end LinearMap
