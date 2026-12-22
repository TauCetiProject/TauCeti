/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Analysis.Normed.Lp.Diagonal.HarmonicDiagonal
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# A weak pairing on `ℓ²`

On real `ℓ²`, the constant pairing `g(u, v) = Σ_{n ≥ 0} u_n v_n / (n + 1)²` is a continuous,
symmetric and positive-definite bilinear form, hence nondegenerate, but its flat map `u ↦ g(u, ·)`
into the continuous dual is not a continuous linear isomorphism: the images of the standard unit
vectors `e_n` have dual norms at most `1 / (n + 1)`, which tend to zero while `‖e_n‖ = 1`. A
constant metric with this value is therefore a weak metric, nondegenerate without being strong.

The pairing is `⟪D u, D v⟫` for the diagonal operator `D = ⊕_n (n + 1)⁻¹`, the operator
`TauCeti.Examples.HarmonicDiagonal.j ℝ` on `TauCeti.Examples.HarmonicDiagonal.L2 ℝ`.

## Main results

* `TauCeti.Examples.WeakPairing.weakPairing_apply`: `g(u, v) = Σ' n, u_n v_n / (n + 1)²`.
* `TauCeti.Examples.WeakPairing.isSymm_weakPairing`, `posDef_weakPairing`,
  `nondegenerate_weakPairing`: `g` is symmetric, positive definite and nondegenerate.
* `TauCeti.Examples.WeakPairing.not_isInvertible_weakPairing`: the flat map of `g` is not a
  continuous linear isomorphism onto the continuous dual.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace

namespace TauCeti.Examples.WeakPairing

open HarmonicDiagonal

/-- The weak pairing `g(u, v) = ⟪D u, D v⟫ = Σ u_n v_n / (n + 1)²` on `ℓ²`. -/
def weakPairing : L2 ℝ →L[ℝ] L2 ℝ →L[ℝ] ℝ :=
  (innerSL ℝ : L2 ℝ →L[ℝ] L2 ℝ →L[ℝ] ℝ).bilinearComp (j ℝ) (j ℝ)

/-- The weak pairing is the inner product of the images under `D`. -/
theorem weakPairing_apply_eq_inner (u v : L2 ℝ) : weakPairing u v = ⟪j ℝ u, j ℝ v⟫_ℝ := by
  simp only [weakPairing, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]

/-- The weak pairing in coordinates: `g(u, v) = Σ' n, u_n v_n / (n + 1)²`. -/
theorem weakPairing_apply (u v : L2 ℝ) :
    weakPairing u v = ∑' n : ℕ, u n * v n / ((n : ℝ) + 1) ^ 2 := by
  rw [weakPairing_apply_eq_inner, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [j_apply, j_apply, real_inner_eq_re_inner, RCLike.inner_apply]
  simp only [conj_trivial, RCLike.re_to_real]
  field_simp

/-- The weak pairing is symmetric. -/
theorem isSymm_weakPairing : weakPairing.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp [weakPairing_apply_eq_inner, real_inner_comm]⟩

/-- The weak pairing is positive definite. -/
theorem posDef_weakPairing : weakPairing.toBilinForm.toQuadraticMap.PosDef := fun u hu ↦ by
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
    weakPairing_apply_eq_inner]
  exact real_inner_self_pos.2 fun h ↦ hu (injective_j (h.trans (map_zero (j ℝ)).symm))

/-- The weak pairing is nondegenerate. -/
theorem nondegenerate_weakPairing : weakPairing.toBilinForm.Nondegenerate :=
  isSymm_weakPairing.isRefl.nondegenerate_iff_separatingLeft.2
    (LinearMap.BilinForm.separatingLeft_of_anisotropic posDef_weakPairing.anisotropic)

/-- The flat map sends the unit vector `e_n` to a covector of norm at most `1 / (n + 1)`. -/
theorem norm_weakPairing_single_le (n : ℕ) :
    ‖weakPairing (lp.single 2 n 1)‖ ≤ ((n : ℝ) + 1)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [weakPairing_apply_eq_inner, j_single]
  refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
  rw [lp.norm_single (by norm_num), Real.norm_of_nonneg (by positivity), one_div]
  gcongr
  exact norm_j_le v

/-- The flat map of the weak pairing on `ℓ²` is not a continuous linear isomorphism
onto the continuous dual, although the pairing is positive definite. -/
theorem not_isInvertible_weakPairing : ¬weakPairing.IsInvertible := by
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt ‖weakPairing.inverse‖
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have := (h.norm_le_norm_inverse_mul_norm (lp.single 2 n 1)).trans
    (mul_le_mul_of_nonneg_left (norm_weakPairing_single_le n) (norm_nonneg _))
  rw [lp.norm_single (by norm_num), norm_one, le_mul_inv_iff₀ hpos] at this
  linarith

end TauCeti.Examples.WeakPairing
