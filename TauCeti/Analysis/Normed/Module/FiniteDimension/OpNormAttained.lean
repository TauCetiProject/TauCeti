/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.RCLike.Lemmas

/-!
# The operator norm is attained in finite dimension

Over `ℝ` or `ℂ`, the unit sphere of a nontrivial finite-dimensional normed space is compact and
nonempty, so the continuous function `x ↦ ‖T x‖` attains its supremum on it. That supremum is the
operator norm: every continuous linear map `T` out of such a space has a unit vector `x` with
`‖T x‖ = ‖T‖`. Extremal problems whose value is an operator norm, such as the norms of
restrictions to subspaces in the Gelfand numbers, therefore have exact extremal vectors, not only
approximate ones.

## Main results

* `ContinuousLinearMap.exists_norm_eq_one_and_norm_apply_eq_opNorm`: a unit vector on which `T`
  attains its operator norm.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Nontrivial E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The operator norm is attained in finite dimension.** A continuous linear map `T` out of a
nontrivial finite-dimensional normed space over `ℝ` or `ℂ` has a unit vector `x` with
`‖T x‖ = ‖T‖`. -/
theorem exists_norm_eq_one_and_norm_apply_eq_opNorm (T : E →L[𝕜] F) :
    ∃ x, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by
  have := FiniteDimensional.proper_rclike 𝕜 E
  have hsphere : ∀ y : E, y ≠ 0 → (‖y‖⁻¹ : 𝕜) • y ∈ Metric.sphere (0 : E) 1 := fun y hy ↦
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hy)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn ⟨_, hsphere v hv⟩
    (continuous_norm.comp T.continuous).continuousOn
  rw [mem_sphere_zero_iff_norm] at hx
  refine ⟨x, hx, le_antisymm (by simpa [hx] using T.le_opNorm x) ?_⟩
  refine T.opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  -- The normalized vector `y / ‖y‖` lies on the sphere, where `x` maximizes `‖T ·‖`.
  have hle : ‖T ((‖y‖⁻¹ : 𝕜) • y)‖ ≤ ‖T x‖ := hmax (hsphere y hy)
  rwa [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_le_iff₀
    (norm_pos_iff.2 hy), mul_comm] at hle

end ContinuousLinearMap
