/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic

/-!
# Tangent bounds via the directed gap

The directed gap measures a sine. A bound on the corresponding tangent compares the norms
of two orthogonal components of each vector in the source subspace. Keeping this comparison
homogeneous allows a right angle, even when the subspaces have different dimensions.
-/

public section

open scoped InnerProductSpace Real

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A cross-multiplied tangent bound from `W` to `U` holds exactly when it holds for each
vector in `W`. For positive `a`, the bound on the tangent is `b / a`. -/
theorem directedProjectionGap_mul_le_mul_sqrt_iff (W U : Submodule 𝕜 E)
    [W.HasOrthogonalProjection] [U.HasOrthogonalProjection] {a b : ℝ} (hb : 0 ≤ b) :
    W.directedProjectionGap U * a ≤ b * √(1 - W.directedProjectionGap U ^ 2) ↔
      ∀ x ∈ W, ‖Uᗮ.starProjection x‖ * a ≤ b * ‖U.starProjection x‖ := by
  have hs := W.directedProjectionGap_nonneg U
  rcases le_or_gt a 0 with ha | ha
  · exact iff_of_true ((mul_nonpos_of_nonneg_of_nonpos hs ha).trans (by positivity))
      fun x _ ↦ (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) ha).trans (by positivity)
  -- For orthogonal components of lengths p and q, normalize the tangent bound to a sine bound.
  have hpos : 0 < √(a ^ 2 + b ^ 2) := by positivity
  have normalize (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
      (h : r ^ 2 = q ^ 2 + p ^ 2) :
      p * a ≤ b * q ↔ p ≤ b / √(a ^ 2 + b ^ 2) * r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos, ← sq_le_sq₀ (by positivity) (by positivity),
      ← sq_le_sq₀ (mul_nonneg hp hpos.le) (mul_nonneg hb hr)]
    simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2), h]
    constructor <;> intro hab <;> linarith only [hab]
  have hsq : 0 ≤ 1 - W.directedProjectionGap U ^ 2 := by
    nlinarith [W.directedProjectionGap_le_one U]
  rw [normalize _ _ 1 hs (Real.sqrt_nonneg _) zero_le_one (by rw [Real.sq_sqrt hsq]; ring),
    mul_one, W.directedProjectionGap_le_iff U (by positivity)]
  exact forall_congr' fun x ↦ forall_congr' fun _ ↦
    (normalize _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_sq_eq_add_norm_sq_starProjection x U)).symm

end Submodule
