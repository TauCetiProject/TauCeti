/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Projections of a perturbed point

For a subspace `K` of a real inner product space with orthogonal projection `P`, and points
`f`, `ε`, the residual and the error of the projection of the perturbed point `f + ε` split
into the corresponding quantities for `f` and terms in `ε` alone. If two points are almost
orthogonal and each lies near `K`, the length of the projection of their sum is bounded below by
a multiple of the sum of their lengths.

## Main results

* `Submodule.norm_sub_starProjection_add_sq`: the residual expansion
  `‖(f + ε) - P (f + ε)‖² = ‖f - P f‖² + 2 ⟪f - P f, ε⟫ + ‖ε‖² - ‖P ε‖²`.
* `Submodule.norm_starProjection_add_sub_sq`: the risk expansion
  `‖P (f + ε) - f‖² = ‖f - P f‖² + ‖P ε‖²`.
* `Submodule.mul_add_le_two_mul_norm_starProjection_add`: a lower bound for the projection of a
  sum of two almost orthogonal points, each close to `K`.

Both expansions are adapted from B. Braams, `lean-CKSD` (https://github.com/bjbraams/lean-CKSD),
`CKSD/Nonparametric/GaussianProjection.lean`.
-/

public section

namespace Submodule

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Submodule ℝ E)
  [K.HasOrthogonalProjection]

/-- Residual expansion for a perturbed point:
`‖(f + ε) - P (f + ε)‖² = ‖f - P f‖² + 2 ⟪f - P f, ε⟫ + ‖ε‖² - ‖P ε‖²`. -/
theorem norm_sub_starProjection_add_sq (f ε : E) :
    ‖(f + ε) - K.starProjection (f + ε)‖ ^ 2 =
      ‖f - K.starProjection f‖ ^ 2 + 2 * ⟪f - K.starProjection f, ε⟫ + ‖ε‖ ^ 2 -
        ‖K.starProjection ε‖ ^ 2 := by
  have h1 : (f + ε) - K.starProjection (f + ε) =
      (f - K.starProjection f) + (ε - K.starProjection ε) := by
    rw [map_add]; abel
  have h2 : ⟪f - K.starProjection f, K.starProjection ε⟫ = 0 :=
    starProjection_inner_eq_zero f _ (K.starProjection_apply_mem ε)
  have h3 := norm_sq_eq_add_norm_sq_starProjection ε K
  rw [K.starProjection_orthogonal_val] at h3
  rw [h1, norm_add_sq_real, inner_sub_right, h2, sub_zero]
  linarith

/-- Risk expansion for a perturbed point: `‖P (f + ε) - f‖² = ‖f - P f‖² + ‖P ε‖²`. -/
theorem norm_starProjection_add_sub_sq (f ε : E) :
    ‖K.starProjection (f + ε) - f‖ ^ 2 =
      ‖f - K.starProjection f‖ ^ 2 + ‖K.starProjection ε‖ ^ 2 := by
  have h1 : K.starProjection (f + ε) - f = K.starProjection ε - (f - K.starProjection f) := by
    rw [map_add]; abel
  have h2 : ⟪K.starProjection ε, f - K.starProjection f⟫ = 0 := by
    rw [real_inner_comm]
    exact starProjection_inner_eq_zero f _ (K.starProjection_apply_mem ε)
  rw [h1, norm_sub_sq_real, h2]; ring

/-- The real inequality behind `Submodule.mul_add_le_two_mul_norm_starProjection_add`: if
`a ≤ v₁ + η a`, `b ≤ v₂ + η b`, `v₁² + v₂² - 2 ζ a b ≤ N²` and `N ≤ P + θ (a + b)`, then
`(1 - (2η + ζ) - 2θ) (a + b) ≤ 2P`. -/
private theorem mul_add_le_two_mul_of_le {a b v₁ v₂ N P η ζ θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hN : 0 ≤ N) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (h₁ : a ≤ v₁ + η * a) (h₂ : b ≤ v₂ + η * b) (hN2 : v₁ ^ 2 + v₂ ^ 2 - 2 * (ζ * a * b) ≤ N ^ 2)
    (hP : N ≤ P + θ * (a + b)) :
    (1 - (2 * η + ζ) - 2 * θ) * (a + b) ≤ 2 * P := by
  have hsq (v a : ℝ) (hv : 0 ≤ v) (ha : 0 ≤ a) (h : a ≤ v + η * a) :
      (1 - 2 * η) * a ^ 2 ≤ v ^ 2 := by
    rcases le_total 0 (1 - η) with h' | h'
    · have h'' : (1 - η) * a ≤ v := by linarith
      nlinarith [mul_le_mul h'' h'' (mul_nonneg h' ha) hv, sq_nonneg (η * a)]
    · nlinarith [sq_nonneg a, sq_nonneg v]
  set t := 1 - (2 * η + ζ)
  have hN2' : t * (a ^ 2 + b ^ 2) ≤ N ^ 2 := by
    nlinarith [hsq v₁ a hv₁ ha h₁, hsq v₂ b hv₂ hb h₂, mul_nonneg hζ (sq_nonneg (a - b))]
  have htN : t * (a + b) ≤ 2 * N := by
    rcases le_total t 0 with ht | ht
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg ht (add_nonneg ha hb)]
    · have ht1 : t ≤ 1 := by linarith
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (a - b)),
        mul_nonneg (mul_nonneg ht (sub_nonneg.2 ht1)) (add_nonneg (sq_nonneg a) (sq_nonneg b)),
        sq_nonneg N]
  linarith

/-- **The projection of a sum of almost orthogonal vectors near `K`.** Let `u₁` and `u₂` satisfy
`a ≤ ‖u₁‖ + η a`, `b ≤ ‖u₂‖ + η b` and `|⟪u₁, u₂⟫| ≤ ζ a b`, and lie within `θ a` and `θ b` of `K`.
Then the projection of their sum satisfies `(1 - (2η + ζ) - 2θ) (a + b) ≤ 2 ‖P (u₁ + u₂)‖`. -/
theorem mul_add_le_two_mul_norm_starProjection_add {u₁ u₂ : E} {a b η ζ θ : ℝ} (ha₀ : 0 ≤ a)
    (hb₀ : 0 ≤ b) (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (ha : a ≤ ‖u₁‖ + η * a) (hb : b ≤ ‖u₂‖ + η * b)
    (hinner : |⟪u₁, u₂⟫| ≤ ζ * a * b) (h₁ : ‖u₁ - K.starProjection u₁‖ ≤ θ * a)
    (h₂ : ‖u₂ - K.starProjection u₂‖ ≤ θ * b) :
    (1 - (2 * η + ζ) - 2 * θ) * (a + b) ≤ 2 * ‖K.starProjection (u₁ + u₂)‖ := by
  have hN2 : ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 - 2 * (ζ * a * b) ≤ ‖u₁ + u₂‖ ^ 2 := by
    rw [norm_add_sq_real]
    linarith [neg_abs_le ⟪u₁, u₂⟫]
  have hproj : ‖u₁ + u₂ - K.starProjection (u₁ + u₂)‖ ≤ θ * (a + b) := by
    rw [map_add, add_sub_add_comm, mul_add]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  exact mul_add_le_two_mul_of_le ha₀ hb₀ (norm_nonneg u₁) (norm_nonneg u₂) (norm_nonneg _) hη hζ
    ha hb hN2 ((norm_le_norm_add_norm_sub' _ (K.starProjection (u₁ + u₂))).trans
      (add_le_add le_rfl hproj))

end Submodule
