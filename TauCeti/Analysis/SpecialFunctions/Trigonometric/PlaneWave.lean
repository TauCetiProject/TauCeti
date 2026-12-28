/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Topology.Circle.Metric

/-!
# Lipschitz bounds and uniform equicontinuity of plane waves

On a real inner product space `E`, the sine plane wave `x ↦ sin ⟪ξ, x⟫` of frequency `ξ ∈ E` is
`‖ξ‖`-Lipschitz (`TauCeti.lipschitzWith_sin_inner`), since `sin` is `1`-Lipschitz and the inner
product with `ξ` has norm `‖ξ‖`. Consequently a family of plane waves `sin ⟪ξₖ, ·⟫` is uniformly
equicontinuous exactly when its frequencies are bounded
(`TauCeti.uniformEquicontinuous_sin_inner_iff`). The converse direction is quantitative: if all the
waves move by less than `1` over distances less than `δ`, then `‖ξₖ‖ ≤ π / (2 δ)`, because the
wave of frequency `ξ` rises from `0` at the origin to `1` at distance `π / (2 ‖ξ‖)` along `ξ`.

The complex plane wave `x ↦ e^{i⟪ξ, x⟫}` is `‖ξ‖`-Lipschitz too
(`TauCeti.lipschitzWith_cexp_inner_mul_I`), since `Circle.exp` is `1`-Lipschitz.

All the sine waves are bounded by `1`, so the frequencies are the only obstruction to
equicontinuity. For instance, on `ℝ` the waves `sin (x / i)`, `i ≥ 1`, are all `1`-Lipschitz and
form a uniformly equicontinuous family with modulus `ω(r) = r`, while the waves `sin (i x)` do not.
These are the standard test families for statements that need a common modulus of continuity, such
as the uniform attainment of initial data by a parabolic flow.

## Main declarations

* `TauCeti.sin_inner_smul_pi_div_two_div_norm_sq`: for `ξ ≠ 0`, the plane wave of frequency `ξ`
  equals `1` at the point `(π / 2 / ‖ξ‖²) • ξ`.
* `TauCeti.lipschitzWith_cexp_inner_mul_I` and `TauCeti.lipschitzWith_sin_inner`: the complex and
  the sine plane waves of frequency `ξ` are `‖ξ‖`-Lipschitz.
* `TauCeti.uniformEquicontinuous_sin_inner_iff`: a family of plane waves is uniformly
  equicontinuous if and only if its frequencies are bounded.
-/

public section

open Set Real
open scoped RealInnerProductSpace NNReal

namespace TauCeti

/-- The complex plane wave `x ↦ e^{i⟪ξ, x⟫}` is `‖ξ‖`-Lipschitz. -/
theorem lipschitzWith_cexp_inner_mul_I {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ : E) :
    LipschitzWith ‖ξ‖₊ fun x ↦ Complex.exp (⟪ξ, x⟫ * Complex.I) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h := lipschitzWith_one_circleExp.dist_le_mul ⟪ξ, x⟫ ⟪ξ, y⟫
  rw [Circle.dist_eq_norm_coe_sub, Circle.coe_exp, Circle.coe_exp, NNReal.coe_one, one_mul,
    Real.dist_eq, ← inner_sub_right] at h
  rw [dist_eq_norm, dist_eq_norm, coe_nnNorm]
  exact h.trans (abs_real_inner_le_norm ξ (x - y))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sine plane wave `x ↦ sin ⟪ξ, x⟫` is `‖ξ‖`-Lipschitz. -/
theorem lipschitzWith_sin_inner (ξ : E) : LipschitzWith ‖ξ‖₊ fun x ↦ sin ⟪ξ, x⟫ := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, coe_nnNorm]
  calc |sin ⟪ξ, x⟫ - sin ⟪ξ, y⟫| ≤ |⟪ξ, x⟫ - ⟪ξ, y⟫| := abs_sin_sub_sin_le _ _
    _ = |⟪ξ, x - y⟫| := by rw [inner_sub_right]
    _ ≤ ‖ξ‖ * ‖x - y‖ := abs_real_inner_le_norm ξ (x - y)

/-- For `ξ ≠ 0`, the sine plane wave `sin ⟪ξ, ·⟫` equals `1` at the point `(π / 2 / ‖ξ‖²) • ξ`,
at distance `π / (2 ‖ξ‖)` from the origin along `ξ`. -/
theorem sin_inner_smul_pi_div_two_div_norm_sq {ξ : E} (hξ : ξ ≠ 0) :
    sin ⟪ξ, (π / 2 / ‖ξ‖ ^ 2) • ξ⟫ = 1 := by
  rw [inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)), sin_pi_div_two]

/-- If every plane wave `sin ⟪ξₖ, ·⟫` moves by less than `1` between any two points at distance
less than `δ`, then every frequency satisfies `‖ξₖ‖ ≤ π / (2 δ)`. -/
private theorem norm_le_pi_div_of_forall_dist_sin_inner_lt_one {ξ : E} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x y : E, dist x y < δ → dist (sin ⟪ξ, x⟫) (sin ⟪ξ, y⟫) < 1) :
    ‖ξ‖ ≤ π / (2 * δ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [norm_zero]
    positivity
  -- Along `ξ`, the wave rises from `sin 0 = 0` to `1` at the point `y` at distance
  -- `π / (2 ‖ξ‖)` from the origin.
  set y : E := (π / 2 / ‖ξ‖ ^ 2) • ξ
  have hy : sin ⟪ξ, y⟫ = 1 := sin_inner_smul_pi_div_two_div_norm_sq hξ
  have hdist : dist (0 : E) y = π / (2 * ‖ξ‖) := by
    rw [dist_comm, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hδy : δ ≤ π / (2 * ‖ξ‖) := by
    by_contra! hlt
    have := h 0 y (hdist ▸ hlt)
    rw [inner_zero_right, sin_zero, hy, dist_zero_left, norm_one] at this
    exact lt_irrefl _ this
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hδy
  linarith

/-- **A family of plane waves is uniformly equicontinuous exactly when its frequencies are
bounded.** For a family of frequencies `ξₖ ∈ E`, the sine plane waves `x ↦ sin ⟪ξₖ, x⟫` form a
uniformly equicontinuous family if and only if the norms `‖ξₖ‖` are bounded above. -/
theorem uniformEquicontinuous_sin_inner_iff {κ : Type*} {ξ : κ → E} :
    UniformEquicontinuous (fun k x ↦ sin ⟪ξ k, x⟫) ↔ BddAbove (range fun k ↦ ‖ξ k‖) := by
  constructor
  · intro h
    obtain ⟨δ, hδ, hδ1⟩ := Metric.uniformEquicontinuous_iff.1 h 1 one_pos
    exact ⟨π / (2 * δ), forall_mem_range.2 fun k ↦
      norm_le_pi_div_of_forall_dist_sin_inner_lt_one hδ fun x y hxy ↦ hδ1 x y hxy k⟩
  · rintro ⟨R, hR⟩
    refine LipschitzWith.uniformEquicontinuous _ R.toNNReal fun k ↦
      (lipschitzWith_sin_inner (ξ k)).weaken ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact (hR (mem_range_self k)).trans (le_max_left _ _)

end TauCeti
