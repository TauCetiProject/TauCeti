/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Normed.Module.Dual.Basic

/-!
# Lipschitz bounds in inner product spaces

If `f` is `K`-Lipschitz on a set `s`, then its pairing `x ↦ ⟪f x, y⟫` with a constant vector `y`
is `‖y‖₊ * K`-Lipschitz on `s` (`LipschitzOnWith.inner_const`), by the Cauchy–Schwarz inequality.

In a real inner product space, a vector field satisfying
`‖G x - G y‖² ≤ K * ⟪G x - G y, x - y⟫` for every pair of points of a set `s` and a fixed
`K ≥ 0` is `K`-Lipschitz on `s` (`TauCeti.lipschitzOnWith_of_norm_sub_sq_le_mul_inner_sub`), and
`K`-Lipschitz when the bound holds everywhere
(`TauCeti.lipschitzWith_of_norm_sub_sq_le_mul_inner_sub`).
-/

public section

open scoped NNReal InnerProductSpace

variable {α 𝕜 E : Type*} [PseudoEMetricSpace α] [RCLike 𝕜] [SeminormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

/-- The pairing `x ↦ ⟪f x, y⟫` of a `K`-Lipschitz function on `s` with a constant vector `y` is
`‖y‖₊ * K`-Lipschitz on `s`. -/
theorem LipschitzOnWith.inner_const {f : α → E} {K : ℝ≥0} {s : Set α}
    (hf : LipschitzOnWith K f s) (y : E) :
    LipschitzOnWith (‖y‖₊ * K) (fun x => ⟪f x, y⟫_𝕜) s := by
  have hy : LipschitzWith ‖y‖₊ fun v : E => ⟪v, y⟫_𝕜 := LipschitzWith.of_dist_le_mul fun v w => by
    rw [dist_eq_norm, dist_eq_norm, ← inner_sub_left, coe_nnNorm, mul_comm]
    exact norm_inner_le_norm _ _
  exact hy.comp_lipschitzOnWith hf

/-- For `K ≥ 0`, a vector field satisfying `‖G x - G y‖² ≤ K * ⟪G x - G y, x - y⟫`
for all `x` and `y` in a set `s` is `K`-Lipschitz on `s`, even if the seminorm is degenerate. -/
theorem TauCeti.lipschitzOnWith_of_norm_sub_sq_le_mul_inner_sub [InnerProductSpace ℝ E]
    {G : E → E} {K : ℝ≥0} {s : Set E}
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖G x - G y‖ ^ 2 ≤ K * ⟪G x - G y, x - y⟫_ℝ) :
    LipschitzOnWith K G s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hxy : 1 * ‖G x - G y‖ ^ 2 ≤ innerSL ℝ ((K : ℝ) • (x - y)) (G x - G y) := by
    rw [one_mul, innerSL_apply_apply, real_inner_smul_left, real_inner_comm]
    exact h x hx y hy
  simpa only [one_mul, innerSL_apply_norm, norm_smul, NNReal.norm_eq] using
    ContinuousLinearMap.mul_norm_le_norm_of_mul_sq_le hxy

/-- For `K ≥ 0`, a vector field satisfying `‖G x - G y‖² ≤ K * ⟪G x - G y, x - y⟫`
for all `x` and `y` is `K`-Lipschitz, even if the seminorm is degenerate. -/
theorem TauCeti.lipschitzWith_of_norm_sub_sq_le_mul_inner_sub [InnerProductSpace ℝ E]
    {G : E → E} {K : ℝ≥0}
    (h : ∀ x y, ‖G x - G y‖ ^ 2 ≤ K * ⟪G x - G y, x - y⟫_ℝ) : LipschitzWith K G :=
  lipschitzOnWith_univ.mp <| lipschitzOnWith_of_norm_sub_sq_le_mul_inner_sub fun x _ y _ ↦ h x y
