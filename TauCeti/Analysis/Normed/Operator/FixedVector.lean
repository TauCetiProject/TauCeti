/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

/-!
# Fixed vectors of a continuous family of operators

Let `C ξ` be bounded operators on a normed space, depending continuously on `ξ` at `x₀` in the
operator norm, and let `C ξ` fix a vector `G ξ` for every `ξ` near `x₀`. If `C x₀` sends `G ξ` to
`0`, then `G ξ = (C ξ - C x₀) (G ξ)`, and `‖C ξ - C x₀‖ < 1` near `x₀` forces `G ξ = 0`
(`ContinuousAt.eventually_eq_zero_of_apply_eq_self`).

For instance, if `C ξ` are projections depending continuously on `ξ` and `G ξ` lies in the range of
`C ξ`, then near `x₀` the vector `G ξ` vanishes as soon as its projection by `C x₀` does.
-/

public section

open Filter Topology

/-- **Fixed vectors of a continuous family of operators.** If the operators `C ξ` depend
continuously on `ξ` at `x₀` and fix the vectors `G ξ` for `ξ` near `x₀`, then for `ξ` near `x₀` the
vector `G ξ` vanishes as soon as `C x₀` sends it to zero. -/
theorem ContinuousAt.eventually_eq_zero_of_apply_eq_self {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜] [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {C : X → Y →L[𝕜] Y} {G : X → Y} {x₀ : X} (hC : ContinuousAt C x₀)
    (hG : ∀ᶠ ξ in 𝓝 x₀, C ξ (G ξ) = G ξ) :
    ∀ᶠ ξ in 𝓝 x₀, C x₀ (G ξ) = 0 → G ξ = 0 := by
  filter_upwards [hG, (tendsto_iff_norm_sub_tendsto_zero.1 hC).eventually_lt_const one_half_pos]
    with ξ hξ hlt hz
  have hle := (C ξ - C x₀).le_opNorm (G ξ)
  rw [sub_apply, hξ, hz, sub_zero] at hle
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg (G ξ)])
