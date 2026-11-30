/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Pairing with a vector and the distance to a set

Let `s` be a nonempty set in a real inner product space on which the pairing `⟪y, ·⟫` is at least
`c`. Since `⟪y, ·⟫` is `‖y‖`-Lipschitz, every point `x` satisfies
`⟪y, x⟫ ≥ c - ‖y‖ dist(x, s)` (`TauCeti.sub_mul_infDist_le_inner`). For a cone `s` and `c = 0`,
this says that a vector of the inner dual of `s` pairs with `x` at least `-‖y‖ dist(x, s)`: points
near the cone pair almost nonnegatively with its dual.
-/

public section

open Metric
open scoped RealInnerProductSpace

namespace TauCeti

/-- **Pairing away from a set**: if `⟪y, κ⟫ ≥ c` for every `κ` in a nonempty set `s`, then
`⟪y, x⟫ ≥ c - ‖y‖ dist(x, s)` for every `x`. -/
theorem sub_mul_infDist_le_inner {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    {s : Set F} (hs : s.Nonempty) {y : F} {c : ℝ} (hy : ∀ κ ∈ s, c ≤ ⟪y, κ⟫) (x : F) :
    c - ‖y‖ * infDist x s ≤ ⟪y, x⟫ := by
  rcases (norm_nonneg y).eq_or_lt with hy₀ | hy₀
  · -- If `‖y‖ = 0`, the pairing with `y` vanishes identically.
    have h₀ (z : F) : ⟪y, z⟫ = 0 := by
      simpa [← hy₀] using abs_real_inner_le_norm y z
    obtain ⟨κ, hκ⟩ := hs
    have := hy κ hκ
    rw [← hy₀, zero_mul, sub_zero, h₀]
    rwa [h₀] at this
  · -- Otherwise compare with each point `κ` of `s`: `c - ⟪y, x⟫ ≤ ⟪y, κ - x⟫ ≤ ‖y‖ dist(x, κ)`.
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', mul_comm, ← div_le_iff₀ hy₀]
    refine (le_infDist hs).2 fun κ hκ ↦ ?_
    rw [div_le_iff₀ hy₀, dist_comm, dist_eq_norm, mul_comm]
    have h := real_inner_le_norm y (κ - x)
    rw [inner_sub_right] at h
    linarith [hy κ hκ]

end TauCeti
