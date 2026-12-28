/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Pairing with a vector and the distance to a set

Let `s` be a nonempty set in a real inner product space on which the pairing `⟪y, ·⟫` is at least
`c`. Since `⟪y, ·⟫` is `‖y‖`-Lipschitz, every point `x` satisfies
`⟪y, x⟫ ≥ c - ‖y‖ dist(x, s)` (`TauCeti.sub_mul_infDist_le_inner`). For a cone `s` and `c = 0`,
this says that a vector of the inner dual of `s` pairs with `x` at least `-‖y‖ dist(x, s)`: points
near the cone pair almost nonnegatively with its dual.

If moreover `⟪y, ·⟫` controls the norm on `s`, `c₀ ‖κ‖ ≤ ⟪y, κ⟫` with `c₀ ≥ 0`, then it controls
the norm everywhere up to the distance to `s`: `c₀ ‖x‖ ≤ ⟪y, x⟫ + (‖y‖ + c₀) dist(x, s)`
(`TauCeti.mul_norm_le_inner_add_mul_infDist`). For the cone of positive `(1,1)`-forms of an almost
complex structure and a taming form `y`, this bounds the mass of a two-vector by its pairing with
the taming form and its distance to the cone.

Relative to a subspace `W`, Bessel's inequality bounds the squared coordinates of `x` along an
orthonormal family in `Wᗮ` by the squared distance from `x` to `W`
(`TauCeti.sum_inner_sq_le_infDist_sq`): these coordinates do not change when `x` is replaced by
`x - w` for any `w ∈ W`. In the same way, a vector `w ∈ Wᗮ` pairs with any `z` to at most `‖w‖`
times the distance from `z` to `W` (`TauCeti.norm_inner_le_norm_mul_infDist`), over `ℝ` or `ℂ`.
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

/-- **Norm control away from a set**: if `c₀ ‖κ‖ ≤ ⟪y, κ⟫` for every `κ` in a nonempty set `s`,
with `c₀ ≥ 0`, then `c₀ ‖x‖ ≤ ⟪y, x⟫ + (‖y‖ + c₀) dist(x, s)` for every `x`. -/
theorem mul_norm_le_inner_add_mul_infDist {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] {s : Set F} (hs : s.Nonempty) {y : F} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hy : ∀ κ ∈ s, c₀ * ‖κ‖ ≤ ⟪y, κ⟫) (x : F) :
    c₀ * ‖x‖ ≤ ⟪y, x⟫ + (‖y‖ + c₀) * infDist x s := by
  -- Each `κ ∈ s` gives `c₀ ‖x‖ ≤ c₀ ‖κ‖ + c₀ ‖x - κ‖ ≤ ⟪y, x⟫ + (‖y‖ + c₀) dist(x, κ)`.
  have hκ : ∀ κ ∈ s, c₀ * ‖x‖ - ⟪y, x⟫ ≤ (‖y‖ + c₀) * dist x κ := by
    intro κ hκ
    have htri : ‖x‖ ≤ ‖κ‖ + ‖x - κ‖ := norm_le_norm_add_norm_sub' x κ
    have hpair : ⟪y, κ - x⟫ ≤ ‖y‖ * ‖x - κ‖ := by
      rw [← norm_neg (x - κ), neg_sub]
      exact real_inner_le_norm y (κ - x)
    rw [inner_sub_right] at hpair
    rw [dist_eq_norm]
    nlinarith [hy κ hκ, norm_nonneg (x - κ)]
  rcases (add_nonneg (norm_nonneg y) hc₀).eq_or_lt with hA | hA
  · obtain ⟨κ, hκs⟩ := hs
    have := hκ κ hκs
    rw [← hA, zero_mul] at this ⊢
    linarith
  · have h : (c₀ * ‖x‖ - ⟪y, x⟫) / (‖y‖ + c₀) ≤ infDist x s :=
      (le_infDist hs).2 fun κ hκs ↦ (div_le_iff₀ hA).2 (by linarith [hκ κ hκs])
    rw [div_le_iff₀ hA] at h
    linarith

/-- The sum of the squared coordinates of `x` along an orthonormal family whose vectors are
orthogonal to `W` is at most the squared distance from `x` to `W`. -/
theorem sum_inner_sq_le_infDist_sq {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (s : Finset ι) {u : ι → F} (hu : Orthonormal ℝ u) {W : Submodule ℝ F} (huW : ∀ j, u j ∈ Wᗮ)
    (x : F) : ∑ j ∈ s, ⟪u j, x⟫ ^ 2 ≤ infDist x W ^ 2 := by
  have hS : 0 ≤ ∑ j ∈ s, ⟪u j, x⟫ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sq_sqrt hS]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_infDist ⟨0, W.zero_mem⟩).2 fun w hw ↦ ?_) 2
  rw [dist_eq_norm, Real.sqrt_le_left (norm_nonneg _)]
  have hx : ∀ j, ⟪u j, x⟫ = ⟪u j, x - w⟫ := fun j ↦ by
    rw [inner_sub_right, Submodule.inner_left_of_mem_orthogonal hw (huW j), sub_zero]
  simpa [hx] using hu.sum_inner_products_le (s := s) (x - w)

section Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

open scoped InnerProductSpace

/-- A vector `w` orthogonal to a subspace `P` pairs with any vector `z` to at most `‖w‖` times the
distance from `z` to `P`. -/
theorem norm_inner_le_norm_mul_infDist {P : Submodule 𝕜 E} {w : E} (hw : w ∈ Pᗮ) (z : E) :
    ‖⟪w, z⟫_𝕜‖ ≤ ‖w‖ * Metric.infDist z (P : Set E) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [← div_le_iff₀' hpos]
  refine (Metric.le_infDist ⟨0, P.zero_mem⟩).mpr fun p hp ↦ ?_
  rw [div_le_iff₀' hpos, dist_eq_norm]
  calc ‖⟪w, z⟫_𝕜‖ = ‖⟪w, z - p⟫_𝕜‖ := by
        rw [inner_sub_right, Submodule.inner_left_of_mem_orthogonal hp hw, sub_zero]
    _ ≤ ‖w‖ * ‖z - p‖ := norm_inner_le_norm w (z - p)

end Submodule

end TauCeti
