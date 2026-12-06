/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import TauCeti.Analysis.Convex.HarnackChain

/-!
# Harnack chains inside a ball

A comparison valid on every ball whose fixed enlargement stays in a given ball extends to
each smaller concentric ball. The number of links depends only on the enlargement factor and
the ratio of the two concentric radii.
-/

public section

open Metric Set

namespace Metric

/-- Local comparisons on balls with a fixed safety margin give one comparison on the
concentric ball of radius `θ * R`. The chain length is independent of the function, the
radius, the error term and the normed space. -/
theorem exists_le_pow_mul_add_mul_of_mem_ball (L : ℝ) {θ : ℝ} (hθ : θ < 1) :
    ∃ N : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E],
      ∀ {x₀ : E} {R C K : ℝ} (u : E → ℝ), 0 < R → 1 ≤ C → 0 ≤ K →
      (∀ (p : E) {r : ℝ}, 0 < r → r ≤ R → closedBall p (L * r) ⊆ ball x₀ R →
        ∀ q ∈ ball p r, u p ≤ C * (u q + K)) →
      ∀ x ∈ ball x₀ (θ * R), ∀ y ∈ ball x₀ (θ * R), u x ≤ C ^ N * (u y + N * K) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max 4 (4 * L / (1 - θ)))
  have hN₄ := (le_max_left _ _).trans hN
  have hLN := (div_le_iff₀ (sub_pos.mpr hθ)).mp ((le_max_right _ _).trans hN)
  refine ⟨N, fun {E} _ _ {x₀ R C K} u hR hC hK hloc ↦ ?_⟩
  let t := 2 * R / (N : ℝ)
  have hN₀ : 0 < (N : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hN₄
  have ht : 0 < t := div_pos (by positivity) hN₀
  have hNt : (N : ℝ) * t = 2 * R := by dsimp only [t]; field_simp
  have hsmall : 2 * t ≤ R := by nlinarith [mul_le_mul_of_nonneg_right hN₄ ht.le]
  have hlarge : L * (2 * t) ≤ (1 - θ) * R := calc
    _ = (4 * L) * t / 2 := by ring
    _ ≤ ((N : ℝ) * (1 - θ)) * t / 2 := by gcongr
    _ = (1 - θ) * ((N : ℝ) * t) / 2 := by ring
    _ = _ := by rw [hNt]; ring
  have hstep (p : E) (hp : p ∈ ball x₀ (θ * R)) (q : E) (_ : q ∈ ball x₀ (θ * R))
      (hpq : dist p q ≤ t) : u p ≤ C * (u q + K) := by
    apply hloc p (show 0 < 2 * t by positivity) hsmall
    · intro z hz
      exact mem_ball.mpr ((dist_triangle z p x₀).trans_lt (by
        nlinarith [(mem_closedBall.mp hz).trans hlarge, mem_ball.mp hp]))
    · rw [mem_ball, dist_comm]
      linarith
  intro x hx y hy
  apply (convex_ball x₀ (θ * R)).le_pow_mul_add_mul_of_dist_le_mul hC hK hstep N hx hy
  rw [hNt]
  have hθR := mul_le_mul_of_nonneg_right hθ.le hR.le
  have hy' := mem_ball.mp hy
  rw [dist_comm y x₀] at hy'
  exact (dist_triangle x x₀ y).trans (by linarith [mem_ball.mp hx])

end Metric
