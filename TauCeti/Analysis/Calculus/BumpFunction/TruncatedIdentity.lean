/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Compactly supported truncations of the identity

On a finite-dimensional real normed space `F` there is a sequence of compactly supported smooth maps
`Φ n : F → F` that do not increase the norm, have uniformly bounded derivatives, and agree with the
identity near every given point for large `n`
(`TauCeti.exists_seq_contDiff_hasCompactSupport_eventuallyEq_id`). Composition with `Φ n`
truncates an unbounded map `u` into `F` to a bounded map `Φ n ∘ u`, with
`‖D(Φ n ∘ u)‖ ≤ C ‖Du‖` for a constant `C` that does not depend on `n`.

Near a single point there are such maps with values in a prescribed ball
(`TauCeti.exists_contDiff_hasCompactSupport_eventuallyEq_id_mem_ball`). Composing with one of them
extends the germ at the origin of a map given on a ball to a map on the whole space.
-/

public section

open Filter Metric
open scoped ContDiff Topology

namespace TauCeti

/-- On a finite-dimensional real normed space there are compactly supported smooth maps `Φ n` with
`‖Φ n y‖ ≤ ‖y‖` and uniformly bounded derivatives, such that for every `y` the map `Φ n` is the
identity near `y` for large `n`. -/
theorem exists_seq_contDiff_hasCompactSupport_eventuallyEq_id (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ (Φ : ℕ → F → F) (C : ℝ), (∀ n, ContDiff ℝ ∞ (Φ n)) ∧ (∀ n, HasCompactSupport (Φ n)) ∧
      (∀ n y, ‖Φ n y‖ ≤ ‖y‖) ∧ (∀ n y, ‖fderiv ℝ (Φ n) y‖ ≤ C) ∧
      ∀ y, ∀ᶠ n in atTop, Φ n =ᶠ[𝓝 y] id := by
  -- `Φ₀ = b · id` for a bump function `b`, and `Φ n` is `Φ₀` rescaled by `n + 1`.
  let b : ContDiffBump (0 : F) := ⟨1, 2, one_pos, one_lt_two⟩
  let Φ₀ : F → F := fun y ↦ b y • y
  have hΦ₀ : ContDiff ℝ ∞ Φ₀ := b.contDiff.smul contDiff_id
  have hΦ₀c : HasCompactSupport Φ₀ := b.hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := (hΦ₀.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hΦ₀c.fderiv ℝ)
  have hpos (n : ℕ) : (0 : ℝ) < n + 1 := n.cast_add_one_pos
  refine ⟨fun n y ↦ ((n : ℝ) + 1) • Φ₀ (((n : ℝ) + 1)⁻¹ • y), C, fun n ↦ ?_, fun n ↦ ?_,
    fun n y ↦ ?_, fun n y ↦ ?_, fun y ↦ ?_⟩
  · exact (hΦ₀.comp (contDiff_const_smul _)).const_smul _
  · exact (hΦ₀c.comp_homeomorph
      (Homeomorph.smulOfNeZero _ (inv_ne_zero (hpos n).ne'))).smul_left
  · simp only [Φ₀, smul_comm _ (b _), smul_inv_smul₀ (hpos n).ne', norm_smul,
      Real.norm_of_nonneg b.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg y) b.le_one
  · have hd : DifferentiableAt ℝ (fun z ↦ Φ₀ (((n : ℝ) + 1)⁻¹ • z)) y :=
      (hΦ₀.comp (contDiff_const_smul _)).differentiable (by simp) y
    rw [fderiv_fun_const_smul hd, fderiv_comp_smul (f := Φ₀), smul_inv_smul₀ (hpos n).ne']
    exact hC _
  · obtain ⟨m, hm⟩ := exists_nat_gt ‖y‖
    filter_upwards [eventually_ge_atTop m] with n hn
    have hyn : ‖y‖ < (n : ℝ) + 1 :=
      hm.trans ((Nat.cast_le.2 hn).trans_lt (lt_add_one _))
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hyn] with z hz
    have hb : b (((n : ℝ) + 1)⁻¹ • z) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hpos n).le)]
      exact inv_mul_le_one_of_le₀ hz.le (hpos n).le)
    simp only [Φ₀, hb, one_smul, smul_inv_smul₀ (hpos n).ne', id]

/-- On a finite-dimensional space there is a smooth compactly supported map with values in the ball
`B(0, r)` which is the identity near the origin. -/
theorem exists_contDiff_hasCompactSupport_eventuallyEq_id_mem_ball (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {r : ℝ} (hr : 0 < r) :
    ∃ κ : V → V, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧ (∀ y, κ y ∈ ball 0 r) ∧
      κ =ᶠ[𝓝 0] id := by
  let b : ContDiffBump (0 : V) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun y ↦ b y • y, b.contDiff.smul contDiff_id, b.hasCompactSupport.smul_right,
    fun y ↦ ?_, b.eventuallyEq_one.mono fun y hy ↦ by simp [hy]⟩
  by_cases hy : y ∈ ball (0 : V) r
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg b.nonneg] at *
    exact (mul_le_of_le_one_left (norm_nonneg y) b.le_one).trans_lt hy
  · dsimp only
    rw [b.zero_of_le_dist (by rw [mem_ball, not_lt] at hy; exact (half_le_self hr.le).trans hy),
      zero_smul]
    exact mem_ball_self hr

end TauCeti
