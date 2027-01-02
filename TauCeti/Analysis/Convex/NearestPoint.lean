/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# Supporting functionals at nearest points of convex sets

Let `u` be a point of a convex set `s` in a real normed space nearest to a point `x ∉ s`. Then
`s` is supported at `u` by a continuous linear functional `f` of norm one with
`f (u - x) = dist x u` (`Convex.exists_norm_eq_one_isMinOn_and_apply_sub_eq_dist`): the
hyperplane `f = f u` separates `s` from the open ball about `x` through `u`, and the functional
is normed by the direction from `x` to `u`. In an inner product space `f` is the inner product
with the unit vector from `x` to `u`, which is the variational inequality characterizing the
orthogonal projection onto `s`; in a general normed space `f` need not be unique.

This is the first-order condition at a nearest point that error bounds for systems of linear
inequalities rest on: the functional `f` is then a nonnegative combination of the constraints
active at `u`.
-/

public section

open Metric Set

/-- **A norming functional at a nearest point.** If `u` is a point of a convex set `s` nearest to
a point `x ≠ u`, some continuous linear functional `f` of norm one is minimized over `s` at `u` and
takes the value `f (u - x) = dist x u`. -/
theorem Convex.exists_norm_eq_one_isMinOn_and_apply_sub_eq_dist {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s) {x u : E}
    (hu : u ∈ s) (hux : infDist x s = dist x u) (hxu : x ≠ u) :
    ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ IsMinOn f s u ∧ f (u - x) = dist x u := by
  set d := dist x u
  have hd : 0 < d := dist_pos.2 hxu
  -- Separate the open ball about `x` of radius `d` from `s`; the point `u` lies on its boundary.
  have hdisj : Disjoint (ball x d) s := disjoint_left.2 fun y hy hys ↦ by
    have := hux ▸ infDist_le_dist_of_mem (x := x) hys
    rw [mem_ball, dist_comm] at hy
    linarith
  obtain ⟨g, σ, hball, hsg⟩ := geometric_hahn_banach_open (convex_ball x d) isOpen_ball hs hdisj
  have hgu : g u ≤ σ := by
    have hcl : closure (ball x d) ⊆ {y | g y ≤ σ} :=
      closure_minimal (fun y hy ↦ (hball y hy).le) (isClosed_le g.continuous continuous_const)
    rw [closure_ball x hd.ne'] at hcl
    exact hcl (by rw [mem_closedBall, dist_comm])
  -- Moving from `x` by `d • v` with `‖v‖ < 1` stays in the ball, so `d * g v < g (u - x)`.
  have hlt (v : E) (hv : ‖v‖ < 1) : d * g v < g (u - x) := by
    have hmem : x + d • v ∈ ball x d := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le]
      exact mul_lt_of_lt_one_right hd hv
    have h := (hball _ hmem).trans_le (hsg u hu)
    rw [map_add, map_smul, smul_eq_mul] at h
    rw [map_sub]
    linarith
  -- Hence `g (u - x) = d * ‖g‖`, and `g ≠ 0`.
  have hnorm : g (u - x) = d * ‖g‖ := by
    refine le_antisymm ?_ (le_of_not_gt fun hlt' ↦ ?_)
    · calc g (u - x) ≤ ‖g‖ * ‖u - x‖ := (le_abs_self _).trans (g.le_opNorm _)
        _ = d * ‖g‖ := by rw [← dist_eq_norm, dist_comm, mul_comm]
    · obtain ⟨v, hv, hgv⟩ := g.exists_lt_apply_of_lt_opNorm
        ((div_lt_iff₀' hd).2 hlt')
      rcases le_or_gt 0 (g v) with h | h
      · rw [Real.norm_of_nonneg h, div_lt_iff₀' hd] at hgv
        exact (hlt v hv).not_gt hgv
      · rw [Real.norm_of_nonpos h.le, div_lt_iff₀' hd] at hgv
        exact (hlt (-v) (by rwa [norm_neg])).not_gt (by simpa using hgv)
  have hg0 : 0 < ‖g‖ := by
    refine (norm_nonneg g).lt_of_ne fun h ↦ ?_
    have := hlt 0 (by simp)
    rw [hnorm, ← h] at this
    simp at this
  refine ⟨‖g‖⁻¹ • g, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg0.ne'],
    fun y hy ↦ ?_, ?_⟩
  · simp only [smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hgu.trans (hsg y hy)) (inv_nonneg.2 hg0.le)
  · rw [smul_apply, hnorm, smul_eq_mul]
    field_simp
