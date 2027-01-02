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
import TauCeti.Analysis.Normed.Module.Dual.Basic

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
  -- The bound on the ball says `g x + d * ‖g‖ ≤ σ`, so `g (u - x) = d * ‖g‖`.
  obtain ⟨hgx, hgn⟩ := (StrongDual.re_apply_lt_and_add_mul_norm_le_iff (f := g) hd).2 hball
  simp only [RCLike.re_to_real] at hgx hgn
  have hσ := hsg u hu
  have hle : g (u - x) ≤ d * ‖g‖ := by
    calc g (u - x) ≤ ‖g‖ * ‖u - x‖ := (le_abs_self _).trans (g.le_opNorm _)
      _ = d * ‖g‖ := by rw [← dist_eq_norm, dist_comm, mul_comm]
  have hnorm : g (u - x) = d * ‖g‖ := le_antisymm hle (by rw [map_sub]; linarith)
  have hgu : g u ≤ σ := by rw [map_sub] at hle; linarith
  have hg0 : 0 < ‖g‖ := by
    refine pos_of_mul_pos_right (a := d) ?_ hd.le
    rw [← hnorm, map_sub]
    linarith
  refine ⟨‖g‖⁻¹ • g, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg0.ne'],
    fun y hy ↦ ?_, ?_⟩
  · simp only [smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hgu.trans (hsg y hy)) (inv_nonneg.2 hg0.le)
  · rw [smul_apply, hnorm, smul_eq_mul]
    field_simp
