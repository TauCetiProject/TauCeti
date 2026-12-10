/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Box
public import TauCeti.Analysis.Optimization.Online.FollowTheRegularizedLeader
public import TauCeti.Analysis.Optimization.Online.GradientDescent
public import TauCeti.Analysis.Optimization.Online.MirrorDescent

import TauCeti.Order.Filter.Extr

/-!
# The Euclidean regularizer

On a real inner product space `E`, take the regularizer, or mirror map, `ψ y = ‖y‖ ^ 2 / 2` and
the linear losses `g t = ⟪v t, ·⟫` given by vectors `v t`. Let `K` be a nonempty complete convex
subset of `E`. Then both follow the regularized leader and mirror descent become projected
gradient methods.

* Follow the regularized leader minimizes `‖y‖ ^ 2 / 2 + η * ⟪∑_{s < t} v s, y⟫` over `K`, which
  is `‖-(η • ∑_{s < t} v s) - y‖ ^ 2 / 2` up to a constant. So it plays the metric projection of
  `-(η • ∑_{s < t} v s)` onto `K`: it is lazy projection, which accumulates the gradient steps
  without projecting and projects only to play.
* The Bregman divergence of `ψ` is `‖y - x‖ ^ 2 / 2`, and a mirror descent step minimizes
  `η * ⟪v t, y⟫ + ‖y - x t‖ ^ 2 / 2`, which is `‖x t - η • v t - y‖ ^ 2 / 2` up to a constant.
  So `x (t + 1)` is the metric projection of `x t - η • v t`: mirror descent is online gradient
  descent with the constant step `η`, started in `K`.

On a coordinate box of `EuclideanSpace ℝ ι` the metric projection clips each coordinate to its
interval, so there the iterates of follow the regularized leader are the coordinatewise clippings
of `-η * ∑_{s < t} v s i`.

## Main results

* `TauCeti.OnlineConvexOptimization.isFTRL_norm_sq_div_two_iff`: follow the regularized leader
  with the regularizer `‖·‖ ^ 2 / 2` plays the metric projections of `-(η • ∑_{s < t} v s)`.
* `TauCeti.OnlineConvexOptimization.isFTRL_norm_sq_div_two_preimage_ofLp_Icc_iff`: on a
  coordinate box, its iterates are the coordinatewise clippings of `-η * ∑_{s < t} v s i`.
* `TauCeti.OnlineConvexOptimization.isMirrorDescent_norm_sq_div_two_iff`: mirror descent with the
  mirror map `‖·‖ ^ 2 / 2` is online gradient descent with a constant step, started in `K`.

## References

* F. Orabona, *A modern introduction to online learning*, arXiv:1912.13213, Chapter 6 (online
  mirror descent with the Euclidean mirror map) and Chapter 7 (follow the regularized leader with
  linearized losses and the squared Euclidean norm as regularizer).
-/

public section

open Finset Set
open scoped RealInnerProductSpace

namespace TauCeti.OnlineConvexOptimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E} {η : ℝ}
  {v : ℕ → E} {x : ℕ → E}

/-- **Follow the regularized leader with the Euclidean regularizer is lazy projection.** For a
nonempty complete convex set `K`, the sequence `x` consists of iterates of follow the regularized
leader with the regularizer `‖·‖ ^ 2 / 2`, the step `η` and the linear losses `⟪v t, ·⟫` exactly
when every `x t` is the metric projection of `-(η • ∑_{s < t} v s)` onto `K`. -/
theorem isFTRL_norm_sq_div_two_iff (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) :
    IsFTRL K (fun y ↦ ‖y‖ ^ 2 / 2) η (fun t ↦ innerSL ℝ (v t)) x ↔
      ∀ t, x t = metricProj K (-(η • ∑ s ∈ range t, v s)) := by
  have hobj (t : ℕ) : (fun y ↦ ‖y‖ ^ 2 / 2 + η * ∑ s ∈ range t, innerSL ℝ (v s) y) =
      fun y ↦ ‖y‖ ^ 2 / 2 + ⟪η • ∑ s ∈ range t, v s, y⟫ := by
    funext y
    simp only [innerSL_apply_apply, real_inner_smul_left, sum_inner]
  simp only [isFTRL_iff, hobj]
  refine forall_congr' fun t ↦
    ⟨fun ⟨hm, hmin⟩ ↦ ((isMinOn_norm_sq_div_two_add_inner_iff hc hK _ hm).1 hmin).symm,
      fun h ↦ ?_⟩
  have hm : x t ∈ K := h ▸ metricProj_mem hne hc hK _
  exact ⟨hm, (isMinOn_norm_sq_div_two_add_inner_iff hc hK _ hm).2 h.symm⟩

/-- **Follow the regularized leader on a coordinate box clips coordinatewise.** For `a ≤ b`, the
sequence `x` consists of iterates of follow the regularized leader on the box
`WithLp.ofLp ⁻¹' Set.Icc a b` of `EuclideanSpace ℝ ι`, with the regularizer `‖·‖ ^ 2 / 2`, the
step `η` and the linear losses `⟪v t, ·⟫`, exactly when every coordinate `x t i` is
`-η * ∑_{s < t} v s i` clipped to `[a i, b i]`. -/
theorem isFTRL_norm_sq_div_two_preimage_ofLp_Icc_iff {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : a ≤ b) {v x : ℕ → EuclideanSpace ℝ ι} :
    IsFTRL (WithLp.ofLp ⁻¹' Icc a b) (fun y ↦ ‖y‖ ^ 2 / 2) η (fun t ↦ innerSL ℝ (v t)) x ↔
      ∀ t i, x t i = min (b i) (max (a i) (-(η * ∑ s ∈ range t, v s i))) := by
  have hne : (WithLp.ofLp ⁻¹' Icc a b : Set (EuclideanSpace ℝ ι)).Nonempty :=
    ⟨WithLp.toLp 2 a, left_mem_Icc.2 hab⟩
  rw [isFTRL_norm_sq_div_two_iff hne (isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)).isComplete
    ((convex_Icc a b).linear_preimage (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap)]
  simp only [metricProj_preimage_ofLp_Icc hab, PiLp.ext_iff, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]

/-- **Mirror descent with the Euclidean mirror map is online gradient descent.** For a complete
convex set `K`, the sequence `x` consists of iterates of mirror descent with the mirror
map `‖·‖ ^ 2 / 2`, the step `η` and the linear losses `⟪v t, ·⟫` exactly when it starts in `K`
and is online gradient descent with the constant step `η`, that is
`x (t + 1) = metricProj K (x t - η • v t)` for every `t`. -/
theorem isMirrorDescent_norm_sq_div_two_iff (hc : IsComplete K) (hK : Convex ℝ K) :
    IsMirrorDescent K (fun y ↦ ‖y‖ ^ 2 / 2) η (fun t ↦ innerSL ℝ (v t)) x ↔
      x 0 ∈ K ∧ x = ogd K (fun _ ↦ η) v (x 0) := by
  -- Up to a constant, a step minimizes `‖y‖ ^ 2 / 2 + ⟪η • v t - x t, y⟫` over `K`, whose
  -- minimizer is the metric projection of `x t - η • v t`.
  have hstep (t : ℕ) (hm : x (t + 1) ∈ K) :
      IsMinOn (fun y ↦ η * innerSL ℝ (v t) y + bregmanDiv (fun y : E ↦ ‖y‖ ^ 2 / 2) y (x t)) K
          (x (t + 1)) ↔ x (t + 1) = metricProj K (x t - η • v t) := by
    have hobj : (fun y ↦ η * innerSL ℝ (v t) y + bregmanDiv (fun y : E ↦ ‖y‖ ^ 2 / 2) y (x t)) =
        fun y ↦ ‖y‖ ^ 2 / 2 + ⟪η • v t - x t, y⟫ + ‖x t‖ ^ 2 / 2 := by
      funext y
      rw [bregmanDiv_norm_sq_div_two, norm_sub_sq_real, inner_sub_left, real_inner_smul_left,
        innerSL_apply_apply, real_inner_comm (x t) y]
      ring
    rw [hobj, isMinOn_add_const, isMinOn_norm_sq_div_two_add_inner_iff hc hK _ hm, neg_sub,
      eq_comm]
  constructor
  · intro hx
    refine ⟨hx.mem 0, funext fun t ↦ ?_⟩
    induction t with
    | zero => exact (ogd_zero K _ v (x 0)).symm
    | succ t ih =>
      rw [ogd_succ, ← ih]
      exact (hstep t (hx.mem (t + 1))).1 (hx.isMinOn t)
  · rintro ⟨h0, hx⟩
    have hrec (t : ℕ) : x (t + 1) = metricProj K (x t - η • v t) := by
      rw [congrFun hx (t + 1), ogd_succ, ← congrFun hx t]
    have hmem : ∀ t, x t ∈ K
      | 0 => h0
      | t + 1 => hrec t ▸ metricProj_mem ⟨x 0, h0⟩ hc hK _
    exact isMirrorDescent_iff.2 fun t ↦ ⟨hmem t, (hstep t (hmem (t + 1))).2 (hrec t)⟩

end TauCeti.OnlineConvexOptimization
