/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Analysis.Convex.Bregman
public import TauCeti.Analysis.Optimization.Online.Regret

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Function.Minimizer
import TauCeti.Analysis.Convex.Strong

/-!
# Mirror descent

Let `K` be a subset of a real normed space `F`, `ψ : F → ℝ` a mirror map, `η` a step size and
`g t` continuous linear functionals, the linear losses. Mirror descent starts at a point
`x 0 ∈ K` and moves at round `t` to a minimizer over `K` of `y ↦ η * g t y + bregmanDiv ψ y (x t)`:
it trades the new linear loss against the Bregman divergence from the current iterate. For
`ψ = ‖·‖ ^ 2 / 2` on a real inner product space the minimizer is the metric projection of
`x t - η • g t` onto `K`, so mirror descent generalizes online gradient descent with constant
step; for the negative entropy on the probability simplex it is the exponentiated gradient method.

This file proves its regret bound: if `ψ` is `μ`-strongly convex on `K` with `μ > 0`, `η > 0`
and `ψ` is differentiable at the iterates, then against every `u ∈ K`

`∑_{t < T} g t (x t - u) ≤ bregmanDiv ψ u (x 0) / η + η / (2 * μ) * ∑_{t < T} ‖g t‖ ^ 2`,

where `‖g t‖` is the operator norm, that is the dual norm. By the linearization of the regret,
the same bound holds for the regret on convex losses `f t` of which `g t` is a subgradient at the
iterate `x t`.

The proof combines, at each round, the first-order condition at the constrained minimizer
`x (t + 1)` with the three-point identity of Bregman divergences. The divergence from the
comparator then decreases by at least `η * g t (x t - u)` minus a term bounded by
`η ^ 2 / (2 * μ) * ‖g t‖ ^ 2` through strong convexity, and the divergences telescope. Only
differentiability of `ψ` at the iterates is used, not on an open set containing them.

The iterates exist and are unique for each start in `K` when `K` is complete and `ψ` is lower
semicontinuous on `K`.

## Main definitions

* `TauCeti.OnlineConvexOptimization.IsMirrorDescent K ψ η g x`: each `x t` lies in `K` and
  `x (t + 1)` minimizes `y ↦ η * g t y + bregmanDiv ψ y (x t)` over `K`.

## Main results

* `TauCeti.OnlineConvexOptimization.existsUnique_isMirrorDescent`: for a lower semicontinuous
  mirror map that is strongly convex with positive modulus on a complete set, the iterates of
  mirror descent from a given start in the set exist and are unique.
* `TauCeti.OnlineConvexOptimization.sum_apply_sub_le_of_isMirrorDescent`: the regret bound on the
  linear losses.
* `TauCeti.OnlineConvexOptimization.regret_le_of_isMirrorDescent`: the regret bound on convex
  losses with subgradients `g t`.

## References

* F. Orabona, *A modern introduction to online learning*, arXiv:1912.13213, Lemma 6.10 and
  Theorem 6.11, with constant step `η`.
* S. Bubeck, *Convex optimization: algorithms and complexity*, Foundations and Trends in Machine
  Learning 8 (2015), Theorem 4.2.
* E. Hazan, *Introduction to online convex optimization*, 2nd ed., MIT Press, 2022, Theorem 5.6.
-/

public section

open Finset

namespace TauCeti.OnlineConvexOptimization

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Set F} {ψ : F → ℝ} {μ η : ℝ} {g : ℕ → StrongDual ℝ F} {x : ℕ → F}

/-- The sequence `x` consists of iterates of mirror descent on `K` with the mirror map `ψ`, the
step `η` and the linear losses `g`: for every `t`, `x t` lies in `K` and `x (t + 1)` minimizes
`y ↦ η * g t y + bregmanDiv ψ y (x t)` over `K`. -/
def IsMirrorDescent (K : Set F) (ψ : F → ℝ) (η : ℝ) (g : ℕ → StrongDual ℝ F) (x : ℕ → F) :
    Prop :=
  ∀ t, x t ∈ K ∧ IsMinOn (fun y ↦ η * g t y + bregmanDiv ψ y (x t)) K (x (t + 1))

theorem isMirrorDescent_iff :
    IsMirrorDescent K ψ η g x ↔
      ∀ t, x t ∈ K ∧ IsMinOn (fun y ↦ η * g t y + bregmanDiv ψ y (x t)) K (x (t + 1)) :=
  Iff.rfl

namespace IsMirrorDescent

/-- Each iterate of mirror descent lies in `K`. -/
theorem mem (hx : IsMirrorDescent K ψ η g x) (t : ℕ) : x t ∈ K :=
  (hx t).1

/-- The iterate `x (t + 1)` minimizes `y ↦ η * g t y + bregmanDiv ψ y (x t)` over `K`. -/
theorem isMinOn (hx : IsMirrorDescent K ψ η g x) (t : ℕ) :
    IsMinOn (fun y ↦ η * g t y + bregmanDiv ψ y (x t)) K (x (t + 1)) :=
  (hx t).2

end IsMirrorDescent

/-- The objective of a mirror descent step is the mirror map plus a continuous affine function. -/
private theorem mul_add_bregmanDiv_eq (ψ : F → ℝ) (η : ℝ) (φ : StrongDual ℝ F) (z : F) :
    (fun y ↦ η * φ y + bregmanDiv ψ y z) =
      fun y ↦ ψ y + ((η • φ - fderiv ℝ ψ z) y + (fderiv ℝ ψ z z - ψ z)) := by
  funext y
  simp only [bregmanDiv_def, sub_apply, smul_apply, smul_eq_mul, map_sub]
  ring

/-- **Existence and uniqueness of the iterates of mirror descent.** If `K` is complete and the
mirror map `ψ` is lower semicontinuous and `μ`-strongly convex on `K` with `μ > 0`, then for every
step `η`, linear losses `g` and start `x₀ ∈ K` there is exactly one sequence of iterates of mirror
descent starting at `x₀`. -/
theorem existsUnique_isMirrorDescent (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ)
    (hlsc : LowerSemicontinuousOn ψ K) (hK : IsComplete K) (η : ℝ) (g : ℕ → StrongDual ℝ F)
    {x₀ : F} (hx₀ : x₀ ∈ K) : ∃! x, x 0 = x₀ ∧ IsMirrorDescent K ψ η g x := by
  -- Each step minimizes the mirror map plus an affine function, which has a unique minimizer.
  have h t z : ∃! y, y ∈ K ∧ IsMinOn (fun y ↦ η * g t y + bregmanDiv ψ y z) K y := by
    rw [mul_add_bregmanDiv_eq]
    have hlin : ConvexOn ℝ K fun y ↦ (η • g t - fderiv ℝ ψ z) y + (fderiv ℝ ψ z z - ψ z) :=
      (((η • g t - fderiv ℝ ψ z : StrongDual ℝ F) : F →ₗ[ℝ] ℝ).convexOn hψ.1).add_const _
    have hcont : Continuous fun y ↦ (η • g t - fderiv ℝ ψ z) y + (fderiv ℝ ψ z z - ψ z) := by
      fun_prop
    simpa only [Pi.add_def] using (hψ.add_convexOn hlin).existsUnique_isMinOn hμ hK ⟨x₀, hx₀⟩
      (hlsc.add (hcont.lowerSemicontinuous.lowerSemicontinuousOn K))
  choose next hnext huniq using h
  -- The iterates are obtained by applying the unique minimizer of each step in turn.
  let x : ℕ → F := fun n ↦ Nat.rec x₀ (fun t y ↦ next t y) n
  have hxK : ∀ t, x t ∈ K
    | 0 => hx₀
    | t + 1 => (hnext t (x t)).1
  refine ⟨x, ⟨rfl, fun t ↦ ⟨hxK t, (hnext t (x t)).2⟩⟩, fun y ⟨hy₀, hy⟩ ↦ funext fun n ↦ ?_⟩
  induction n with
  | zero => exact hy₀
  | succ n ih =>
    have := huniq n (y n) (y (n + 1)) ⟨hy.mem (n + 1), hy.isMinOn n⟩
    rw [this, ih]

/-- One round of mirror descent: the Bregman divergence from the comparator `u ∈ K` decreases
from `x t` to `x (t + 1)` by at least `η * g t (x t - u) - η ^ 2 / (2 * μ) * ‖g t‖ ^ 2`. -/
private theorem mul_apply_sub_le (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ) (hη : 0 < η)
    (hx : IsMirrorDescent K ψ η g x) {t : ℕ} (hdt : DifferentiableAt ℝ ψ (x t))
    (hdt' : DifferentiableAt ℝ ψ (x (t + 1))) {u : F} (hu : u ∈ K) :
    η * g t (x t - u) ≤
      bregmanDiv ψ u (x t) - bregmanDiv ψ u (x (t + 1)) + η ^ 2 / (2 * μ) * ‖g t‖ ^ 2 := by
  have hb : x (t + 1) ∈ K := hx.mem (t + 1)
  -- The first-order condition at the constrained minimizer `x (t + 1)`, in the direction of `u`.
  have hmin := hx.isMinOn t
  rw [mul_add_bregmanDiv_eq] at hmin
  have hd : HasFDerivAt
      (fun y ↦ ψ y + ((η • g t - fderiv ℝ ψ (x t)) y + (fderiv ℝ ψ (x t) (x t) - ψ (x t))))
      (fderiv ℝ ψ (x (t + 1)) + (η • g t - fderiv ℝ ψ (x t))) (x (t + 1)) :=
    hdt'.hasFDerivAt.add ((η • g t - fderiv ℝ ψ (x t)).hasFDerivAt.add_const _)
  have h0 := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (hψ.1.segment_subset hb hu))
  -- The three-point identity at `u`, `x (t + 1)`, `x t`.
  have h3 := bregmanDiv_add_bregmanDiv ψ u (x (t + 1)) (x t)
  -- Strong convexity bounds the divergence between consecutive iterates from below.
  have hlow := hψ.mul_norm_sub_sq_le_bregmanDiv hb (hx.mem t) hdt
  -- The new linear loss is bounded by its dual norm, and `η r G - μ / 2 r ^ 2` by its maximum.
  have hg : η * g t (x t - x (t + 1)) ≤ η * (‖g t‖ * ‖x (t + 1) - x t‖) := by
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    rw [norm_sub_rev]
    exact (Real.le_norm_self _).trans ((g t).le_opNorm _)
  have hq : η * (‖g t‖ * ‖x (t + 1) - x t‖) - μ / 2 * ‖x (t + 1) - x t‖ ^ 2 ≤
      η ^ 2 / (2 * μ) * ‖g t‖ ^ 2 := by
    have hsq := div_nonneg (sq_nonneg (η * ‖g t‖ - μ * ‖x (t + 1) - x t‖))
      (by positivity : (0 : ℝ) ≤ 2 * μ)
    have e : (η * ‖g t‖ - μ * ‖x (t + 1) - x t‖) ^ 2 / (2 * μ) = η ^ 2 / (2 * μ) * ‖g t‖ ^ 2 -
        η * (‖g t‖ * ‖x (t + 1) - x t‖) + μ / 2 * ‖x (t + 1) - x t‖ ^ 2 := by
      field_simp
      ring
    linarith
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, map_sub] at h0 h3 hg ⊢
  linarith

/-- **The regret bound of mirror descent** on linear losses. If the mirror map `ψ` is
`μ`-strongly convex on `K` with `μ > 0`, `η > 0`, `x` are the iterates of mirror descent and `ψ`
is differentiable at `x t` for every `t ≤ T`, then for every `u ∈ K` the regret on the linear
losses `g t` satisfies
`∑_{t < T} g t (x t - u) ≤ bregmanDiv ψ u (x 0) / η + η / (2 * μ) * ∑_{t < T} ‖g t‖ ^ 2`. -/
theorem sum_apply_sub_le_of_isMirrorDescent (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ)
    (hη : 0 < η) (hx : IsMirrorDescent K ψ η g x) {T : ℕ}
    (hd : ∀ t ≤ T, DifferentiableAt ℝ ψ (x t)) {u : F} (hu : u ∈ K) :
    ∑ t ∈ range T, g t (x t - u) ≤
      bregmanDiv ψ u (x 0) / η + η / (2 * μ) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
  -- The divergences from the comparator telescope.
  have htel : ∀ n ≤ T, η * ∑ t ∈ range n, g t (x t - u) ≤
      bregmanDiv ψ u (x 0) - bregmanDiv ψ u (x n) +
        η ^ 2 / (2 * μ) * ∑ t ∈ range n, ‖g t‖ ^ 2 := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := mul_apply_sub_le hψ hμ hη hx (hd n (by omega)) (hd (n + 1) hn) hu
      simp only [sum_range_succ, mul_add]
      linarith [ih (by omega)]
  -- The last divergence is nonnegative.
  have hlast : 0 ≤ bregmanDiv ψ u (x T) :=
    (by positivity : 0 ≤ μ / 2 * ‖u - x T‖ ^ 2).trans
      (hψ.mul_norm_sub_sq_le_bregmanDiv hu (hx.mem T) (hd T le_rfl))
  have hrhs : bregmanDiv ψ u (x 0) / η + η / (2 * μ) * ∑ t ∈ range T, ‖g t‖ ^ 2 =
      (bregmanDiv ψ u (x 0) + η ^ 2 / (2 * μ) * ∑ t ∈ range T, ‖g t‖ ^ 2) / η := by
    field_simp
  rw [hrhs, le_div_iff₀ hη]
  linarith [htel T le_rfl]

/-- **The regret bound of mirror descent.** If the mirror map `ψ` is `μ`-strongly convex on `K`
with `μ > 0`, `η > 0`, `x` are the iterates of mirror descent for the linear losses `g`, `ψ` is
differentiable at `x t` for every `t ≤ T`, and `u ∈ K` is a comparator at which each `g t` with
`t < T` satisfies the subgradient inequality `f t (x t) + g t (u - x t) ≤ f t u` of the loss `f t`
at `x t`, then
`regret f x T u ≤ bregmanDiv ψ u (x 0) / η + η / (2 * μ) * ∑_{t < T} ‖g t‖ ^ 2`. This holds in
particular when each `g t` is a subgradient of `f t` at `x t` relative to `K`. -/
theorem regret_le_of_isMirrorDescent (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ) (hη : 0 < η)
    (hx : IsMirrorDescent K ψ η g x) (f : ℕ → F → ℝ) {T : ℕ}
    (hd : ∀ t ≤ T, DifferentiableAt ℝ ψ (x t)) {u : F} (hu : u ∈ K)
    (hf : ∀ t < T, f t (x t) + g t (u - x t) ≤ f t u) :
    regret f x T u ≤ bregmanDiv ψ u (x 0) / η + η / (2 * μ) * ∑ t ∈ range T, ‖g t‖ ^ 2 :=
  (regret_le_sum_apply_sub f x g hf).trans
    (sum_apply_sub_le_of_isMirrorDescent hψ hμ hη hx hd hu)

end TauCeti.OnlineConvexOptimization
