/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Optimization.TrustRegion.CauchyPoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Global convergence of trust-region methods

The basic trust-region method (Nocedal and Wright, *Numerical Optimization*, 2nd ed.,
Algorithm 4.1) minimizes a smooth `f` on a real Hilbert space as follows. At the iterate `x k`
with radius `Δ k` it chooses a step `p k` that decreases the quadratic model
`TauCeti.trModel (∇ f (x k)) (B k)`, compares the actual reduction `f (x k) - f (x k + p k)` with
the predicted reduction `-trModel (∇ f (x k)) (B k) (p k)`, accepts the step if their ratio
exceeds a threshold `η`, and shrinks, keeps or expands the radius according to that ratio.

This file defines

* `TauCeti.trRatio`: the ratio of actual to predicted reduction (Nocedal–Wright (4.4));
* `TauCeti.IsTrustRegionRun`: the predicate that sequences of iterates, steps and radii form a
  run of Algorithm 4.1 whose steps have length at most `γ` times the radius and decrease the
  model by at least `c₁` times the Cauchy decrease `TauCeti.cauchyBound` (Nocedal–Wright (4.20)).

The main results are

* `TauCeti.abs_trRatio_sub_one_le`: a second-order Taylor bound on `f` makes the ratio close to
  `1` for short steps;
* `TauCeti.IsTrustRegionRun.frequently_norm_gradient_lt`: for `0 ≤ η < 1/4`, if `f` is bounded
  below on the initial sublevel set, differentiable with Lipschitz gradient on a neighbourhood of
  it, and the model Hessians are bounded, then `liminf ‖∇ f (x k)‖ = 0`
  (Nocedal–Wright, Theorem 4.5, there for `η = 0`);
* `TauCeti.IsTrustRegionRun.tendsto_norm_gradient`: under the same hypotheses with `0 < η`,
  `∇ f (x k) → 0` (Nocedal–Wright, Theorem 4.6).

Unlike the source, no hypothesis that the gradient never vanishes along the run is needed, and
the constants `γ` and `c₁` of the step-length and decrease conditions are arbitrary with `0 < c₁`.
-/

public section

open Filter Metric Set Topology
open scoped Gradient InnerProductSpace NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### The ratio of actual to predicted reduction -/

/-- The ratio `(f x - f (x + p)) / -trModel (∇ f x) B p` of the actual reduction of `f` at the step
`p` from `x` to the reduction predicted by the trust-region model with Hessian `B`
(Nocedal–Wright (4.4)). It is `0` when the predicted reduction vanishes. -/
noncomputable def trRatio (f : E → ℝ) (B : E →L[ℝ] E) (x p : E) : ℝ :=
  (f x - f (x + p)) / -trModel (∇ f x) B p

/-- Unfold the ratio of actual to predicted reduction. -/
theorem trRatio_def (f : E → ℝ) (B : E →L[ℝ] E) (x p : E) :
    trRatio f B x p = (f x - f (x + p)) / -trModel (∇ f x) B p := by
  rw [trRatio]

/-- **The ratio of a short step.** If the predicted reduction is positive and `f` agrees with its
first-order Taylor polynomial at `x` up to `K / 2 * ‖p‖ ^ 2` at `x + p`, then the ratio differs
from `1` by at most `(K + ‖B‖) / 2 * ‖p‖ ^ 2` divided by the predicted reduction.
See Nocedal and Wright, *Numerical Optimization*, 2nd ed., (4.22)–(4.23). -/
theorem abs_trRatio_sub_one_le {f : E → ℝ} {B : E →L[ℝ] E} {x p : E} {K : ℝ}
    (hpred : 0 < -trModel (∇ f x) B p)
    (htaylor : |f (x + p) - f x - ⟪∇ f x, p⟫_ℝ| ≤ K / 2 * ‖p‖ ^ 2) :
    |trRatio f B x p - 1| ≤ (K + ‖B‖) / 2 * ‖p‖ ^ 2 / -trModel (∇ f x) B p := by
  have hBp : |⟪p, B p⟫_ℝ| ≤ ‖B‖ * ‖p‖ ^ 2 :=
    calc |⟪p, B p⟫_ℝ| ≤ ‖p‖ * ‖B p‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖p‖ * (‖B‖ * ‖p‖) := mul_le_mul_of_nonneg_left (B.le_opNorm p) (norm_nonneg p)
      _ = ‖B‖ * ‖p‖ ^ 2 := by ring
  have hnum : trRatio f B x p - 1 =
      (-(f (x + p) - f x - ⟪∇ f x, p⟫_ℝ) + ⟪p, B p⟫_ℝ / 2) / -trModel (∇ f x) B p := by
    rw [trRatio, div_sub_one hpred.ne']
    congr 1
    rw [trModel_def]
    ring
  rw [hnum, abs_div, abs_of_pos hpred]
  refine div_le_div_of_nonneg_right ?_ hpred.le
  calc |-(f (x + p) - f x - ⟪∇ f x, p⟫_ℝ) + ⟪p, B p⟫_ℝ / 2|
      ≤ |f (x + p) - f x - ⟪∇ f x, p⟫_ℝ| + |⟪p, B p⟫_ℝ| / 2 := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_neg, abs_div, abs_two]
    _ ≤ (K + ‖B‖) / 2 * ‖p‖ ^ 2 := by linarith

/-! ### Trust-region runs -/

/-- A run of the basic trust-region method (Nocedal–Wright, Algorithm 4.1) with iterates `x`,
steps `p`, radii `Δ` and model Hessians `B`: the initial radius lies in `(0, Δmax]`, each step has
length at most `γ * Δ k` and decreases the model by at least `c₁` times the Cauchy decrease
(Nocedal–Wright (4.20)), the step is accepted exactly when the ratio `trRatio` exceeds `η`, and
the radius is divided by `4` when the ratio is below `1/4`, doubled (up to `Δmax`) when the ratio
exceeds `3/4` and the step reaches the boundary, and kept otherwise. -/
structure IsTrustRegionRun (f : E → ℝ) (B : ℕ → E →L[ℝ] E) (Δmax η c₁ γ : ℝ)
    (x p : ℕ → E) (Δ : ℕ → ℝ) : Prop where
  /-- The initial radius is positive. -/
  radius_pos : 0 < Δ 0
  /-- The initial radius is at most the radius bound `Δmax`. -/
  radius_le : Δ 0 ≤ Δmax
  /-- Each step has length at most `γ` times the current radius. -/
  norm_step_le : ∀ k, ‖p k‖ ≤ γ * Δ k
  /-- Each step decreases the model by at least `c₁` times the Cauchy decrease. -/
  model_decrease : ∀ k,
    trModel (∇ f (x k)) (B k) (p k) ≤ -(c₁ * cauchyBound (∇ f (x k)) (B k) (Δ k))
  /-- A step whose ratio exceeds `η` is accepted. -/
  accept : ∀ k, η < trRatio f (B k) (x k) (p k) → x (k + 1) = x k + p k
  /-- A step whose ratio is at most `η` is rejected. -/
  reject : ∀ k, trRatio f (B k) (x k) (p k) ≤ η → x (k + 1) = x k
  /-- A ratio below `1/4` divides the radius by `4`. -/
  shrink : ∀ k, trRatio f (B k) (x k) (p k) < 1 / 4 → Δ (k + 1) = Δ k / 4
  /-- A ratio above `3/4` for a step on the boundary doubles the radius, up to `Δmax`. -/
  expand : ∀ k, 3 / 4 < trRatio f (B k) (x k) (p k) → ‖p k‖ = Δ k →
    Δ (k + 1) = min (2 * Δ k) Δmax
  /-- In every other case the radius is kept. -/
  keep : ∀ k, 1 / 4 ≤ trRatio f (B k) (x k) (p k) →
    ¬ (3 / 4 < trRatio f (B k) (x k) (p k) ∧ ‖p k‖ = Δ k) → Δ (k + 1) = Δ k

namespace IsTrustRegionRun

variable {f : E → ℝ} {B : ℕ → E →L[ℝ] E} {Δmax η c₁ γ : ℝ} {x p : ℕ → E} {Δ : ℕ → ℝ}

/-- Every radius of a trust-region run is positive and at most `Δmax`. -/
theorem radius_mem_Ioc (hrun : IsTrustRegionRun f B Δmax η c₁ γ x p Δ) (k : ℕ) :
    Δ k ∈ Ioc 0 Δmax := by
  induction k with
  | zero => exact ⟨hrun.radius_pos, hrun.radius_le⟩
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    by_cases hs : trRatio f (B k) (x k) (p k) < 1 / 4
    · rw [hrun.shrink k hs]
      constructor <;> linarith
    by_cases he : 3 / 4 < trRatio f (B k) (x k) (p k) ∧ ‖p k‖ = Δ k
    · rw [hrun.expand k he.1 he.2]
      exact ⟨lt_min (by linarith) (h0.trans_le h1), min_le_right _ _⟩
    · rw [hrun.keep k (not_lt.1 hs) he]
      exact ⟨h0, h1⟩

/-- The radius of a trust-region run shrinks by at most a factor of `4` at each step. -/
theorem div_four_le_radius_succ (hrun : IsTrustRegionRun f B Δmax η c₁ γ x p Δ) (k : ℕ) :
    Δ k / 4 ≤ Δ (k + 1) := by
  obtain ⟨h0, h1⟩ := hrun.radius_mem_Ioc k
  by_cases hs : trRatio f (B k) (x k) (p k) < 1 / 4
  · rw [hrun.shrink k hs]
  by_cases he : 3 / 4 < trRatio f (B k) (x k) (p k) ∧ ‖p k‖ = Δ k
  · rw [hrun.expand k he.1 he.2]
    exact le_min (by linarith) (by linarith)
  · rw [hrun.keep k (not_lt.1 hs) he]
    linarith

/-- A step whose ratio is at least `1/4` does not shrink the radius. -/
theorem radius_le_radius_succ (hrun : IsTrustRegionRun f B Δmax η c₁ γ x p Δ) {k : ℕ}
    (hρ : 1 / 4 ≤ trRatio f (B k) (x k) (p k)) : Δ k ≤ Δ (k + 1) := by
  obtain ⟨h0, h1⟩ := hrun.radius_mem_Ioc k
  by_cases he : 3 / 4 < trRatio f (B k) (x k) (p k) ∧ ‖p k‖ = Δ k
  · rw [hrun.expand k he.1 he.2]
    exact le_min (by linarith) h1
  · rw [hrun.keep k hρ he]

/-- **The decrease of an accepted step.** For `0 ≤ η` and `0 ≤ c₁`, an accepted step whose ratio
is at least `t ≥ 0` decreases `f` by at least `t` times `c₁` times the Cauchy decrease. -/
theorem mul_le_sub_apply_succ (hrun : IsTrustRegionRun f B Δmax η c₁ γ x p Δ) (hη : 0 ≤ η)
    (hc₁ : 0 ≤ c₁) {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (htρ : t ≤ trRatio f (B k) (x k) (p k))
    (hηρ : η < trRatio f (B k) (x k) (p k)) :
    t * (c₁ * cauchyBound (∇ f (x k)) (B k) (Δ k)) ≤ f (x k) - f (x (k + 1)) := by
  have hcb : c₁ * cauchyBound (∇ f (x k)) (B k) (Δ k) ≤ -trModel (∇ f (x k)) (B k) (p k) :=
    le_neg.1 (hrun.model_decrease k)
  have hm0 : 0 ≤ -trModel (∇ f (x k)) (B k) (p k) :=
    (mul_nonneg hc₁ (cauchyBound_nonneg _ _ (hrun.radius_mem_Ioc k).1.le)).trans hcb
  rcases hm0.eq_or_lt with hm0 | hm0
  · -- A vanishing predicted reduction gives the ratio `0 ≤ η`, so the step is not accepted.
    rw [trRatio_def, ← hm0, div_zero] at hηρ
    linarith
  rw [hrun.accept k hηρ, ← div_mul_cancel₀ (f (x k) - f (x k + p k)) hm0.ne', ← trRatio_def]
  calc t * (c₁ * cauchyBound (∇ f (x k)) (B k) (Δ k))
      ≤ t * -trModel (∇ f (x k)) (B k) (p k) := mul_le_mul_of_nonneg_left hcb ht
    _ ≤ _ := mul_le_mul_of_nonneg_right htρ hm0.le

/-- For `0 ≤ η` and `0 ≤ c₁`, the objective never increases along a trust-region run. -/
theorem antitone_apply (hrun : IsTrustRegionRun f B Δmax η c₁ γ x p Δ) (hη : 0 ≤ η)
    (hc₁ : 0 ≤ c₁) : Antitone fun k ↦ f (x k) :=
  antitone_nat_of_succ_le fun k ↦ by
    rcases le_or_gt (trRatio f (B k) (x k) (p k)) η with hρ | hρ
    · rw [hrun.reject k hρ]
    · have := hrun.mul_le_sub_apply_succ hη hc₁ le_rfl (hη.trans hρ.le) hρ
      rw [zero_mul] at this
      linarith

/-! ### Global convergence -/

/-- The two-sided Taylor bound `|f (x + p) - f x - ⟪∇ f x, p⟫| ≤ K / 2 * ‖p‖ ^ 2` for `f`
differentiable on the segment from `x` to `x + p` with `K`-Lipschitz gradient there, by the
descent lemma applied to `f` and to `-f`. -/
private theorem abs_sub_sub_inner_le {f : E → ℝ} {K : ℝ≥0} {x p : E}
    (hf : ∀ y ∈ segment ℝ x (x + p), DifferentiableAt ℝ f y)
    (hK : LipschitzOnWith K (∇ f) (segment ℝ x (x + p))) :
    |f (x + p) - f x - ⟪∇ f x, p⟫_ℝ| ≤ K / 2 * ‖p‖ ^ 2 := by
  have hx : x ∈ segment ℝ x (x + p) := left_mem_segment ℝ x (x + p)
  have hD : ∀ y ∈ segment ℝ x (x + p),
      ‖InnerProductSpace.toDual ℝ E (∇ f y) - InnerProductSpace.toDual ℝ E (∇ f x)‖ ≤
        K * ‖y - x‖ := fun y hy ↦ by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hK.norm_sub_le hy hx
  have hup := le_add_apply_add_of_norm_sub_le
    (fun y hy ↦ (hf y hy).hasGradientAt.hasFDerivAt.hasFDerivWithinAt) hD
  have hlo := le_add_apply_add_of_norm_sub_le (f := -f)
    (D := fun y ↦ -InnerProductSpace.toDual ℝ E (∇ f y))
    (fun y hy ↦ (hf y hy).hasGradientAt.hasFDerivAt.neg.hasFDerivWithinAt)
    fun y hy ↦ by rw [neg_sub_neg, norm_sub_rev]; exact hD y hy
  simp only [InnerProductSpace.toDual_apply_apply, Pi.neg_apply, neg_apply] at hup hlo
  rw [abs_le]
  constructor <;> linarith

omit [CompleteSpace E] in
/-- A lower bound `ε ≤ ‖g‖` on the gradient and a bound `‖B‖ ≤ β` on the model Hessian bound the
Cauchy decrease below by `ε / 2 * min a (ε / (|β| + 1))` for every `0 ≤ a ≤ Δ`. -/
private theorem mul_min_le_cauchyBound {g : E} {B : E →L[ℝ] E} {β ε a Δ : ℝ} (hB : ‖B‖ ≤ β)
    (hε : 0 ≤ ε) (hg : ε ≤ ‖g‖) (ha : 0 ≤ a) (haΔ : a ≤ Δ) :
    ε / 2 * min a (ε / (|β| + 1)) ≤ cauchyBound g B Δ := by
  refine le_trans ?_ (le_cauchyBound_of_norm_le g Δ
    (hB.trans ((le_abs_self β).trans (le_add_of_nonneg_right zero_le_one))))
  simp only [show |β| + 1 ≠ 0 by positivity, ↓reduceIte]
  exact mul_le_mul (by linarith) (min_le_min haΔ (by gcongr)) (le_min ha (by positivity))
    (by positivity)

variable {β R₀ : ℝ} {K : ℝ≥0}

/-- While the gradient has norm at least `ε`, a small enough radius forces the ratio to be at
least `1/2`: the Taylor bound makes the actual reduction close to the predicted one. -/
private theorem exists_half_le_trRatio (hrun : IsTrustRegionRun f B Δmax η c₁ γ x p Δ)
    (hη : 0 ≤ η) (hc₁ : 0 < c₁) (hB : ∀ k, ‖B k‖ ≤ β) (hR₀ : 0 < R₀)
    (hdiff : DifferentiableOn ℝ f (thickening R₀ {y | f y ≤ f (x 0)}))
    (hlip : LipschitzOnWith K (∇ f) (thickening R₀ {y | f y ≤ f (x 0)})) {ε : ℝ} (hε : 0 < ε) :
    ∃ Δ₁ > 0, ∀ k, ε ≤ ‖∇ f (x k)‖ → Δ k ≤ Δ₁ → 1 / 2 ≤ trRatio f (B k) (x k) (p k) := by
  refine ⟨min (min (ε / (|β| + 1)) (c₁ * ε / (2 * (K + (|β| + 1)) * (|γ| + 1) ^ 2)))
    (R₀ / (2 * (|γ| + 1))), by positivity, fun k hg hΔ ↦ ?_⟩
  have hΔ0 := (hrun.radius_mem_Ioc k).1
  have hΔ₁ : Δ k ≤ ε / (|β| + 1) := hΔ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hΔ₂ := (le_div_iff₀ (by positivity)).1
    (hΔ.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hΔ₃ := (le_div_iff₀ (by positivity)).1 (hΔ.trans (min_le_right _ _))
  have hp : ‖p k‖ ≤ (|γ| + 1) * Δ k := (hrun.norm_step_le k).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self γ).trans (by linarith)) hΔ0.le)
  -- The segment from `x k` to `x k + p k` lies in the neighbourhood where `∇ f` is Lipschitz.
  have hxS : x k ∈ {y | f y ≤ f (x 0)} := hrun.antitone_apply hη hc₁.le (Nat.zero_le k)
  have hseg : segment ℝ (x k) (x k + p k) ⊆ thickening R₀ {y | f y ≤ f (x 0)} := by
    refine ((convex_ball (x k) R₀).segment_subset (mem_ball_self hR₀) ?_).trans
      (ball_subset_thickening hxS R₀)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    nlinarith
  have htay := abs_sub_sub_inner_le
    (fun y hy ↦ hdiff.differentiableAt (isOpen_thickening.mem_nhds (hseg hy))) (hlip.mono hseg)
  -- The predicted reduction is at least `c₁ ε Δ k / 2`.
  have hcb : c₁ * (ε / 2 * Δ k) ≤ -trModel (∇ f (x k)) (B k) (p k) := by
    refine le_trans ?_ (le_neg.1 (hrun.model_decrease k))
    have := mul_min_le_cauchyBound (hB k) hε.le hg hΔ0.le le_rfl
    rw [min_eq_left hΔ₁] at this
    exact mul_le_mul_of_nonneg_left this hc₁.le
  have hpred : 0 < -trModel (∇ f (x k)) (B k) (p k) := lt_of_lt_of_le (by positivity) hcb
  have hnum : ((K : ℝ) + ‖B k‖) / 2 * ‖p k‖ ^ 2 ≤ 1 / 2 * (c₁ * (ε / 2 * Δ k)) := by
    have hBk : (K : ℝ) + ‖B k‖ ≤ K + (|β| + 1) := by
      linarith [hB k, le_abs_self β]
    have hp2 : ‖p k‖ ^ 2 ≤ ((|γ| + 1) * Δ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
    calc ((K : ℝ) + ‖B k‖) / 2 * ‖p k‖ ^ 2
        ≤ (K + (|β| + 1)) / 2 * ((|γ| + 1) * Δ k) ^ 2 := by gcongr
      _ = (Δ k * (2 * (K + (|β| + 1)) * (|γ| + 1) ^ 2)) * Δ k / 4 := by ring
      _ ≤ (c₁ * ε) * Δ k / 4 := by gcongr
      _ = 1 / 2 * (c₁ * (ε / 2 * Δ k)) := by ring
  have habs := (abs_trRatio_sub_one_le hpred htay).trans
    ((div_le_iff₀ hpred).2 (by linarith : _ ≤ 1 / 2 * -trModel (∇ f (x k)) (B k) (p k)))
  linarith [(abs_le.1 habs).1]

/-- While the gradient has norm at least `ε` from the index `N` on, the radii stay bounded away
from `0`: a small radius is never shrunk, and no radius shrinks by more than a factor of `4`. -/
private theorem exists_le_radius (hrun : IsTrustRegionRun f B Δmax η c₁ γ x p Δ) (hη : 0 ≤ η)
    (hc₁ : 0 < c₁) (hB : ∀ k, ‖B k‖ ≤ β) (hR₀ : 0 < R₀)
    (hdiff : DifferentiableOn ℝ f (thickening R₀ {y | f y ≤ f (x 0)}))
    (hlip : LipschitzOnWith K (∇ f) (thickening R₀ {y | f y ≤ f (x 0)})) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hg : ∀ k ≥ N, ε ≤ ‖∇ f (x k)‖) : ∃ Δ₀ > 0, ∀ k ≥ N, Δ₀ ≤ Δ k := by
  obtain ⟨Δ₁, hΔ₁, h⟩ := exists_half_le_trRatio hrun hη hc₁ hB hR₀ hdiff hlip hε
  refine ⟨min (Δ N) (Δ₁ / 4), lt_min (hrun.radius_mem_Ioc N).1 (by positivity), fun k hk ↦ ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact min_le_left _ _
  | succ k hk ih =>
    rcases le_or_gt (Δ k) Δ₁ with hΔ | hΔ
    · exact ih.trans (hrun.radius_le_radius_succ (by linarith [h k (hg k hk) hΔ]))
    · exact (min_le_right _ _).trans (by linarith [hrun.div_four_le_radius_succ k])

/-- Along a trust-region run with `0 ≤ η` and `0 ≤ c₁`, if `f` is bounded below on the initial
sublevel set then `f (x k)` converges, to a limit below every `f (x k)`. -/
private theorem exists_tendsto_apply (hrun : IsTrustRegionRun f B Δmax η c₁ γ x p Δ)
    (hη : 0 ≤ η) (hc₁ : 0 ≤ c₁) (hbdd : BddBelow (f '' {y | f y ≤ f (x 0)})) :
    ∃ L, Tendsto (fun k ↦ f (x k)) atTop (𝓝 L) ∧ ∀ k, L ≤ f (x k) := by
  have hanti := hrun.antitone_apply hη hc₁
  have h := tendsto_atTop_ciInf hanti
    (hbdd.mono (by rintro _ ⟨k, rfl⟩; exact ⟨x k, hanti (Nat.zero_le k), rfl⟩))
  exact ⟨_, h, hanti.le_of_tendsto h⟩

/-- **Global convergence of trust-region methods, `liminf` form.** Let `0 ≤ η < 1/4` and
`0 < c₁`, let the model Hessians be bounded, `‖B k‖ ≤ β`, and let `f` be bounded below on the
initial sublevel set `S = {y | f y ≤ f (x 0)}` and differentiable with `K`-Lipschitz gradient on
its `R₀`-thickening. Then along every trust-region run, `‖∇ f (x k)‖ < ε` for infinitely many `k`,
for every `ε > 0`; that is, `liminf ‖∇ f (x k)‖ = 0`.

See Nocedal and Wright, *Numerical Optimization*, 2nd ed., Theorem 4.5, stated there for `η = 0`,
`γ ≥ 1` and `c₁ ≤ 1`, and for runs along which the gradient never vanishes. -/
theorem frequently_norm_gradient_lt (hrun : IsTrustRegionRun f B Δmax η c₁ γ x p Δ)
    (hη : 0 ≤ η) (hη' : η < 1 / 4) (hc₁ : 0 < c₁) (hB : ∀ k, ‖B k‖ ≤ β)
    (hbdd : BddBelow (f '' {y | f y ≤ f (x 0)})) (hR₀ : 0 < R₀)
    (hdiff : DifferentiableOn ℝ f (thickening R₀ {y | f y ≤ f (x 0)}))
    (hlip : LipschitzOnWith K (∇ f) (thickening R₀ {y | f y ≤ f (x 0)})) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ‖∇ f (x k)‖ < ε := by
  by_contra hfreq
  simp only [not_frequently, not_lt, eventually_atTop] at hfreq
  obtain ⟨N, hN⟩ := hfreq
  obtain ⟨Δ₀, hΔ₀, hΔ⟩ := exists_le_radius hrun hη hc₁ hB hR₀ hdiff hlip hε hN
  obtain ⟨L, hL, -⟩ := exists_tendsto_apply hrun hη hc₁.le hbdd
  -- After `N`, every step with ratio at least `1/4` decreases `f` by at least `δ > 0`.
  have hδ : 0 < 1 / 4 * (c₁ * (ε / 2 * min Δ₀ (ε / (|β| + 1)))) := by positivity
  have hdec : ∀ k ≥ N, 1 / 4 ≤ trRatio f (B k) (x k) (p k) →
      1 / 4 * (c₁ * (ε / 2 * min Δ₀ (ε / (|β| + 1)))) ≤ f (x k) - f (x (k + 1)) := by
    intro k hk hρ
    refine le_trans ?_ (hrun.mul_le_sub_apply_succ hη hc₁.le (by norm_num) hρ (hη'.trans_le hρ))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_min_le_cauchyBound (hB k) hε.le (hN k hk) hΔ₀.le (hΔ k hk)) hc₁.le) (by norm_num)
  -- Since `f (x k)` converges, its decreases tend to `0`, so eventually every ratio is below
  -- `1/4` and the radius is divided by `4` at every step.
  have hsub : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) := by
    simpa using hL.sub (hL.comp (tendsto_add_atTop_nat 1))
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hsub.eventually (gt_mem_nhds hδ))
  have hshrink : ∀ j, Δ (max M N + j) = Δ (max M N) * (1 / 4) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hρ : trRatio f (B (max M N + j)) (x (max M N + j)) (p (max M N + j)) < 1 / 4 :=
        not_le.1 fun hρ ↦ (hM _ (by omega)).not_ge (hdec _ (by omega) hρ)
      rw [← add_assoc, hrun.shrink _ hρ, ih, pow_succ]
      ring
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hΔ₀ (hrun.radius_mem_Ioc (max M N)).1)
    (by norm_num : (1 / 4 : ℝ) < 1)
  have := hΔ (max M N + j) (by omega)
  rw [hshrink] at this
  rw [lt_div_iff₀' (hrun.radius_mem_Ioc (max M N)).1] at hj
  linarith

/-- `min w b ≤ min u b + min v b` for `w ≤ u + v` with `u`, `v` and `b` nonnegative. -/
private theorem min_le_min_add_min {u v w b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hw : w ≤ u + v) : min w b ≤ min u b + min v b := by
  rcases le_total b u with hbu | hub
  · rw [min_eq_right hbu]
    linarith [min_le_right w b, le_min hv hb]
  rcases le_total b v with hbv | hvb
  · rw [min_eq_right hbv]
    linarith [min_le_right w b, le_min hu hb]
  · rw [min_eq_left hub, min_eq_left hvb]
    linarith [min_le_left w b]

/-- While the gradient has norm at least `ε` from `x m` to `x (m + j - 1)`, `f` decreases from
`x m` to `x (m + j)` by at least a fixed multiple of `min (‖x (m + j) - x m‖ / (|γ| + 1)) b`:
each accepted step decreases `f` by at least `η c₁ ε / 2` times the minimum of its length over
`|γ| + 1` and `b = ε / (|β| + 1)`, and these minima add up along the run. -/
private theorem mul_min_le_sub (hrun : IsTrustRegionRun f B Δmax η c₁ γ x p Δ) (hη : 0 ≤ η)
    (hc₁ : 0 ≤ c₁) (hB : ∀ k, ‖B k‖ ≤ β) {ε : ℝ} (hε : 0 < ε) (m j : ℕ)
    (hg : ∀ i < j, ε ≤ ‖∇ f (x (m + i))‖) :
    η * c₁ * (ε / 2) * min (‖x (m + j) - x m‖ / (|γ| + 1)) (ε / (|β| + 1)) ≤
      f (x m) - f (x (m + j)) := by
  have hb : 0 ≤ ε / (|β| + 1) := by positivity
  have hstep : ∀ k, ε ≤ ‖∇ f (x k)‖ → η * c₁ * (ε / 2) *
      min (‖x (k + 1) - x k‖ / (|γ| + 1)) (ε / (|β| + 1)) ≤ f (x k) - f (x (k + 1)) := by
    intro k hk
    rcases le_or_gt (trRatio f (B k) (x k) (p k)) η with hρ | hρ
    · rw [hrun.reject k hρ, sub_self, norm_zero, zero_div, min_eq_left hb, mul_zero, sub_self]
    refine le_trans ?_ (hrun.mul_le_sub_apply_succ hη hc₁ hη hρ.le hρ)
    rw [hrun.accept k hρ, add_sub_cancel_left]
    calc η * c₁ * (ε / 2) * min (‖p k‖ / (|γ| + 1)) (ε / (|β| + 1))
        = η * (c₁ * (ε / 2 * min (‖p k‖ / (|γ| + 1)) (ε / (|β| + 1)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_min_le_cauchyBound (hB k) hε.le hk (by positivity) ?_) hc₁) hη
    rw [div_le_iff₀ (by positivity)]
    exact (hrun.norm_step_le k).trans (by
      nlinarith [le_abs_self γ, (hrun.radius_mem_Ioc k).1])
  induction j with
  | zero => simp [min_eq_left hb]
  | succ j ih =>
    have h1 := ih fun i hi ↦ hg i (hi.trans (Nat.lt_succ_self j))
    have h2 := hstep (m + j) (hg j (Nat.lt_succ_self j))
    have htri : ‖x (m + (j + 1)) - x m‖ / (|γ| + 1) ≤
        ‖x (m + j) - x m‖ / (|γ| + 1) + ‖x (m + j + 1) - x (m + j)‖ / (|γ| + 1) := by
      rw [← add_div, ← add_assoc]
      gcongr
      exact (norm_sub_le_norm_sub_add_norm_sub _ (x (m + j)) _).trans_eq (add_comm _ _)
    have hmin := min_le_min_add_min (by positivity) (by positivity) hb htri
    have hc : 0 ≤ η * c₁ * (ε / 2) := by positivity
    rw [← add_assoc] at hmin ⊢
    nlinarith [mul_le_mul_of_nonneg_left hmin hc]

/-- **Global convergence of trust-region methods.** Under the hypotheses of
`TauCeti.IsTrustRegionRun.frequently_norm_gradient_lt` with `0 < η < 1/4`, the gradients tend to
zero along every trust-region run: `∇ f (x k) → 0`.

See Nocedal and Wright, *Numerical Optimization*, 2nd ed., Theorem 4.6, stated there for `γ ≥ 1`
and `c₁ ≤ 1`, and for runs along which the gradient never vanishes. -/
theorem tendsto_norm_gradient (hrun : IsTrustRegionRun f B Δmax η c₁ γ x p Δ) (hη : 0 < η)
    (hη' : η < 1 / 4) (hc₁ : 0 < c₁) (hB : ∀ k, ‖B k‖ ≤ β)
    (hbdd : BddBelow (f '' {y | f y ≤ f (x 0)})) (hR₀ : 0 < R₀)
    (hdiff : DifferentiableOn ℝ f (thickening R₀ {y | f y ≤ f (x 0)}))
    (hlip : LipschitzOnWith K (∇ f) (thickening R₀ {y | f y ≤ f (x 0)})) :
    Tendsto (fun k ↦ ‖∇ f (x k)‖) atTop (𝓝 0) := by
  obtain ⟨L, hL, hLle⟩ := exists_tendsto_apply hrun hη.le hc₁.le hbdd
  have hS : ∀ k, x k ∈ thickening R₀ {y | f y ≤ f (x 0)} := fun k ↦
    self_subset_thickening hR₀ _ (hrun.antitone_apply hη.le hc₁.le (Nat.zero_le k))
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun k ↦ ha.trans_le (norm_nonneg _),
    fun ε' hε' ↦ ?_⟩
  -- Suppose `2 ε ≤ ‖∇ f (x m)‖` for infinitely many `m`, where `ε = ε' / 2`.
  set ε := ε' / 2 with hεdef
  have hε : 0 < ε := by positivity
  by_contra hev
  rw [not_eventually] at hev
  set r := ε / (K + 1)
  have hδ : 0 < η * c₁ * (ε / 2) * min (r / (|γ| + 1)) (ε / (|β| + 1)) := by positivity
  obtain ⟨m, hm, hmL⟩ := (hev.and_eventually
    (hL.eventually (gt_mem_nhds (lt_add_of_pos_right L hδ)))).exists
  -- Near `x m` the gradient keeps norm at least `ε`, by the Lipschitz bound.
  have hball : ∀ k, x k ∈ closedBall (x m) r → ε ≤ ‖∇ f (x k)‖ := by
    intro k hk
    have hlk := hlip.norm_sub_le (hS k) (hS m)
    have hKr : (K : ℝ) * ‖x k - x m‖ ≤ ε :=
      calc (K : ℝ) * ‖x k - x m‖ ≤ K * r := by
            gcongr
            simpa [dist_eq_norm] using hk
        _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
    have := norm_sub_norm_le (∇ f (x m)) (∇ f (x k))
    rw [norm_sub_rev] at this
    linarith [not_lt.1 hm]
  -- The run leaves the ball around `x m`, since the gradient is small infinitely often.
  obtain ⟨n, hmn, hn⟩ := frequently_atTop.1
    (frequently_norm_gradient_lt hrun hη.le hη' hc₁ hB hbdd hR₀ hdiff hlip hε) m
  have hex : ∃ j, x (m + j) ∉ closedBall (x m) r :=
    ⟨n - m, by rw [Nat.add_sub_cancel' hmn]; exact fun h ↦ (hball n h).not_gt hn⟩
  classical
  have hj := Nat.find_spec hex
  have hdec := mul_min_le_sub hrun hη.le hc₁.le hB hε m (Nat.find hex) fun i hi ↦
    hball _ (not_not.1 (Nat.find_min hex hi))
  -- Leaving the ball costs a decrease of at least `δ`, more than `f (x m)` exceeds the limit.
  have hr : r < ‖x (m + Nat.find hex) - x m‖ := by
    simpa [mem_closedBall, dist_eq_norm] using hj
  have hmono : η * c₁ * (ε / 2) * min (r / (|γ| + 1)) (ε / (|β| + 1)) ≤
      η * c₁ * (ε / 2) * min (‖x (m + Nat.find hex) - x m‖ / (|γ| + 1)) (ε / (|β| + 1)) := by
    gcongr
  linarith [hLle (m + Nat.find hex)]

end IsTrustRegionRun

end TauCeti
