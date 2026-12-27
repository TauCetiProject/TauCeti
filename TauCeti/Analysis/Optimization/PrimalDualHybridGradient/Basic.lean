/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Order.SaddlePoint
public import TauCeti.Analysis.Convex.Conjugate.Basic
public import TauCeti.Analysis.Optimization.ProximalMap.Basic
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# The primal–dual hybrid gradient method

Let `X` and `Y` be real Hilbert spaces, `K : X →L[ℝ] Y` a bounded linear map, `g : X → EReal`
closed proper convex and `f : Y → EReal`. The *saddle function*
`L(x, y) = ⟪y, K x⟫ + g x - f⋆ y` (`TauCeti.saddleLagrangian`), where `f⋆` is the
Legendre–Fenchel conjugate for the inner product, satisfies `sup_y L(x, y) = g x + f⋆⋆ (K x)`.
So `min_x max_y L(x, y)` is the problem `min_x g x + f⋆⋆ (K x)`, which is `min_x g x + f (K x)`
when `f` is closed proper convex (Fenchel–Moreau).

The *primal–dual hybrid gradient method* (PDHG, also called the Chambolle–Pock algorithm) with
step sizes `τ, σ > 0` alternates a proximal step in each variable, the dual one at an
extrapolated primal point (`TauCeti.pdhgStep`):
`x⁺ = prox(τ g)(x - τ K* y)` and `y⁺ = prox(σ f⋆)(y + σ K (2 x⁺ - x))`.

Each step is a proximal-point step for the monotone operator of the saddle problem, in the metric
of the quadratic form `‖a‖² / τ + ‖b‖² / σ - 2 ⟪b, K a⟫` on `X × Y` (`TauCeti.pdhgNormSq`),
which is nonnegative when `τ σ ‖K‖² ≤ 1`. Concretely, for every `(x, y)` with `g x ≠ ⊤` and
`f⋆ y ≠ ⊤`, one step from `z` to `z⁺` satisfies
`L(x⁺, y) + (‖z⁺ - (x, y)‖² + ‖z⁺ - z‖²) / 2 ≤ L(x, y⁺) + ‖z - (x, y)‖² / 2` in this metric
(`TauCeti.saddleLagrangian_pdhgStep_add_le`). Summing it along the run and using convexity of
`g` and `f⋆` gives the *ergodic gap bound* (`TauCeti.pdhg_gap_le`): if `τ σ ‖K‖² ≤ 1`, the
averages `Xₖ`, `Yₖ` of the iterates `1, …, k` satisfy
`L(Xₖ, y) ≤ L(x, Yₖ) + (‖x - x⁰‖² / τ + ‖y - y⁰‖² / σ) / k`.

Only the conjugate `f⋆` enters the method, so `f` is arbitrary. If `f` is finite somewhere and
`f⋆ y ≠ ⊤`, then `f⋆` is closed proper convex
(`TauCeti.closedProperConvex_fenchelConjugate_innerₗ`); if `f ≡ ⊤`, then `f⋆ ≡ ⊥`, the right-hand
sides of both inequalities are `⊤`, and they hold trivially.

## Main definitions

* `TauCeti.saddleLagrangian K f g x y`: the saddle function `⟪y, K x⟫ + g x - f⋆ y`.
* `TauCeti.pdhgNormSq K τ σ z`: the quadratic form `‖z.1‖² / τ + ‖z.2‖² / σ - 2 ⟪z.2, K z.1⟫`.
* `TauCeti.pdhgStep K f g τ σ`: one step of the method.
* `TauCeti.pdhgSeq K f g τ σ z₀`: its iterates from `z₀`.

## Main results

* `TauCeti.saddleLagrangian_eq_coe`: the saddle function is real where `g` and `f⋆` are finite.
* `TauCeti.saddleLagrangian_eq_bot`, `TauCeti.saddleLagrangian_eq_top_of_apply_eq_top` and
  `TauCeti.saddleLagrangian_eq_top_of_forall_eq_top`: its infinite values, where `f⋆ y = ⊤`,
  where `g x = ⊤` and `f⋆ y ≠ ⊤`, and where `f ≡ ⊤` and `g x ≠ ⊥`.
* `TauCeti.isSaddlePointOn_saddleLagrangian_iff`: if each of `g`, `f` and `f⋆` is different from
  `⊤` somewhere and `g a ≠ ⊥`, then `(a, b)` is a saddle point exactly when `g a` and `f⋆ b` are not
  `⊤` and the saddle inequality holds wherever `g` and `f⋆` are not `⊤`.
* `TauCeti.isSaddlePointOn_saddleLagrangian_iff_toReal`: the same for closed proper convex `g` and
  `f⋆`, with the saddle inequality between real numbers.
* `TauCeti.isSaddlePointOn_saddleLagrangian_of_not_closedProperConvex`: every point is a saddle
  point if `f⋆` is not closed proper convex and `g` is never `⊥`.
* `TauCeti.pdhgNormSq_nonneg`: the quadratic form is nonnegative when `τ σ ‖K‖² ≤ 1`.
* `TauCeti.mul_le_pdhgNormSq`: for `τ, σ > 0` the quadratic form is at least `(1 - τ σ ‖K‖²) / 2`
  times the diagonal form `‖a‖² / τ + ‖b‖² / σ`.
* `TauCeti.toReal_apply_pdhgStep_add_le` and `TauCeti.saddleLagrangian_pdhgStep_add_le`: the
  one-step inequality, between real numbers and in `EReal`.
* `TauCeti.pdhgNormSq_pdhgStep_add_le_of_isSaddlePointOn`: the squared distance to a saddle point
  drops at each step by at least the squared length of the step.
* `TauCeti.pdhg_gap_le`: the ergodic gap bound.

## References

* A. Chambolle and T. Pock, A first-order primal-dual algorithm for convex problems with
  applications to imaging, *J. Math. Imaging Vision* 40 (2011), 120–145.
* A. Chambolle and T. Pock, An introduction to continuous optimization for imaging, *Acta
  Numerica* 25 (2016), 161–319: (3.12), Algorithm 6, p. 212, and Theorem 5.1, pp. 213–214.
-/

public section

open Finset
open scoped RealInnerProductSpace

namespace TauCeti

section InnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y]

/-- The *saddle function* `L(x, y) = ⟪y, K x⟫ + g x - f⋆ y` of the problem
`min_x g x + f⋆⋆ (K x)`, with `f⋆` the Legendre–Fenchel conjugate of `f` for the inner product of
`Y` (Chambolle–Pock (3.12)). When `f` is closed proper convex, this problem is
`min_x g x + f (K x)`. -/
noncomputable def saddleLagrangian (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (x : X)
    (y : Y) : EReal :=
  ((⟪y, K x⟫ : ℝ) : EReal) + g x + -fenchelConjugate (innerₗ Y) f y

/-- The defining formula of the saddle function. -/
theorem saddleLagrangian_def (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (x : X) (y : Y) :
    saddleLagrangian K f g x y =
      ((⟪y, K x⟫ : ℝ) : EReal) + g x + -fenchelConjugate (innerₗ Y) f y := (rfl)

/-- Where `g x` and `f⋆ y` are finite, the saddle function `L(x, y)` is the real number
`⟪y, K x⟫ + g x - f⋆ y`. -/
theorem saddleLagrangian_eq_coe (K : X →L[ℝ] Y) {f : Y → EReal} {g : X → EReal} {x : X} {y : Y}
    (hx : g x ≠ ⊤) (hx' : g x ≠ ⊥) (hy : fenchelConjugate (innerₗ Y) f y ≠ ⊤)
    (hy' : fenchelConjugate (innerₗ Y) f y ≠ ⊥) :
    saddleLagrangian K f g x y =
      ((⟪y, K x⟫ + (g x).toReal - (fenchelConjugate (innerₗ Y) f y).toReal : ℝ) : EReal) := by
  rw [saddleLagrangian_def, sub_eq_add_neg, EReal.coe_add, EReal.coe_add, EReal.coe_neg,
    EReal.coe_toReal hx hx', EReal.coe_toReal hy hy']

/-- Where `f⋆ y = ⊤`, the saddle function `L(x, y)` is `⊥`, whatever the value `g x`. -/
theorem saddleLagrangian_eq_bot (K : X →L[ℝ] Y) {f : Y → EReal} (g : X → EReal) (x : X) {y : Y}
    (hy : fenchelConjugate (innerₗ Y) f y = ⊤) : saddleLagrangian K f g x y = ⊥ := by
  rw [saddleLagrangian_def, hy, EReal.neg_top, EReal.add_bot]

/-- Where `g x = ⊤` and `f⋆ y ≠ ⊤`, the saddle function `L(x, y)` is `⊤`. -/
theorem saddleLagrangian_eq_top_of_apply_eq_top (K : X →L[ℝ] Y) {f : Y → EReal} {g : X → EReal}
    {x : X} {y : Y} (hx : g x = ⊤) (hy : fenchelConjugate (innerₗ Y) f y ≠ ⊤) :
    saddleLagrangian K f g x y = ⊤ := by
  rw [saddleLagrangian_def, hx, EReal.coe_add_top,
    EReal.top_add_of_ne_bot (EReal.neg_eq_bot_iff.not.2 hy)]

/-- If `f` is identically `⊤`, then `f⋆` is identically `⊥`, so the saddle function is `⊤`
wherever `g` is not `⊥`. -/
theorem saddleLagrangian_eq_top_of_forall_eq_top (K : X →L[ℝ] Y) {f : Y → EReal} {g : X → EReal}
    (hf : ∀ v, f v = ⊤) {x : X} (hx : g x ≠ ⊥) (y : Y) : saddleLagrangian K f g x y = ⊤ := by
  rw [saddleLagrangian_def, (fenchelConjugate_eq_bot_iff (innerₗ Y)).2 hf, EReal.neg_bot]
  exact EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hx⟩)

/-- **Saddle points of the saddle function.** Suppose that each of `g`, `f` and `f⋆` is different
from `⊤` somewhere, and that `g a ≠ ⊥`. Then `(a, b)` is a saddle point of `L` on `X × Y`, that is
`L(a, y) ≤ L(x, b)` for all `x` and `y`, exactly when `g a` and `f⋆ b` are not `⊤` and this
inequality holds for all `x` and `y` with `g x ≠ ⊤` and `f⋆ y ≠ ⊤`. -/
theorem isSaddlePointOn_saddleLagrangian_iff (K : X →L[ℝ] Y) {f : Y → EReal} {g : X → EReal}
    (hg : ∃ x, g x ≠ ⊤) (hf : ∃ v, f v ≠ ⊤) (hf' : ∃ y, fenchelConjugate (innerₗ Y) f y ≠ ⊤)
    {a : X} (ha : g a ≠ ⊥) {b : Y} :
    IsSaddlePointOn Set.univ Set.univ (saddleLagrangian K f g) a b ↔
      g a ≠ ⊤ ∧ fenchelConjugate (innerₗ Y) f b ≠ ⊤ ∧
        IsSaddlePointOn {x | g x ≠ ⊤} {y | fenchelConjugate (innerₗ Y) f y ≠ ⊤}
          (saddleLagrangian K f g) a b := by
  obtain ⟨x₁, hx₁⟩ := hg
  obtain ⟨v, hv⟩ := hf
  obtain ⟨y₁, hy₁⟩ := hf'
  have hbot := fenchelConjugate_ne_bot (innerₗ Y) hv
  refine ⟨fun h ↦ ?_, fun ⟨_, hfb, h⟩ x _ y _ ↦ ?_⟩
  · have h₁ := h x₁ (Set.mem_univ _) y₁ (Set.mem_univ _)
    have hga : g a ≠ ⊤ := fun hga ↦ by
      rw [saddleLagrangian_eq_top_of_apply_eq_top K hga hy₁, top_le_iff, saddleLagrangian_def] at h₁
      exact EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hx₁)
        (EReal.neg_eq_top_iff.not.2 (hbot b)) h₁
    refine ⟨hga, fun hfb ↦ ?_, fun x _ y _ ↦ h x (Set.mem_univ _) y (Set.mem_univ _)⟩
    rw [saddleLagrangian_eq_bot K g x₁ hfb, saddleLagrangian_eq_coe K hga ha hy₁ (hbot y₁)] at h₁
    exact EReal.coe_ne_bot _ (le_bot_iff.1 h₁)
  · by_cases hx : g x = ⊤
    · rw [saddleLagrangian_eq_top_of_apply_eq_top K hx hfb]
      exact le_top
    by_cases hy : fenchelConjugate (innerₗ Y) f y = ⊤
    · rw [saddleLagrangian_eq_bot K g a hy]
      exact bot_le
    exact h x hx y hy

/-- `TauCeti.isSaddlePointOn_saddleLagrangian_iff` for closed proper convex `g` and `f⋆`, with the
saddle inequality between real numbers. -/
theorem isSaddlePointOn_saddleLagrangian_iff_toReal {K : X →L[ℝ] Y} {f : Y → EReal} {g : X → EReal}
    (hg : ClosedProperConvex g) (hf : ClosedProperConvex (fenchelConjugate (innerₗ Y) f))
    {a : X} {b : Y} :
    IsSaddlePointOn Set.univ Set.univ (saddleLagrangian K f g) a b ↔
      g a ≠ ⊤ ∧ fenchelConjugate (innerₗ Y) f b ≠ ⊤ ∧
        ∀ x, g x ≠ ⊤ → ∀ y, fenchelConjugate (innerₗ Y) f y ≠ ⊤ →
          ⟪y, K a⟫ + (g a).toReal - (fenchelConjugate (innerₗ Y) f y).toReal ≤
            ⟪b, K x⟫ + (g x).toReal - (fenchelConjugate (innerₗ Y) f b).toReal := by
  have hv : ∃ v, f v ≠ ⊤ :=
    not_forall.1 ((fenchelConjugate_eq_bot_iff (innerₗ Y)).not.1 (hf.ne_bot 0))
  rw [isSaddlePointOn_saddleLagrangian_iff K hg.exists_ne_top hv hf.exists_ne_top (hg.ne_bot _)]
  refine and_congr_right fun h₁ ↦ and_congr_right fun h₂ ↦
    forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ ?_
  rw [saddleLagrangian_eq_coe K h₁ (hg.ne_bot _) hy (hf.ne_bot _),
    saddleLagrangian_eq_coe K hx (hg.ne_bot _) h₂ (hf.ne_bot _), EReal.coe_le_coe_iff]

/-- If `g` is never `⊥` and `f⋆` is not closed proper convex, then `f⋆` is constantly `⊥` or
constantly `⊤`, so `L` is constant and every point is a saddle point. -/
theorem isSaddlePointOn_saddleLagrangian_of_not_closedProperConvex (K : X →L[ℝ] Y) {f : Y → EReal}
    {g : X → EReal} (hg : ∀ x, g x ≠ ⊥)
    (hf : ¬ClosedProperConvex (fenchelConjugate (innerₗ Y) f)) (a : X) (b : Y) :
    IsSaddlePointOn Set.univ Set.univ (saddleLagrangian K f g) a b := by
  intro x _ y _
  by_cases hv : ∀ v, f v = ⊤
  · rw [saddleLagrangian_eq_top_of_forall_eq_top K hv (hg x)]
    exact le_top
  · obtain ⟨v, hv⟩ := not_forall.1 hv
    have hy : fenchelConjugate (innerₗ Y) f y = ⊤ :=
      by_contra fun hy ↦ hf (closedProperConvex_fenchelConjugate_innerₗ hv hy)
    rw [saddleLagrangian_eq_bot K g a hy]
    exact bot_le

/-- The quadratic form `‖a‖² / τ + ‖b‖² / σ - 2 ⟪b, K a⟫` of `z = (a, b)`: the squared norm of
the metric in which the primal–dual hybrid gradient method is a proximal-point method
(Chambolle–Pock (5.7)). It is nonnegative when `τ σ ‖K‖² ≤ 1` (`TauCeti.pdhgNormSq_nonneg`). -/
noncomputable def pdhgNormSq (K : X →L[ℝ] Y) (τ σ : ℝ) (z : X × Y) : ℝ :=
  ‖z.1‖ ^ 2 / τ + ‖z.2‖ ^ 2 / σ - 2 * ⟪z.2, K z.1⟫

/-- The defining formula of the primal–dual quadratic form. -/
theorem pdhgNormSq_def (K : X →L[ℝ] Y) (τ σ : ℝ) (z : X × Y) :
    pdhgNormSq K τ σ z = ‖z.1‖ ^ 2 / τ + ‖z.2‖ ^ 2 / σ - 2 * ⟪z.2, K z.1⟫ := (rfl)

/-- The expansion of the primal–dual quadratic form at a difference `z - w`. The cross term is twice
the symmetric bilinear form of the primal–dual metric at `(z, w)`. -/
theorem pdhgNormSq_sub (K : X →L[ℝ] Y) (τ σ : ℝ) (z w : X × Y) :
    pdhgNormSq K τ σ (z - w) = pdhgNormSq K τ σ z + pdhgNormSq K τ σ w -
      2 * (⟪z.1, w.1⟫ / τ + ⟪z.2, w.2⟫ / σ - ⟪z.2, K w.1⟫ - ⟪w.2, K z.1⟫) := by
  simp only [pdhgNormSq_def, Prod.fst_sub, Prod.snd_sub, map_sub, norm_sub_sq_real,
    inner_sub_left, inner_sub_right]
  ring

variable {K : X →L[ℝ] Y} {τ σ : ℝ}

/-- The quadratic form of the primal–dual metric is nonnegative when `τ σ ‖K‖² ≤ 1`, since
`2 |⟪b, K a⟫| ≤ 2 ‖K‖ ‖a‖ ‖b‖ ≤ ‖a‖² / τ + ‖b‖² / σ`. -/
theorem pdhgNormSq_nonneg (hτ : 0 < τ) (hσ : 0 < σ) (hK : τ * σ * ‖K‖ ^ 2 ≤ 1) (z : X × Y) :
    0 ≤ pdhgNormSq K τ σ z := by
  have hinner : ⟪z.2, K z.1⟫ ≤ ‖z.2‖ * (‖K‖ * ‖z.1‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _))
  have hdiv : ‖z.1‖ ^ 2 / τ + ‖z.2‖ ^ 2 / σ =
      (σ * ‖z.1‖ ^ 2 + τ * ‖z.2‖ ^ 2) / (τ * σ) := by
    field_simp
  -- `σ a² + τ b² - 2 τ σ ‖K‖ a b = σ (a - τ ‖K‖ b)² + τ b² (1 - τ σ ‖K‖²)`.
  have hkey : 2 * (‖z.2‖ * (‖K‖ * ‖z.1‖)) * (τ * σ) ≤ σ * ‖z.1‖ ^ 2 + τ * ‖z.2‖ ^ 2 := by
    nlinarith [mul_nonneg hσ.le (sq_nonneg (‖z.1‖ - τ * ‖K‖ * ‖z.2‖)),
      mul_nonneg (mul_nonneg hτ.le (sq_nonneg ‖z.2‖)) (sub_nonneg.2 hK)]
  rw [pdhgNormSq_def, hdiv, sub_nonneg]
  calc 2 * ⟪z.2, K z.1⟫ ≤ 2 * (‖z.2‖ * (‖K‖ * ‖z.1‖)) := by linarith
    _ ≤ (σ * ‖z.1‖ ^ 2 + τ * ‖z.2‖ ^ 2) / (τ * σ) := by
      rw [le_div_iff₀ (mul_pos hτ hσ)]
      exact hkey

/-- For `τ, σ > 0` the primal–dual quadratic form is at least `(1 - τ σ ‖K‖²) / 2` times the
diagonal form `‖z.1‖² / τ + ‖z.2‖² / σ`. When `τ σ ‖K‖² < 1` this factor is positive, so the
primal–dual form is positive definite. -/
theorem mul_le_pdhgNormSq (hτ : 0 < τ) (hσ : 0 < σ) (z : X × Y) :
    (1 - τ * σ * ‖K‖ ^ 2) / 2 * (‖z.1‖ ^ 2 / τ + ‖z.2‖ ^ 2 / σ) ≤ pdhgNormSq K τ σ z := by
  -- With `s = τ σ ‖K‖²` and `t = (1 + s) / 2`, the form with step sizes `τ / t` and `σ / t` is
  -- nonnegative, since `s ≤ t²`.
  set s := τ * σ * ‖K‖ ^ 2 with hs
  have ht : 0 < (1 + s) / 2 := by
    have : 0 ≤ s := by positivity
    linarith
  have hst : τ / ((1 + s) / 2) * (σ / ((1 + s) / 2)) * ‖K‖ ^ 2 ≤ 1 := by
    rw [div_mul_div_comm, div_mul_eq_mul_div, ← hs, div_le_one (mul_pos ht ht)]
    linarith [sq_nonneg (1 - s)]
  have h := pdhgNormSq_nonneg (div_pos hτ ht) (div_pos hσ ht) hst z
  rw [pdhgNormSq_def, div_div_eq_mul_div, div_div_eq_mul_div] at h
  rw [pdhgNormSq_def]
  linear_combination h

/-- When `τ σ ‖K‖² ≤ 1`, the primal–dual quadratic form is at most twice the diagonal one. -/
private theorem pdhgNormSq_le (hτ : 0 < τ) (hσ : 0 < σ) (hK : τ * σ * ‖K‖ ^ 2 ≤ 1)
    (z : X × Y) : pdhgNormSq K τ σ z ≤ 2 * (‖z.1‖ ^ 2 / τ + ‖z.2‖ ^ 2 / σ) := by
  have h := pdhgNormSq_nonneg hτ hσ hK (z.1, -z.2)
  simp only [pdhgNormSq_def, norm_neg, inner_neg_left] at h ⊢
  linarith

end InnerProductSpace

section Hilbert

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- One step of the *primal–dual hybrid gradient method* (Chambolle–Pock, Algorithm 6): from
`z = (x, y)`, the primal proximal step `x⁺ = prox(τ g)(x - τ K* y)` followed by the dual proximal
step `y⁺ = prox(σ f⋆)(y + σ K (2 x⁺ - x))` at the extrapolated point `2 x⁺ - x`. -/
noncomputable def pdhgStep (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (τ σ : ℝ)
    (z : X × Y) : X × Y :=
  (prox g τ (z.1 - τ • ContinuousLinearMap.adjoint K z.2),
    prox (fenchelConjugate (innerₗ Y) f) σ
      (z.2 + σ • K ((2 : ℝ) • prox g τ (z.1 - τ • ContinuousLinearMap.adjoint K z.2) - z.1)))

/-- The iterates of the primal–dual hybrid gradient method from `z₀`. -/
noncomputable def pdhgSeq (K : X →L[ℝ] Y) (f : Y → EReal) (g : X → EReal) (τ σ : ℝ)
    (z₀ : X × Y) (k : ℕ) : X × Y :=
  (pdhgStep K f g τ σ)^[k] z₀

variable {K : X →L[ℝ] Y} {f : Y → EReal} {g : X → EReal} {τ σ : ℝ}

/-- The primal part of a step is the proximal point `prox(τ g)(x - τ K* y)`. -/
@[simp]
theorem pdhgStep_fst (z : X × Y) :
    (pdhgStep K f g τ σ z).1 = prox g τ (z.1 - τ • ContinuousLinearMap.adjoint K z.2) := (rfl)

/-- The dual part of a step is the proximal point `prox(σ f⋆)(y + σ K (2 x⁺ - x))`. -/
@[simp]
theorem pdhgStep_snd (z : X × Y) :
    (pdhgStep K f g τ σ z).2 = prox (fenchelConjugate (innerₗ Y) f) σ
      (z.2 + σ • K ((2 : ℝ) • (pdhgStep K f g τ σ z).1 - z.1)) := (rfl)

/-- The run starts at `z₀`. -/
@[simp]
theorem pdhgSeq_zero (z₀ : X × Y) : pdhgSeq K f g τ σ z₀ 0 = z₀ := (rfl)

/-- Each iterate is one step from the previous one. -/
@[simp]
theorem pdhgSeq_succ (z₀ : X × Y) (k : ℕ) :
    pdhgSeq K f g τ σ z₀ (k + 1) = pdhgStep K f g τ σ (pdhgSeq K f g τ σ z₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- For closed proper convex `g` and `τ > 0`, the value of `g` at the primal part of a step is not
`⊤`. -/
theorem apply_pdhgStep_fst_ne_top (hg : ClosedProperConvex g) (hτ : 0 < τ) (z : X × Y) :
    g (pdhgStep K f g τ σ z).1 ≠ ⊤ := by
  rw [pdhgStep_fst]
  exact apply_prox_ne_top hg hτ _

/-- For closed proper convex `f⋆` and `σ > 0`, the value of `f⋆` at the dual part of a step is not
`⊤`. -/
theorem fenchelConjugate_pdhgStep_snd_ne_top
    (hf : ClosedProperConvex (fenchelConjugate (innerₗ Y) f)) (hσ : 0 < σ) (z : X × Y) :
    fenchelConjugate (innerₗ Y) f (pdhgStep K f g τ σ z).2 ≠ ⊤ := by
  rw [pdhgStep_snd]
  exact apply_prox_ne_top hf hσ _

/-- The one-step inequality of the primal–dual hybrid gradient method, between real
representatives. Let `g` and `f⋆` be closed proper convex, `τ, σ > 0`, and `(x, y)` with `g x ≠ ⊤`
and `f⋆ y ≠ ⊤`. For a step from `z` to `z⁺ = (x⁺, y⁺)`, the gap `L(x⁺, y) - L(x, y⁺)` plus half the
primal–dual quadratic form of `z⁺ - (x, y)` and of `z⁺ - z` is at most half the quadratic form of
`z - (x, y)`. -/
theorem toReal_apply_pdhgStep_add_le (hg : ClosedProperConvex g)
    (hf : ClosedProperConvex (fenchelConjugate (innerₗ Y) f)) (hτ : 0 < τ) (hσ : 0 < σ)
    (z : X × Y) {x : X} (hx : g x ≠ ⊤) {y : Y} (hy : fenchelConjugate (innerₗ Y) f y ≠ ⊤) :
    (g (pdhgStep K f g τ σ z).1).toReal + ⟪y, K (pdhgStep K f g τ σ z).1⟫ -
        (fenchelConjugate (innerₗ Y) f y).toReal -
        ((g x).toReal + ⟪(pdhgStep K f g τ σ z).2, K x⟫ -
          (fenchelConjugate (innerₗ Y) f (pdhgStep K f g τ σ z).2).toReal) +
        (pdhgNormSq K τ σ (pdhgStep K f g τ σ z - (x, y)) +
          pdhgNormSq K τ σ (pdhgStep K f g τ σ z - z)) / 2 ≤
      pdhgNormSq K τ σ (z - (x, y)) / 2 := by
  set h := fenchelConjugate (innerₗ Y) f
  obtain ⟨x₀, y₀⟩ := z
  set x₁ := prox g τ (x₀ - τ • ContinuousLinearMap.adjoint K y₀) with hx₁
  set y₁ := prox h σ (y₀ + σ • K ((2 : ℝ) • x₁ - x₀)) with hy₁
  have hz : pdhgStep K f g τ σ (x₀, y₀) = (x₁, y₁) :=
    Prod.ext (pdhgStep_fst _) (by rw [pdhgStep_snd, pdhgStep_fst])
  -- The proximal inequalities of the primal and of the dual step.
  have hA := toReal_apply_prox_add_smul_add_le hg hτ x₀ (-ContinuousLinearMap.adjoint K y₀) hx
  rw [smul_neg, ← sub_eq_add_neg, ← hx₁] at hA
  have hB := toReal_apply_prox_add_smul_add_le hf hσ y₀ (K ((2 : ℝ) • x₁ - x₀)) hy
  rw [← hy₁] at hB
  -- Expand every inner product into the pairings `⟪yᵢ, K xⱼ⟫` and combine.
  rw [inner_neg_right, real_inner_comm, ContinuousLinearMap.adjoint_inner_left] at hA
  rw [hz]
  simp only [pdhgNormSq_def, Prod.mk_sub_mk, map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_right] at hA hB ⊢
  rw [norm_sub_rev x x₁, norm_sub_rev x x₀] at hA
  rw [norm_sub_rev y y₁, norm_sub_rev y y₀] at hB
  linear_combination hA + hB

/-- **The one-step inequality of the primal–dual hybrid gradient method.** Let `g` be closed
proper convex, `f` arbitrary, `τ, σ > 0`, and `(x, y)` with `g x ≠ ⊤` and `f⋆ y ≠ ⊤`. One step
from `z` to `z⁺ = pdhgStep K f g τ σ z` satisfies, with `‖·‖²_M` the quadratic form
`TauCeti.pdhgNormSq K τ σ`,
`L(x⁺, y) + (‖z⁺ - (x, y)‖²_M + ‖z⁺ - z‖²_M) / 2 ≤ L(x, y⁺) + ‖z - (x, y)‖²_M / 2`.
This is the proximal-point inequality of the method in the primal–dual metric
(Chambolle–Pock, proof of Theorem 5.1). -/
theorem saddleLagrangian_pdhgStep_add_le (hg : ClosedProperConvex g) (hτ : 0 < τ) (hσ : 0 < σ)
    (z : X × Y) {x : X} (hx : g x ≠ ⊤) {y : Y} (hy : fenchelConjugate (innerₗ Y) f y ≠ ⊤) :
    saddleLagrangian K f g (pdhgStep K f g τ σ z).1 y +
        (((pdhgNormSq K τ σ (pdhgStep K f g τ σ z - (x, y)) +
          pdhgNormSq K τ σ (pdhgStep K f g τ σ z - z)) / 2 : ℝ) : EReal) ≤
      saddleLagrangian K f g x (pdhgStep K f g τ σ z).2 +
        ((pdhgNormSq K τ σ (z - (x, y)) / 2 : ℝ) : EReal) := by
  by_cases hf : ∀ v, f v = ⊤
  · rw [saddleLagrangian_eq_top_of_forall_eq_top K hf (hg.ne_bot x), EReal.top_add_coe]
    exact le_top
  obtain ⟨v, hv⟩ := not_forall.1 hf
  have hf' := closedProperConvex_fenchelConjugate_innerₗ hv hy
  have h := toReal_apply_pdhgStep_add_le (K := K) hg hf' hτ hσ z hx hy
  rw [saddleLagrangian_eq_coe K (apply_pdhgStep_fst_ne_top hg hτ z) (hg.ne_bot _) hy
      (hf'.ne_bot y),
    saddleLagrangian_eq_coe K hx (hg.ne_bot x) (fenchelConjugate_pdhgStep_snd_ne_top hf' hσ z)
      (hf'.ne_bot _)]
  norm_cast
  linarith

/-- **The distance to a saddle point drops at every step.** Let `g` and `f⋆` be closed proper
convex, `τ, σ > 0` and `w` a saddle point of `L`. In the primal–dual quadratic form `‖·‖²_M`, that
is `TauCeti.pdhgNormSq K τ σ`, a step from `z` to `z⁺` satisfies
`‖z⁺ - w‖²_M + ‖z⁺ - z‖²_M ≤ ‖z - w‖²_M`. No bound on `τ σ ‖K‖²` is needed. -/
theorem pdhgNormSq_pdhgStep_add_le_of_isSaddlePointOn (hg : ClosedProperConvex g)
    (hf : ClosedProperConvex (fenchelConjugate (innerₗ Y) f)) (hτ : 0 < τ) (hσ : 0 < σ)
    {w : X × Y} (hw : IsSaddlePointOn Set.univ Set.univ (saddleLagrangian K f g) w.1 w.2)
    (z : X × Y) :
    pdhgNormSq K τ σ (pdhgStep K f g τ σ z - w) +
        pdhgNormSq K τ σ (pdhgStep K f g τ σ z - z) ≤ pdhgNormSq K τ σ (z - w) := by
  obtain ⟨hx, hy, hw⟩ := (isSaddlePointOn_saddleLagrangian_iff_toReal hg hf).1 hw
  have h := toReal_apply_pdhgStep_add_le (K := K) hg hf hτ hσ z hx hy
  have hgap := hw (pdhgStep K f g τ σ z).1 (apply_pdhgStep_fst_ne_top hg hτ z)
    (pdhgStep K f g τ σ z).2 (fenchelConjugate_pdhgStep_snd_ne_top hf hσ z)
  rw [Prod.mk.eta] at h
  linarith

/-- Along a run with `τ σ ‖K‖² ≤ 1`, the real gaps `L(xᵢ, y) - L(x, yᵢ)` of the iterates
`1, …, k` sum to at most `‖x - x⁰‖² / τ + ‖y - y⁰‖² / σ`: the one-step inequalities telescope,
and the quadratic form is nonnegative and at most twice the diagonal one. -/
private theorem sum_pdhgSeq_toReal_le (hg : ClosedProperConvex g)
    (hf : ClosedProperConvex (fenchelConjugate (innerₗ Y) f)) (hτ : 0 < τ) (hσ : 0 < σ)
    (hK : τ * σ * ‖K‖ ^ 2 ≤ 1) (z₀ : X × Y) (k : ℕ) {x : X} (hx : g x ≠ ⊤) {y : Y}
    (hy : fenchelConjugate (innerₗ Y) f y ≠ ⊤) :
    ∑ i ∈ Icc 1 k, ((g (pdhgSeq K f g τ σ z₀ i).1).toReal + ⟪y, K (pdhgSeq K f g τ σ z₀ i).1⟫ -
        (fenchelConjugate (innerₗ Y) f y).toReal -
        ((g x).toReal + ⟪(pdhgSeq K f g τ σ z₀ i).2, K x⟫ -
          (fenchelConjugate (innerₗ Y) f (pdhgSeq K f g τ σ z₀ i).2).toReal)) ≤
      ‖x - z₀.1‖ ^ 2 / τ + ‖y - z₀.2‖ ^ 2 / σ := by
  set z := pdhgSeq K f g τ σ z₀
  set N : ℕ → ℝ := fun i ↦ pdhgNormSq K τ σ (z i - (x, y)) / 2 with hN
  have hsum (n : ℕ) : ∑ i ∈ Icc 1 n, ((g (z i).1).toReal + ⟪y, K (z i).1⟫ -
      (fenchelConjugate (innerₗ Y) f y).toReal - ((g x).toReal + ⟪(z i).2, K x⟫ -
        (fenchelConjugate (innerₗ Y) f (z i).2).toReal)) + N n ≤ N 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := toReal_apply_pdhgStep_add_le (K := K) hg hf hτ hσ (z n) hx hy
      have hpos := pdhgNormSq_nonneg hτ hσ hK (pdhgStep K f g τ σ (z n) - z n)
      rw [sum_Icc_succ_top (Nat.le_add_left 1 n)]
      simp only [hN, z, pdhgSeq_succ] at hstep ih ⊢
      linarith
  have hNk : 0 ≤ N k := div_nonneg (pdhgNormSq_nonneg hτ hσ hK _) zero_le_two
  have hN0 := pdhgNormSq_le hτ hσ hK (z₀ - (x, y))
  simp only [hN, z, pdhgSeq_zero, Prod.fst_sub, Prod.snd_sub, norm_sub_rev z₀.1,
    norm_sub_rev z₀.2] at hN0 hsum hNk ⊢
  linarith [hsum k]

/-- **The ergodic gap bound of the primal–dual hybrid gradient method** (Chambolle–Pock,
Theorem 5.1, (5.10), with `h = 0`). Let `g` be closed proper convex, `f` arbitrary,
`τ, σ > 0` with `τ σ ‖K‖² ≤ 1`, and `k ≥ 1`. For every `(x, y)` with `g x ≠ ⊤` and `f⋆ y ≠ ⊤`, the
averages `Xₖ`, `Yₖ` of the iterates `1, …, k` from `z₀ = (x⁰, y⁰)` satisfy
`L(Xₖ, y) ≤ L(x, Yₖ) + (‖x - x⁰‖² / τ + ‖y - y⁰‖² / σ) / k`. -/
theorem pdhg_gap_le (hg : ClosedProperConvex g) (hτ : 0 < τ) (hσ : 0 < σ)
    (hK : τ * σ * ‖K‖ ^ 2 ≤ 1) (z₀ : X × Y) {k : ℕ} (hk : 0 < k) {x : X} (hx : g x ≠ ⊤) {y : Y}
    (hy : fenchelConjugate (innerₗ Y) f y ≠ ⊤) :
    saddleLagrangian K f g ((k : ℝ)⁻¹ • ∑ i ∈ Icc 1 k, (pdhgSeq K f g τ σ z₀ i).1) y ≤
      saddleLagrangian K f g x ((k : ℝ)⁻¹ • ∑ i ∈ Icc 1 k, (pdhgSeq K f g τ σ z₀ i).2) +
        (((‖x - z₀.1‖ ^ 2 / τ + ‖y - z₀.2‖ ^ 2 / σ) / k : ℝ) : EReal) := by
  by_cases hf : ∀ v, f v = ⊤
  · rw [saddleLagrangian_eq_top_of_forall_eq_top K hf (hg.ne_bot x), EReal.top_add_coe]
    exact le_top
  obtain ⟨v, hv⟩ := not_forall.1 hf
  have hf' := closedProperConvex_fenchelConjugate_innerₗ hv hy
  have hbound := sum_pdhgSeq_toReal_le (K := K) hg hf' hτ hσ hK z₀ k hx hy
  rw [smul_sum, smul_sum]
  set h := fenchelConjugate (innerₗ Y) f
  set z := pdhgSeq K f g τ σ z₀
  -- The iterates `i ≥ 1` are proximal points, where `g` and `f⋆` are finite.
  have hgi : ∀ i ∈ Icc 1 k, g (z i).1 ≠ ⊤ := fun i hi ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.1 hi).1
    simpa only [z, pdhgSeq_succ] using apply_pdhgStep_fst_ne_top hg hτ _
  have hhi : ∀ i ∈ Icc 1 k, h (z i).2 ≠ ⊤ := fun i hi ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.1 hi).1
    simpa only [z, pdhgSeq_succ] using fenchelConjugate_pdhgStep_snd_ne_top hf' hσ _
  -- By convexity, `g` and `f⋆` are finite at the averages and below the averaged values.
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hw₀ : ∀ i ∈ Icc 1 k, (0 : ℝ) ≤ (k : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw₁ : ∑ _i ∈ Icc 1 k, (k : ℝ)⁻¹ = 1 := by
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_inv_cancel₀ hk'.ne']
  have hgX : g (∑ i ∈ Icc 1 k, (k : ℝ)⁻¹ • (z i).1) ≠ ⊤ :=
    (convex_setOf_ne_top hg.convex_epigraph).sum_mem hw₀ hw₁ hgi
  have hgXle := (convexOn_toReal hg.convex_epigraph hg.ne_bot).map_sum_le hw₀ hw₁ hgi
  have hhY : h (∑ i ∈ Icc 1 k, (k : ℝ)⁻¹ • (z i).2) ≠ ⊤ :=
    (convex_setOf_ne_top hf'.convex_epigraph).sum_mem hw₀ hw₁ hhi
  have hhYle := (convexOn_toReal hf'.convex_epigraph hf'.ne_bot).map_sum_le hw₀ hw₁ hhi
  rw [saddleLagrangian_eq_coe K hgX (hg.ne_bot _) hy (hf'.ne_bot y),
    saddleLagrangian_eq_coe K hx (hg.ne_bot x) hhY (hf'.ne_bot _)]
  norm_cast
  -- Average the real gaps; the pairings with `K` are linear in the averaged variable.
  have havg : (k : ℝ)⁻¹ * _ ≤ _ / k := (inv_mul_eq_div _ _).trans_le
    (div_le_div_of_nonneg_right hbound hk'.le)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_sub, mul_add, ← mul_assoc, inv_mul_cancel₀ hk'.ne', one_mul] at havg
  simp only [map_smul, map_sum, real_inner_smul_left, real_inner_smul_right, sum_inner,
    inner_sum, mul_sum, smul_eq_mul] at havg hgXle hhYle ⊢
  linarith

end Hilbert

end TauCeti
