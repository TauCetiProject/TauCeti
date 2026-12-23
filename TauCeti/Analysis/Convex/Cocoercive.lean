/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.Strong

/-!
# Cocoercive gradients and the Lipschitz bound for the gradient step

Let `f` be a real function on a real inner product space and `G` a field such that `f` lies
between its tangent hyperplanes and the tangent paraboloids of curvature `β`:

`0 ≤ f z - f x - ⟪G x, z - x⟫ ≤ β / 2 * ‖z - x‖ ^ 2`.

Then `G` is *cocoercive*: `‖G x - G y‖ ^ 2 ≤ β * ⟪G x - G y, x - y⟫`
(`TauCeti.norm_sub_sq_le_mul_inner_sub`). This holds for every real `β`; for `β ≤ 0` the field
is constant.

A function `U` whose gradient `g` is `L`-Lipschitz lies below its tangent paraboloids of curvature
`L` (`TauCeti.le_add_inner_add_of_lipschitzWith`). For an `m`-strongly convex `U` whose gradient
`g` is `L`-Lipschitz, the function
`U - m / 2 * ‖·‖ ^ 2` satisfies these bounds with `β = L - m` and the field `g - m • id`, so
`g - m • id` is cocoercive with constant `L - m` (`StrongConvexOn.norm_sub_sq_le_mul_inner_sub`).
Consequently, for `0 ≤ h` with `h * (m + L) ≤ 2`, the gradient step `x ↦ x - h • g x` is
`(1 - h * m)`-Lipschitz (`StrongConvexOn.norm_sub_smul_sub_le`,
`StrongConvexOn.lipschitzWith_sub_smul`), a contraction when `0 < h * m`. The modulus `m` is any
real number; when `m > L` the hypotheses force the space to be trivial.

A map `g` whose derivative at every point of a convex set `s` is a positive operator with
quadratic form at most `M * ‖v‖ ^ 2` is cocoercive on `s` with constant `M`
(`Convex.norm_sub_sq_le_mul_inner_sub_of_hasFDerivAt`), hence `M`-Lipschitz there
(`Convex.lipschitzOnWith_of_hasFDerivAt_of_isPositive`). The set need not be open, and only the
derivative at points of `s` enters. For the gradient of a function whose Hessian is bounded above
on a convex sublevel set, these are the curvature bound (6.44) and the Lipschitz bound used in
Nocedal and Wright's global convergence proof for BFGS.

"`U` has gradient `g`" is stated as `HasFDerivAt U (innerSL ℝ (g x)) x` for every `x`, which needs
no completeness of the space.

## Main results

* `TauCeti.le_add_inner_add_of_lipschitzWith`: the descent lemma for an `L`-Lipschitz gradient.
* `TauCeti.norm_sub_sq_le_mul_inner_sub`: cocoercivity from the two-sided first-order bounds.
* `StrongConvexOn.norm_sub_sq_le_mul_inner_sub`: cocoercivity of `g - m • id` with constant
  `L - m` for an `m`-strongly convex function with `L`-Lipschitz gradient `g`.
* `StrongConvexOn.norm_sub_smul_sub_le`: the gradient step with step `h` is `(1 - h * m)`-Lipschitz
  when `0 ≤ h` and `h * (m + L) ≤ 2`, a contraction when moreover `0 < h * m`.
* `StrongConvexOn.lipschitzWith_sub_smul`: the same statement as a Lipschitz bound.
* `Convex.norm_sub_sq_le_mul_inner_sub_of_hasFDerivAt`: cocoercivity on a convex set from a
  positive derivative bounded above.
* `Convex.lipschitzOnWith_of_hasFDerivAt_of_isPositive`: the same hypotheses give a Lipschitz bound.

## References

* Y. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.1.5
  (cocoercivity of the gradient of a convex function with Lipschitz gradient).
* A. S. Dalalyan, *Further and stronger analogy between sampling and optimization: Langevin Monte
  Carlo and gradient descent*, COLT 2017, Lemma 1 (contraction of the gradient step).
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, Assumption 6.1
  and (6.44) (curvature bounds from Hessian bounds on a convex sublevel set).
-/

public section

open Set
open scoped InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace TauCeti

/-- **The descent lemma for a Lipschitz gradient.** A function `U` with `L`-Lipschitz gradient `g`
lies below its tangent paraboloids of curvature `L`:
`U z ≤ U x + ⟪g x, z - x⟫ + L / 2 * ‖z - x‖ ^ 2`. -/
theorem le_add_inner_add_of_lipschitzWith {U : E → ℝ} {g : E → E} {L : ℝ≥0}
    (hUg : ∀ x, HasFDerivAt U (innerSL ℝ (g x)) x) (hg : LipschitzWith L g) (x z : E) :
    U z ≤ U x + ⟪g x, z - x⟫_ℝ + L / 2 * ‖z - x‖ ^ 2 := by
  have h := le_add_apply_add_of_norm_sub_le (x := x) (h := z - x) (L := L)
    (D := fun y ↦ innerSL ℝ (g y)) (fun y _ ↦ (hUg y).hasFDerivWithinAt) fun y _ ↦ by
      rw [← map_sub, innerSL_apply_norm, ← dist_eq_norm, ← dist_eq_norm]
      exact hg.dist_le_mul y x
  simpa only [add_sub_cancel, innerSL_apply_apply] using h

/-- **Cocoercivity from first-order bounds.** If `f` lies above its tangent hyperplanes
`z ↦ f x + ⟪G x, z - x⟫` and below the paraboloids obtained by adding `β / 2 * ‖z - x‖ ^ 2`, then
`‖G x - G y‖ ^ 2 ≤ β * ⟪G x - G y, x - y⟫`. -/
theorem norm_sub_sq_le_mul_inner_sub {f : E → ℝ} {G : E → E} {β : ℝ}
    (hlow : ∀ x z, f x + ⟪G x, z - x⟫_ℝ ≤ f z)
    (hup : ∀ x z, f z ≤ f x + ⟪G x, z - x⟫_ℝ + β / 2 * ‖z - x‖ ^ 2) (x y : E) :
    ‖G x - G y‖ ^ 2 ≤ β * ⟪G x - G y, x - y⟫_ℝ := by
  set v := G x - G y
  -- Moving from `y` by `t • v` and from `x` by `-t • v` and comparing the bounds gives a
  -- quadratic inequality in `t`.
  have key : ∀ t : ℝ, 2 * t * ‖v‖ ^ 2 - β * t ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, x - y⟫_ℝ := by
    intro t
    have h₁ := hlow x (y + t • v)
    have h₂ := hup y (y + t • v)
    have h₃ := hlow y (x - t • v)
    have h₄ := hup x (x - t • v)
    rw [show y + t • v - x = -(x - y) + t • v by abel] at h₁
    rw [add_sub_cancel_left] at h₂
    rw [show x - t • v - y = (x - y) - t • v by abel] at h₃
    rw [sub_sub_cancel_left] at h₄
    simp only [inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
      norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h₁ h₂ h₃ h₄
    have hv : t * ⟪G x, v⟫_ℝ - t * ⟪G y, v⟫_ℝ = t * ‖v‖ ^ 2 := by
      rw [← mul_sub, ← inner_sub_left, real_inner_self_eq_norm_sq]
    have hxy : ⟪v, x - y⟫_ℝ = ⟪G x, x⟫_ℝ - ⟪G x, y⟫_ℝ - (⟪G y, x⟫_ℝ - ⟪G y, y⟫_ℝ) := by
      simp only [v, inner_sub_left, inner_sub_right]
      ring
    linarith
  rcases lt_or_ge 0 β with hβ | hβ
  · -- For `β > 0` the choice `t = 1 / β` gives the claim.
    have := key (1 / β)
    field_simp at this
    nlinarith
  · -- For `β ≤ 0` the quadratic inequality forces `v = 0`.
    have hv0 : ‖v‖ ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < ‖v‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      have hk := key ((|⟪v, x - y⟫_ℝ| + 1) / ‖v‖ ^ 2)
      have ht : (|⟪v, x - y⟫_ℝ| + 1) / ‖v‖ ^ 2 * ‖v‖ ^ 2 = |⟪v, x - y⟫_ℝ| + 1 :=
        div_mul_cancel₀ _ hpos.ne'
      have hβt : β * ((|⟪v, x - y⟫_ℝ| + 1) / ‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hβ (sq_nonneg _)) hpos.le
      have h2 : 2 * ((|⟪v, x - y⟫_ℝ| + 1) / ‖v‖ ^ 2) * ‖v‖ ^ 2 = 2 * (|⟪v, x - y⟫_ℝ| + 1) := by
        rw [mul_assoc, ht]
      linarith [h2, le_abs_self ⟪v, x - y⟫_ℝ, abs_nonneg ⟪v, x - y⟫_ℝ]
    have hv : v = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hv0)
    simp [hv]

end TauCeti

namespace StrongConvexOn

variable {U : E → ℝ} {g : E → E} {m h : ℝ} {L : ℝ≥0}

/-- **Cocoercivity of the shifted gradient.** If `U` is `m`-strongly convex with `L`-Lipschitz
gradient `g`, then `g - m • id` is cocoercive with constant `L - m`:
`‖(g x - m • x) - (g y - m • y)‖ ^ 2 ≤ (L - m) * ⟪(g x - m • x) - (g y - m • y), x - y⟫`. -/
theorem norm_sub_sq_le_mul_inner_sub (hU : StrongConvexOn univ m U)
    (hUg : ∀ x, HasFDerivAt U (innerSL ℝ (g x)) x) (hg : LipschitzWith L g) (x y : E) :
    ‖(g x - m • x) - (g y - m • y)‖ ^ 2 ≤
      (L - m) * ⟪(g x - m • x) - (g y - m • y), x - y⟫_ℝ := by
  -- The function `U - m / 2 * ‖·‖ ^ 2` lies between its tangent hyperplanes and its tangent
  -- paraboloids of curvature `L - m`, for the field `g - m • id`.
  have hnorm : ∀ x z : E, ‖z‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, z - x⟫_ℝ + ‖z - x‖ ^ 2 := fun x z ↦ by
    simpa only [add_sub_cancel] using norm_add_sq_real x (z - x)
  refine TauCeti.norm_sub_sq_le_mul_inner_sub (f := fun x ↦ U x - m / 2 * ‖x‖ ^ 2)
    (G := fun x ↦ g x - m • x) (β := L - m)
    (fun x z ↦ ?_) (fun x z ↦ ?_) x y
  · have h := hU.add_add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ z)
      (hUg x).hasFDerivWithinAt
    rw [innerSL_apply_apply] at h
    rw [inner_sub_left, real_inner_smul_left, hnorm x z]
    linarith
  · have h := TauCeti.le_add_inner_add_of_lipschitzWith hUg hg x z
    rw [inner_sub_left, real_inner_smul_left, hnorm x z]
    linarith

/-- **Lipschitz bound for the gradient step.** If `U` is `m`-strongly convex with `L`-Lipschitz
gradient `g`, `0 ≤ h` and `h * (m + L) ≤ 2`, then
`‖(x - h • g x) - (y - h • g y)‖ ≤ (1 - h * m) * ‖x - y‖`. This is a contraction when
`0 < h * m`. -/
theorem norm_sub_smul_sub_le (hU : StrongConvexOn univ m U)
    (hUg : ∀ x, HasFDerivAt U (innerSL ℝ (g x)) x) (hg : LipschitzWith L g) (hh : 0 ≤ h)
    (hhmL : h * (m + L) ≤ 2) (x y : E) :
    ‖(x - h • g x) - (y - h • g y)‖ ≤ (1 - h * m) * ‖x - y‖ := by
  set w := (g x - m • x) - (g y - m • y)
  have hco := hU.norm_sub_sq_le_mul_inner_sub hUg hg x y
  -- Strong convexity gives `m * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫`, and the Lipschitz bound gives
  -- `⟪g x - g y, x - y⟫ ≤ L * ‖x - y‖ ^ 2`.
  have hmono : m * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by
    have := hU.le_sub_apply_of_hasFDerivWithinAt (mem_univ x) (mem_univ y)
      (hUg x).hasFDerivWithinAt (hUg y).hasFDerivWithinAt
    rwa [← map_sub, innerSL_apply_apply] at this
  have hlip : ⟪g x - g y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 := by
    have hd : ‖g x - g y‖ ≤ L * ‖x - y‖ := by
      simpa only [dist_eq_norm] using hg.dist_le_mul x y
    nlinarith [real_inner_le_norm (g x - g y) (x - y), norm_nonneg (x - y)]
  have hw : ⟪w, x - y⟫_ℝ = ⟪g x - g y, x - y⟫_ℝ - m * ‖x - y‖ ^ 2 := by
    rw [show w = (g x - g y) - m • (x - y) by simp only [w, smul_sub]; abel, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hstep : (x - h • g x) - (y - h • g y) = (1 - h * m) • (x - y) - h • w := by
    simp only [w, smul_sub, sub_smul, one_smul, smul_smul]
    abel
  -- Expanding the square, the cross term absorbs `h ^ 2 * ‖w‖ ^ 2` by cocoercivity.
  have hsq : ‖(x - h • g x) - (y - h • g y)‖ ^ 2 ≤ ((1 - h * m) * ‖x - y‖) ^ 2 := by
    rw [hstep]
    simp only [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow,
      sq_abs, real_inner_comm w]
    have hc : 0 ≤ ⟪w, x - y⟫_ℝ := by linarith
    nlinarith [mul_nonneg (mul_nonneg hh hc) (by linarith : (0 : ℝ) ≤ 2 - h * (m + L)),
      mul_le_mul_of_nonneg_left hco (sq_nonneg h)]
  -- The factor `1 - h * m` is nonnegative unless `x = y`.
  have hnn : 0 ≤ (1 - h * m) * ‖x - y‖ := by
    rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
    · have : 0 ≤ (1 - h * m) * ‖x - y‖ ^ 2 := by
        nlinarith [mul_nonneg hh (sub_nonneg.2 (hmono.trans hlip)), sq_nonneg ‖x - y‖]
      exact mul_nonneg (nonneg_of_mul_nonneg_left (by nlinarith) (pow_pos hpos 2)) hpos.le
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hnn two_ne_zero).1 hsq

/-- **The gradient step is Lipschitz.** If `U` is `m`-strongly convex with `L`-Lipschitz gradient
`g`, `0 ≤ h` and `h * (m + L) ≤ 2`, then `x ↦ x - h • g x` is `(1 - h * m)`-Lipschitz. -/
theorem lipschitzWith_sub_smul (hU : StrongConvexOn univ m U)
    (hUg : ∀ x, HasFDerivAt U (innerSL ℝ (g x)) x) (hg : LipschitzWith L g) (hh : 0 ≤ h)
    (hhmL : h * (m + L) ≤ 2) : LipschitzWith (1 - h * m).toNNReal fun x ↦ x - h • g x :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
    exact (hU.norm_sub_smul_sub_le hUg hg hh hhmL x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end StrongConvexOn

namespace Convex

variable {s : Set E} {g : E → E} {H : E → E →L[ℝ] E} {M : ℝ} {x y : E}

/-- The mean value theorem for `⟪g ·, w⟫` on a convex set: the change of `⟪g ·, w⟫` between two
points of `s` is the value of `⟪H z ·, w⟫` on their difference at some `z ∈ s`. -/
private theorem exists_inner_sub_eq (hs : Convex ℝ s) (hH : ∀ x ∈ s, HasFDerivAt g (H x) x)
    (hx : x ∈ s) (hy : y ∈ s) (w : E) : ∃ z ∈ s, ⟪g x - g y, w⟫_ℝ = ⟪H z (x - y), w⟫_ℝ := by
  obtain ⟨z, hz, h⟩ := domain_mvt (f := fun u ↦ innerSL ℝ w (g u))
    (f' := fun z ↦ (innerSL ℝ w).comp (H z))
    (fun z hz ↦ ((innerSL ℝ w).hasFDerivAt.comp z (hH z hz)).hasFDerivWithinAt) hs hy hx
  refine ⟨z, hs.segment_subset hy hx hz, ?_⟩
  simpa [inner_sub_right, real_inner_comm w] using h

/-- **Cocoercivity from a Hessian bound.** Let `g : E → E` have derivative `H x` at every point
`x` of a convex set `s`, each `H x` a positive operator with `⟪H x v, v⟫ ≤ M * ‖v‖ ^ 2`. Then `g`
is cocoercive on `s` with constant `M`: `‖g x - g y‖ ^ 2 ≤ M * ⟪g x - g y, x - y⟫` for
`x, y ∈ s`. For a gradient `g = ∇ f` with Hessian `H` this is Nocedal–Wright (6.44). -/
theorem norm_sub_sq_le_mul_inner_sub_of_hasFDerivAt (hs : Convex ℝ s)
    (hH : ∀ x ∈ s, HasFDerivAt g (H x) x) (hpos : ∀ x ∈ s, (H x).IsPositive)
    (hM : ∀ x ∈ s, ∀ v, ⟪H x v, v⟫_ℝ ≤ M * ‖v‖ ^ 2) (hx : x ∈ s) (hy : y ∈ s) :
    ‖g x - g y‖ ^ 2 ≤ M * ⟪g x - g y, x - y⟫_ℝ := by
  -- `⟪g x - g y, x - y⟫` is a value of the quadratic form of some `H z`.
  obtain ⟨z, hz, hp⟩ := exists_inner_sub_eq hs hH hx hy (x - y)
  have hp0 : 0 ≤ ⟪g x - g y, x - y⟫_ℝ := hp ▸ (hpos z hz).inner_nonneg_left _
  have hpM : ⟪g x - g y, x - y⟫_ℝ ≤ M * ‖x - y‖ ^ 2 := hp ▸ hM z hz _
  -- For every `t`, positivity of some `H z` at `t • (x - y) - (g x - g y)` gives a quadratic
  -- inequality in `t`.
  have key (t : ℝ) : 2 * t * ‖g x - g y‖ ^ 2 - t ^ 2 * ⟪g x - g y, x - y⟫_ℝ ≤
      M * ‖g x - g y‖ ^ 2 := by
    obtain ⟨z, hz, h⟩ :=
      exists_inner_sub_eq hs hH hx hy ((2 * t) • (g x - g y) - t ^ 2 • (x - y))
    generalize g x - g y = d at h ⊢
    generalize x - y = u at h ⊢
    have hsymm : ⟪H z d, u⟫_ℝ = ⟪H z u, d⟫_ℝ := by
      rw [← ContinuousLinearMap.coe_coe, (hpos z hz).isSymmetric d u, real_inner_comm]
    have h0 := (hpos z hz).inner_nonneg_left (t • u - d)
    have h1 := hM z hz d
    simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hsymm] at h0
    nlinarith
  rcases lt_or_ge 0 M with hM0 | hM0
  · -- For `M > 0` the choice `t = M` gives the claim.
    nlinarith [key M]
  · -- For `M ≤ 0`, `⟪g x - g y, x - y⟫ = 0`, and the inequality at `t = 1` forces `g x = g y`.
    have hp00 : ⟪g x - g y, x - y⟫_ℝ = 0 :=
      le_antisymm (hpM.trans (mul_nonpos_of_nonpos_of_nonneg hM0 (sq_nonneg _))) hp0
    rw [hp00, mul_zero]
    nlinarith [key 1, mul_nonpos_of_nonpos_of_nonneg hM0 (sq_nonneg ‖g x - g y‖)]

/-- **A Hessian bound gives a Lipschitz map.** Under the hypotheses of
`Convex.norm_sub_sq_le_mul_inner_sub_of_hasFDerivAt`, `g` is `M`-Lipschitz on `s` (and constant on
`s` when `M ≤ 0`). -/
theorem lipschitzOnWith_of_hasFDerivAt_of_isPositive (hs : Convex ℝ s)
    (hH : ∀ x ∈ s, HasFDerivAt g (H x) x) (hpos : ∀ x ∈ s, (H x).IsPositive)
    (hM : ∀ x ∈ s, ∀ v, ⟪H x v, v⟫_ℝ ≤ M * ‖v‖ ^ 2) : LipschitzOnWith M.toNNReal g s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
  have hc := hs.norm_sub_sq_le_mul_inner_sub_of_hasFDerivAt hH hpos hM hx hy
  obtain ⟨z, hz, hp⟩ := exists_inner_sub_eq hs hH hx hy (x - y)
  have hp0 : 0 ≤ ⟪g x - g y, x - y⟫_ℝ := hp ▸ (hpos z hz).inner_nonneg_left _
  have hcs := real_inner_le_norm (g x - g y) (x - y)
  have hsq : ‖g x - g y‖ * ‖g x - g y‖ ≤ ‖g x - g y‖ * (max M 0 * ‖x - y‖) := by
    nlinarith [le_max_left M 0, le_max_right M 0]
  rcases (norm_nonneg (g x - g y)).eq_or_lt with h | h
  · rw [← h]
    positivity
  · exact le_of_mul_le_mul_left hsq h

end Convex
