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
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.MeanValue.InnerProduct
import TauCeti.Analysis.InnerProductSpace.Lipschitz
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Normed.Module.Dual.Basic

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

For every real `h`, cocoercivity places `(g x - m • x) - (g y - m • y)` in the ball of radius
`|L - m| / 2 * ‖x - y‖` about `(L - m) / 2 • (x - y)`, so the gradient step is
`max |1 - h * m| |1 - h * L|`-Lipschitz (`StrongConvexOn.norm_sub_smul_sub_le_max`). For
`0 < m ≤ L` this is a contraction for every `0 < h` with `h * L < 2`.

A map `g` whose derivative within a convex set `s` at every point of `s` is a positive operator
with quadratic form at most `M * ‖v‖ ^ 2` is cocoercive on `s` with constant `M`
(`Convex.norm_sub_sq_le_mul_inner_sub_of_hasFDerivWithinAt`), hence `M`-Lipschitz there
(`Convex.lipschitzOnWith_of_hasFDerivWithinAt_of_isPositive`). The set need not be open, and only
the derivative within `s` at points of `s` enters. For the gradient of a function whose Hessian is
bounded above on a convex sublevel set, these are the curvature bound (6.44) and the Lipschitz
bound used in Nocedal and Wright's global convergence proof for BFGS.

"`U` has gradient `g`" is stated as `HasFDerivAt U (innerSL ℝ (g x)) x` for every `x`, which needs
no completeness of the space.

## Main results

* `TauCeti.le_add_inner_add_of_lipschitzWith`: the descent lemma for an `L`-Lipschitz gradient.
* `TauCeti.norm_sub_sq_le_mul_inner_sub`: cocoercivity from the two-sided first-order bounds.
* `StrongConvexOn.norm_sub_sq_le_mul_inner_sub`: cocoercivity of `g - m • id` with constant
  `L - m` for an `m`-strongly convex function with `L`-Lipschitz gradient `g`.
* `StrongConvexOn.norm_sub_smul_sub_le_max`: for every real `h`, the gradient step with step `h`
  is `max |1 - h * m| |1 - h * L|`-Lipschitz.
* `StrongConvexOn.norm_sub_smul_sub_le`: the gradient step with step `h` is `(1 - h * m)`-Lipschitz
  when `0 ≤ h` and `h * (m + L) ≤ 2`, a contraction when moreover `0 < h * m`.
* `StrongConvexOn.lipschitzWith_sub_smul`: the same statement as a Lipschitz bound.
* `Convex.norm_sub_sq_le_mul_inner_sub_of_hasFDerivWithinAt`: cocoercivity on a convex set from a
  positive derivative bounded above.
* `Convex.lipschitzOnWith_of_hasFDerivWithinAt_of_isPositive`: the same hypotheses give a Lipschitz
  bound.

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

/-- **Lipschitz bound for the gradient step, every step size.** If `U` is `m`-strongly convex with
`L`-Lipschitz gradient `g`, then for every real `h`,
`‖(x - h • g x) - (y - h • g y)‖ ≤ max |1 - h * m| |1 - h * L| * ‖x - y‖`.
The constant is below `1` when `0 < m ≤ L`, `0 < h` and `h * L < 2`. -/
theorem norm_sub_smul_sub_le_max (hU : StrongConvexOn univ m U)
    (hUg : ∀ x, HasFDerivAt U (innerSL ℝ (g x)) x) (hg : LipschitzWith L g) (h : ℝ) (x y : E) :
    ‖(x - h • g x) - (y - h • g y)‖ ≤ max |1 - h * m| |1 - h * L| * ‖x - y‖ := by
  have hco := hU.norm_sub_sq_le_mul_inner_sub hUg hg x y
  set s : ℝ := (L - m) / 2 with hs
  set w := (g x - m • x) - (g y - m • y)
  -- Cocoercivity of `g - m • id` puts `w` in the closed ball of radius `|s| * ‖x - y‖` about
  -- `s • (x - y)`.
  have hball : ‖w - s • (x - y)‖ ≤ |s| * ‖x - y‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have hLm : (L - m : ℝ) = 2 * s := by rw [hs]; ring
    rw [hLm] at hco
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
      sq_abs]
    linarith
  -- The step is `(1 - h * (m + L) / 2) • (x - y) - h • (w - s • (x - y))`, and
  -- `|a| + |b| = max |a + b| |a - b|` for `a = 1 - h * (m + L) / 2` and `b = h * s`.
  have hstep : (x - h • g x) - (y - h • g y) =
      (1 - h * (m + L) / 2) • (x - y) - h • (w - s • (x - y)) := by
    simp only [w, s]
    module
  have hmax : |1 - h * (m + L) / 2| + |h * s| ≤ max |1 - h * m| |1 - h * L| := by
    have h₁ : 1 - h * m = (1 - h * (m + L) / 2) + h * s := by ring
    have h₂ : 1 - h * L = (1 - h * (m + L) / 2) - h * s := by ring
    rw [h₁, h₂]
    generalize 1 - h * (m + L) / 2 = a
    generalize h * s = b
    rcases abs_cases a with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rcases abs_cases b with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
      rw [ha, hb] <;>
      first
      | exact le_max_of_le_left (by linarith [le_abs_self (a + b), neg_le_abs (a + b)])
      | exact le_max_of_le_right (by linarith [le_abs_self (a - b), neg_le_abs (a - b)])
  rw [hstep]
  calc ‖(1 - h * (m + L) / 2) • (x - y) - h • (w - s • (x - y))‖
      ≤ |1 - h * (m + L) / 2| * ‖x - y‖ + |h| * (|s| * ‖x - y‖) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
    _ = (|1 - h * (m + L) / 2| + |h * s|) * ‖x - y‖ := by rw [abs_mul]; ring
    _ ≤ max |1 - h * m| |1 - h * L| * ‖x - y‖ := by gcongr

/-- **Lipschitz bound for the gradient step.** If `U` is `m`-strongly convex with `L`-Lipschitz
gradient `g`, `0 ≤ h` and `h * (m + L) ≤ 2`, then
`‖(x - h • g x) - (y - h • g y)‖ ≤ (1 - h * m) * ‖x - y‖`. This is a contraction when
`0 < h * m`. -/
theorem norm_sub_smul_sub_le (hU : StrongConvexOn univ m U)
    (hUg : ∀ x, HasFDerivAt U (innerSL ℝ (g x)) x) (hg : LipschitzWith L g) (hh : 0 ≤ h)
    (hhmL : h * (m + L) ≤ 2) (x y : E) :
    ‖(x - h • g x) - (y - h • g y)‖ ≤ (1 - h * m) * ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  -- For `x ≠ y`, strong monotonicity and the Lipschitz bound give `m ≤ L`, and then the constant
  -- of `StrongConvexOn.norm_sub_smul_sub_le_max` is `1 - h * m`.
  have hmono := hU.le_sub_apply_of_hasFDerivWithinAt (mem_univ x) (mem_univ y)
    (hUg x).hasFDerivWithinAt (hUg y).hasFDerivWithinAt
  rw [← map_sub] at hmono
  have hmL : m ≤ L := by
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 (sub_ne_zero.2 hxy))
    calc m * ‖x - y‖ ≤ ‖innerSL ℝ (g x - g y)‖ :=
          ContinuousLinearMap.mul_norm_le_norm_of_mul_sq_le hmono
      _ ≤ L * ‖x - y‖ := by rw [innerSL_apply_norm]; exact hg.norm_sub_le x y
  have hq : max |1 - h * m| |1 - h * L| = 1 - h * m := by
    have hhm : h * m ≤ h * L := mul_le_mul_of_nonneg_left hmL hh
    rw [abs_of_nonneg (by nlinarith), max_eq_left (abs_le.2 ⟨by linarith, by linarith⟩)]
  exact hq ▸ hU.norm_sub_smul_sub_le_max hUg hg h x y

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

/-- **Cocoercivity from a Hessian bound.** Let `g : E → E` have derivative `H x` within a convex
set `s` at every point `x ∈ s`, each `H x` a positive operator with `⟪H x v, v⟫ ≤ M * ‖v‖ ^ 2`.
Then `g` is cocoercive on `s` with constant `M`: `‖g x - g y‖ ^ 2 ≤ M * ⟪g x - g y, x - y⟫` for
`x, y ∈ s`. For a gradient `g = ∇ f` with Hessian `H` this is Nocedal–Wright (6.44). -/
theorem norm_sub_sq_le_mul_inner_sub_of_hasFDerivWithinAt (hs : Convex ℝ s)
    (hH : ∀ x ∈ s, HasFDerivWithinAt g (H x) s x) (hpos : ∀ x ∈ s, (H x).IsPositive)
    (hM : ∀ x ∈ s, ∀ v, ⟪H x v, v⟫_ℝ ≤ M * ‖v‖ ^ 2) (hx : x ∈ s) (hy : y ∈ s) :
    ‖g x - g y‖ ^ 2 ≤ M * ⟪g x - g y, x - y⟫_ℝ := by
  -- `⟪g x - g y, x - y⟫` is a value of the quadratic form of some `H z`.
  obtain ⟨z, hz, hp⟩ := hs.exists_inner_sub_eq hH hx hy (x - y)
  have hz := hs.segment_subset hy hx hz
  have hp0 : 0 ≤ ⟪g x - g y, x - y⟫_ℝ := hp ▸ (hpos z hz).inner_nonneg_left _
  have hpM : ⟪g x - g y, x - y⟫_ℝ ≤ M * ‖x - y‖ ^ 2 := hp ▸ hM z hz _
  -- For every `t`, the off-diagonal bound for the positive operator `H z` at `g x - g y` and
  -- `t • (x - y)`, for a suitable `z`, gives a quadratic inequality in `t`.
  have key (t : ℝ) : 2 * t * ‖g x - g y‖ ^ 2 - t ^ 2 * ⟪g x - g y, x - y⟫_ℝ ≤
      M * ‖g x - g y‖ ^ 2 := by
    obtain ⟨z, hz, h⟩ :=
      hs.exists_inner_sub_eq hH hx hy ((2 * t) • (g x - g y) - t ^ 2 • (x - y))
    have hz := hs.segment_subset hy hx hz
    generalize g x - g y = d at h ⊢
    generalize x - y = u at h ⊢
    have h0 := (hpos z hz).toLinearMap.two_mul_re_inner_le d (t • u)
    have h1 := hM z hz d
    simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    simp only [RCLike.re_to_real, ContinuousLinearMap.coe_coe, map_smul, real_inner_smul_left,
      real_inner_smul_right] at h0
    rw [real_inner_comm (H z d), real_inner_comm (H z u) d, real_inner_comm (H z u) u] at h0
    linarith
  rcases lt_or_ge 0 M with hM0 | hM0
  · -- For `M > 0` the choice `t = M` gives the claim.
    nlinarith [key M]
  · -- For `M ≤ 0`, `⟪g x - g y, x - y⟫ = 0`, and the inequality at `t = 1` forces `g x = g y`.
    have hp00 : ⟪g x - g y, x - y⟫_ℝ = 0 :=
      le_antisymm (hpM.trans (mul_nonpos_of_nonpos_of_nonneg hM0 (sq_nonneg _))) hp0
    rw [hp00, mul_zero]
    nlinarith [key 1, mul_nonpos_of_nonpos_of_nonneg hM0 (sq_nonneg ‖g x - g y‖)]

/-- **A Hessian bound gives a Lipschitz map.** Under the hypotheses of
`Convex.norm_sub_sq_le_mul_inner_sub_of_hasFDerivWithinAt`, `g` is `M`-Lipschitz on `s` (and
constant on `s` when `M ≤ 0`). -/
theorem lipschitzOnWith_of_hasFDerivWithinAt_of_isPositive (hs : Convex ℝ s)
    (hH : ∀ x ∈ s, HasFDerivWithinAt g (H x) s x) (hpos : ∀ x ∈ s, (H x).IsPositive)
    (hM : ∀ x ∈ s, ∀ v, ⟪H x v, v⟫_ℝ ≤ M * ‖v‖ ^ 2) : LipschitzOnWith M.toNNReal g s := by
  -- Cocoercivity with the nonnegative constant `max M 0 = M.toNNReal` gives the Lipschitz bound.
  refine TauCeti.lipschitzOnWith_of_norm_sub_sq_le_mul_inner_sub fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal']
  exact hs.norm_sub_sq_le_mul_inner_sub_of_hasFDerivWithinAt hH hpos
    (fun z hz v ↦ (hM z hz v).trans
      (mul_le_mul_of_nonneg_right (le_max_left M 0) (sq_nonneg _))) hx hy

end Convex
