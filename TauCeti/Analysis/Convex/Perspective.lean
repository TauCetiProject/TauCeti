/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Monotonicity and convexity of a convex perspective

For a convex function vanishing at zero, the perspective `s ↦ s * Φ (P / s)` is
nonincreasing on the positive half-line when `P ≥ 0`. This scalar comparison allows an
upper bound on a reciprocal-gradient integral to be substituted into a level-set Jensen
inequality.

If `Φ` is moreover nondecreasing, the perspective can be composed with a nonnegative convex
function `f` in the numerator and a positive concave function `g` in the denominator:
`x ↦ g x * Φ (f x / g x)` is convex. For the powers `Φ t = t ^ p`, `1 ≤ p`, this is the convexity
of `x ↦ f x ^ p * g x ^ (1 - p)`.

For a convex function `L` on a real vector space, the action `s L (s⁻¹ v)` of crossing a
displacement `v` in time `s` is subadditive along a constant velocity.

## Main statements

* `ConvexOn.antitoneOn_mul_map_div`: monotonicity of the perspective in its denominator.
* `ConvexOn.mul_map_div`: convexity of `x ↦ g x * Φ (f x / g x)` for `f ≥ 0` convex, `g > 0`
  concave and `Φ` convex and nondecreasing on `[0, ∞)` with `Φ 0 = 0`.
* `ConvexOn.rpow_mul_rpow_one_sub`: convexity of `x ↦ f x ^ p * g x ^ (1 - p)` for `f ≥ 0` convex,
  `g > 0` concave and `1 ≤ p`.
* `ConvexOn.add_mul_inv_smul_add_smul_le`: subadditivity of the action along a constant velocity.

## References

* G. Bianchi, R. J. Gardner, P. Gronchi, M. Kiderlen,
  *The Pólya–Szegő inequality for smoothing rearrangements*, Theorem 5.8.
-/

public section

open Set

namespace ConvexOn

/-- The perspective of a convex function vanishing at zero is nonincreasing in its
positive denominator, for a fixed nonnegative numerator. No monotonicity of `Φ` is needed. -/
theorem antitoneOn_mul_map_div {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Ici 0) Φ)
    (hΦ0 : Φ 0 = 0) {P : ℝ} (hP : 0 ≤ P) :
    AntitoneOn (fun s : ℝ ↦ s * Φ (P / s)) (Ioi 0) := by
  intro s hs t ht hst
  have hzero : (0 : ℝ) ∈ Ici 0 := le_rfl
  have hdiv : P / s ∈ Ici 0 := div_nonneg hP hs.le
  have hcoeff : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one₀ ht).mpr hst)
  have h := hΦ.2 hzero hdiv hcoeff
    (div_nonneg hs.le ht.le) (sub_add_cancel 1 (s / t))
  simp only [smul_eq_mul, mul_zero, zero_add, hΦ0] at h
  have heq : s / t * (P / s) = P / t := by field_simp [ne_of_gt hs]
  rw [heq] at h
  calc
    t * Φ (P / t) ≤ t * (s / t * Φ (P / s)) := mul_le_mul_of_nonneg_left h ht.le
    _ = s * Φ (P / s) := by field_simp [ne_of_gt ht]

/-- **Convexity of a perspective of two functions.** Let `Φ` be convex and nondecreasing on `[0, ∞)`
with `Φ 0 = 0`, let `f` be convex and nonnegative on `s`, and let `g` be concave and positive on
`s`. Then `x ↦ g x * Φ (f x / g x)` is convex on `s`. -/
theorem mul_map_div {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} {Φ : ℝ → ℝ}
    {f g : E → ℝ} (hΦ : ConvexOn ℝ (Ici 0) Φ) (hΦm : MonotoneOn Φ (Ici 0)) (hΦ0 : Φ 0 = 0)
    (hf : ConvexOn ℝ s f) (hf0 : ∀ x ∈ s, 0 ≤ f x) (hg : ConcaveOn ℝ s g)
    (hg0 : ∀ x ∈ s, 0 < g x) : ConvexOn ℝ s fun x => g x * Φ (f x / g x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ s := hf.1 hx hy ha hb hab
  set F := a * f x + b * f y
  set G := a * g x + b * g y
  have hF : f (a • x + b • y) ≤ F := hf.2 hx hy ha hb hab
  have hG : G ≤ g (a • x + b • y) := hg.2 hx hy ha hb hab
  have hF0 : 0 ≤ F := (hf0 _ hz).trans hF
  have hG0 : 0 < G := by
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa [G] using hg0 y hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (hg0 x hx)) (mul_nonneg hb (hg0 y hy).le)
  -- `F / G` is the convex combination of `f x / g x` and `f y / g y` with weights `a * g x / G`
  -- and `b * g y / G`.
  have hcomb : F / G = (a * g x / G) • (f x / g x) + (b * g y / G) • (f y / g y) := by
    have := (hg0 x hx).ne'
    have := (hg0 y hy).ne'
    simp only [smul_eq_mul, F]
    field_simp
  calc g (a • x + b • y) * Φ (f (a • x + b • y) / g (a • x + b • y))
      ≤ G * Φ (f (a • x + b • y) / G) :=
        hΦ.antitoneOn_mul_map_div hΦ0 (hf0 _ hz) hG0 (hg0 _ hz) hG
    _ ≤ G * Φ (F / G) := by
        gcongr
        exact hΦm (div_nonneg (hf0 _ hz) hG0.le) (div_nonneg hF0 hG0.le) (by gcongr)
    _ ≤ G * ((a * g x / G) • Φ (f x / g x) + (b * g y / G) • Φ (f y / g y)) := by
        rw [hcomb]
        gcongr
        refine hΦ.2 (div_nonneg (hf0 x hx) (hg0 x hx).le) (div_nonneg (hf0 y hy) (hg0 y hy).le)
          (div_nonneg (mul_nonneg ha (hg0 x hx).le) hG0.le)
          (div_nonneg (mul_nonneg hb (hg0 y hy).le) hG0.le) ?_
        rw [← add_div, div_self hG0.ne']
    _ = a • (g x * Φ (f x / g x)) + b • (g y * Φ (f y / g y)) := by
        simp only [smul_eq_mul]
        field_simp

/-- For `1 ≤ p`, `f` convex and nonnegative on `s`, and `g` concave and positive on `s`, the
function `x ↦ f x ^ p * g x ^ (1 - p)` is convex on `s`. This is the case `Φ t = t ^ p` of
`ConvexOn.mul_map_div`. -/
theorem rpow_mul_rpow_one_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    {f g : E → ℝ} (hf : ConvexOn ℝ s f) (hf0 : ∀ x ∈ s, 0 ≤ f x) (hg : ConcaveOn ℝ s g)
    (hg0 : ∀ x ∈ s, 0 < g x) {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ s fun x => f x ^ p * g x ^ (1 - p) := by
  refine ((convexOn_rpow hp).mul_map_div (fun x hx y _ hxy => Real.rpow_le_rpow hx hxy
    (by linarith)) (Real.zero_rpow (by linarith)) hf hf0 hg hg0).congr fun x hx => ?_
  dsimp only
  rw [Real.div_rpow (hf0 x hx) (hg0 x hx).le, Real.rpow_sub (hg0 x hx), Real.rpow_one]
  ring

/-- For a convex function `L`, the action `s L (s⁻¹ v)` of crossing a displacement `v` in time `s`
is subadditive along a constant velocity: crossing `v + h w` in time `t + h` costs at most crossing
`v` in time `t` and then moving at velocity `w` for time `h ≥ 0`. -/
theorem add_mul_inv_smul_add_smul_le {E : Type*} [AddCommGroup E] [Module ℝ E] {L : E → ℝ}
    (hLc : ConvexOn ℝ univ L) {t h : ℝ} (ht : 0 < t) (hh : 0 ≤ h) (v w : E) :
    (t + h) * L ((t + h)⁻¹ • (v + h • w)) ≤ t * L (t⁻¹ • v) + h * L w := by
  have hth : 0 < t + h := add_pos_of_pos_of_nonneg ht hh
  -- The velocity `(t + h)⁻¹ (v + h w)` is the convex combination of the velocity `t⁻¹ v`, with
  -- weight `t / (t + h)`, and of `w`.
  have hcomb : (t + h)⁻¹ • (v + h • w) = (t / (t + h)) • (t⁻¹ • v) + (h / (t + h)) • w := by
    match_scalars <;> field_simp
  have hconv := hLc.2 (mem_univ (t⁻¹ • v)) (mem_univ w) (div_nonneg ht.le hth.le)
    (div_nonneg hh hth.le) (by rw [← add_div, div_self hth.ne'])
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hconv
  exact (mul_le_mul_of_nonneg_left hconv hth.le).trans_eq (by field_simp)

end ConvexOn
