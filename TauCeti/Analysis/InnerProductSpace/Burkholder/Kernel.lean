/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module

/-!
# Osękowski's radial kernels

The two piecewise quadratic kernels `osekKernel` admit supporting affine bounds along
increments `(v, w)` with `‖w‖ ≤ ‖v‖`. The variables may belong to different real inner product
spaces; completeness and finite dimension are unnecessary. The explicit `osekSlope` chooses
a support also at zero radii and on the interface `‖x‖ + ‖y‖ = 1`.

These pointwise bounds are the geometric input to Burkholder's method for differentially
subordinate Hilbert-valued martingales. Integrating rescaled kernels produces the radial
Burkholder function. Here we prove the support bounds and concavity on subordinate lines,
before taking any such integrals.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, Propositions 4.5.19–4.5.22.
* A. Osękowski, *Sharp Martingale and Semimartingale Inequalities*, Birkhäuser, 2012.
-/

public section

namespace TauCeti

open scoped RealInnerProductSpace

/-- Osękowski's radial kernel, with the first branch used below exponent two and the second
at and above two. Its intended arguments are nonnegative radii. -/
noncomputable def osekKernel (p x y : ℝ) : ℝ :=
  if p < 2 then (if x + y < 1 then y ^ 2 - x ^ 2 else 1 - 2 * x)
  else if x + y ≤ 1 then 0 else (y - 1) ^ 2 - x ^ 2

/-- The piecewise formula for the radial kernel. -/
theorem osekKernel_def (p x y : ℝ) :
    osekKernel p x y =
      if p < 2 then (if x + y < 1 then y ^ 2 - x ^ 2 else 1 - 2 * x)
      else if x + y ≤ 1 then 0 else (y - 1) ^ 2 - x ^ 2 := (rfl)

/-- Both kernels vanish at the origin. -/
@[simp]
theorem osekKernel_zero_zero (p : ℝ) : osekKernel p 0 0 = 0 := by
  simp [osekKernel_def]

/-- A kernel is nonpositive when its second radius is bounded by the first. -/
theorem osekKernel_nonpos (p : ℝ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    osekKernel p x y ≤ 0 := by
  rw [osekKernel_def]
  split_ifs <;> nlinarith

/-- At fixed sum of nonnegative radii, the absolute kernel is bounded by its negative
value on the first coordinate axis. This controls the absolute integral of rescaled kernels. -/
theorem abs_osekKernel_le_neg_osekKernel_add (p : ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |osekKernel p x y| ≤ -osekKernel p (x + y) 0 := by
  simp only [osekKernel_def, add_zero, zero_pow (by decide : 2 ≠ 0)]
  split_ifs with hp h h
  · exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp
  · exact abs_le.mpr ⟨by nlinarith [mul_nonneg (by linarith : 0 ≤ x + y - 1) hy],
      by nlinarith [mul_nonneg (by linarith : 0 ≤ x + y - 1) hx]⟩

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- A pair of supporting vectors for the radial kernel. Division by a zero radius gives
zero, providing a valid support even where the radial function is not differentiable. -/
noncomputable def osekSlope (p : ℝ) (x : H) (y : K) : H × K :=
  if p < 2 then
    if ‖x‖ + ‖y‖ < 1 then ((-2 : ℝ) • x, (2 : ℝ) • y)
    else ((-2 / ‖x‖ : ℝ) • x, 0)
  else if ‖x‖ + ‖y‖ ≤ 1 then (0, 0)
    else ((-2 : ℝ) • x, (2 - 2 / ‖y‖ : ℝ) • y)

/-- The piecewise formula for the supporting vectors. -/
theorem osekSlope_def (p : ℝ) (x : H) (y : K) :
    osekSlope p x y =
      if p < 2 then
        if ‖x‖ + ‖y‖ < 1 then ((-2 : ℝ) • x, (2 : ℝ) • y)
        else ((-2 / ‖x‖ : ℝ) • x, 0)
      else if ‖x‖ + ‖y‖ ≤ 1 then (0, 0)
        else ((-2 : ℝ) • x, (2 - 2 / ‖y‖ : ℝ) • y) := (rfl)

private theorem lowerKernel_le_linear {a b : ℝ} (hb : 0 ≤ b) :
    (if a + b < 1 then b ^ 2 - a ^ 2 else 1 - 2 * a) ≤ 1 - 2 * a := by
  split_ifs <;> nlinarith

private theorem lowerKernel_support_inside (x v : H) (y w : K) (hw : ‖w‖ ≤ ‖v‖)
    (hxy : ‖x‖ + ‖y‖ < 1) :
    (if ‖x + v‖ + ‖y + w‖ < 1 then ‖y + w‖ ^ 2 - ‖x + v‖ ^ 2
      else 1 - 2 * ‖x + v‖) ≤
      ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, v⟫ + 2 * ⟪y, w⟫ := by
  have hsq : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 hw
  have hxv := norm_add_sq_real x v
  have hyw := norm_add_sq_real y w
  split_ifs with h
  · nlinarith
  · by_cases hx : ‖x + v‖ ≤ 1
    -- Below radius one the exterior linear branch lies below the quadratic expression.
    · nlinarith [sq_nonneg (‖y + w‖ - (1 - ‖x + v‖))]
    -- Beyond radius one, the triangle inequality gives
    -- ‖v‖ - ‖y‖ ≥ ‖x + v‖ - 1 ≥ 0; Cauchy–Schwarz controls the remaining inner product.
    · have htri := norm_add_le x v
      have hinner : - (‖y‖ * ‖v‖) ≤ ⟪y, w⟫ := by
        have := neg_le_of_abs_le (abs_real_inner_le_norm y w)
        have := mul_le_mul_of_nonneg_left hw (norm_nonneg y)
        linarith
      have hV : 0 ≤ ‖v‖ - ‖y‖ - (‖x + v‖ - 1) := by linarith
      have hA : 0 ≤ ‖x + v‖ - 1 := by linarith
      nlinarith [mul_nonneg hV hA, sq_nonneg (‖v‖ - ‖y‖ - (‖x + v‖ - 1))]

omit [InnerProductSpace ℝ K] in
private theorem lowerKernel_support_outside (x v : H) (y w : K) :
    (if ‖x + v‖ + ‖y + w‖ < 1 then ‖y + w‖ ^ 2 - ‖x + v‖ ^ 2
      else 1 - 2 * ‖x + v‖) ≤
      1 - 2 * ‖x‖ + (-2 / ‖x‖) * ⟪x, v⟫ := by
  refine (lowerKernel_le_linear (norm_nonneg _)).trans ?_
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hinner := real_inner_le_norm x (x + v)
    rw [inner_add_right, real_inner_self_eq_norm_sq] at hinner
    have hdiv : ⟪x, v⟫ / ‖x‖ ≤ ‖x + v‖ - ‖x‖ :=
      (div_le_iff₀ hpos).2 (by nlinarith)
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith

omit [InnerProductSpace ℝ H] [InnerProductSpace ℝ K] in
private theorem upperKernel_support_inside (x v : H) (y w : K) (hw : ‖w‖ ≤ ‖v‖)
    (hxy : ‖x‖ + ‖y‖ ≤ 1) :
    (if ‖x + v‖ + ‖y + w‖ ≤ 1 then (0 : ℝ)
      else (‖y + w‖ - 1) ^ 2 - ‖x + v‖ ^ 2) ≤ 0 := by
  split_ifs with h
  · exact le_rfl
  · have hyw := norm_add_le y w
    have hv : ‖v‖ ≤ ‖x + v‖ + ‖x‖ := by
      simpa using norm_sub_le (x + v) x
    nlinarith [mul_nonneg (by linarith : 0 ≤ ‖x + v‖ - (‖y + w‖ - 1))
      (by linarith : 0 ≤ ‖x + v‖ + (‖y + w‖ - 1))]

private theorem upperKernel_le_quadratic {a b : ℝ} (ha : 0 ≤ a) :
    (if a + b ≤ 1 then (0 : ℝ) else (b - 1) ^ 2 - a ^ 2) ≤ (b - 1) ^ 2 - a ^ 2 := by
  split_ifs <;> nlinarith

private theorem upperKernel_support_outside (x v : H) (y w : K) (hw : ‖w‖ ≤ ‖v‖) :
    (if ‖x + v‖ + ‖y + w‖ ≤ 1 then (0 : ℝ)
      else (‖y + w‖ - 1) ^ 2 - ‖x + v‖ ^ 2) ≤
      (‖y‖ - 1) ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, v⟫ +
        (2 - 2 / ‖y‖) * ⟪y, w⟫ := by
  refine (upperKernel_le_quadratic (norm_nonneg _)).trans ?_
  have hsq : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 hw
  have hxv := norm_add_sq_real x v
  have hyw := norm_add_sq_real y w
  by_cases hy : y = 0
  · simp only [hy, zero_add, norm_zero, inner_zero_left, mul_zero] at *
    nlinarith [norm_nonneg w]
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hinner := real_inner_le_norm y (y + w)
    rw [inner_add_right, real_inner_self_eq_norm_sq] at hinner
    have hdiv : ⟪y, w⟫ / ‖y‖ ≤ ‖y + w‖ - ‖y‖ :=
      (div_le_iff₀ hpos).2 (by nlinarith)
    rw [sub_mul, div_mul_eq_mul_div, mul_div_assoc]
    nlinarith

/-- The radial kernel has a supporting affine upper bound for every subordinate increment.
This includes both interfaces and zero radii, and the two spaces need not coincide. The
exponent merely selects a kernel, so no restriction on `p` is necessary. -/
theorem osekKernel_add_le (p : ℝ) (x v : H) (y w : K) (hw : ‖w‖ ≤ ‖v‖) :
    osekKernel p ‖x + v‖ ‖y + w‖ ≤ osekKernel p ‖x‖ ‖y‖ +
      ⟪(osekSlope p x y).1, v⟫ + ⟪(osekSlope p x y).2, w⟫ := by
  rcases lt_or_ge p 2 with hp | hp
  · by_cases hxy : ‖x‖ + ‖y‖ < 1
    · simpa only [osekKernel_def, osekSlope_def, ite_eq_left hp, ite_eq_left hxy,
        real_inner_smul_left, Prod.fst, Prod.snd, neg_mul, sub_eq_add_neg] using
        lowerKernel_support_inside x v y w hw hxy
    · simpa only [osekKernel_def, osekSlope_def, ite_eq_left hp, ite_eq_right hxy,
        real_inner_smul_left, Prod.fst, Prod.snd, inner_zero_left, add_zero] using
        lowerKernel_support_outside x v y w
  · by_cases hxy : ‖x‖ + ‖y‖ ≤ 1
    · simpa only [osekKernel_def, osekSlope_def, ite_eq_right (not_lt.mpr hp), ite_eq_left hxy,
        Prod.fst, Prod.snd, inner_zero_left, add_zero] using
        upperKernel_support_inside x v y w hw hxy
    · simpa only [osekKernel_def, osekSlope_def, ite_eq_right (not_lt.mpr hp), ite_eq_right hxy,
        real_inner_smul_left, Prod.fst, Prod.snd, neg_mul, sub_eq_add_neg] using
        upperKernel_support_outside x v y w hw

/-- A radial kernel is concave on every line with a subordinate second direction. -/
theorem concaveOn_osekKernel_norm_add_smul (p : ℝ) (x v : H) (y w : K)
    (hw : ‖w‖ ≤ ‖v‖) :
    ConcaveOn ℝ Set.univ (fun t : ℝ ↦ osekKernel p ‖x + t • v‖ ‖y + t • w‖) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb hab
  simp only [smul_eq_mul]
  let c := a * s + b * t
  let X := x + c • v
  let Y := y + c • w
  let L := ⟪(osekSlope p X Y).1, v⟫ + ⟪(osekSlope p X Y).2, w⟫
  have h (r : ℝ) : osekKernel p ‖x + r • v‖ ‖y + r • w‖ ≤
      osekKernel p ‖X‖ ‖Y‖ + (r - c) * L := by
    have hnorm : ‖(r - c) • w‖ ≤ ‖(r - c) • v‖ := by
      simpa only [norm_smul] using mul_le_mul_of_nonneg_left hw (norm_nonneg (r - c))
    have hs := osekKernel_add_le p X ((r - c) • v) Y ((r - c) • w) hnorm
    have hx : X + (r - c) • v = x + r • v := by dsimp [X]; module
    have hy : Y + (r - c) • w = y + r • w := by dsimp [Y]; module
    rw [hx, hy, real_inner_smul_right, real_inner_smul_right] at hs
    dsimp [L]
    linarith
  have hs := mul_le_mul_of_nonneg_left (h s) ha
  have ht := mul_le_mul_of_nonneg_left (h t) hb
  have hcancel : a * (s - c) + b * (t - c) = 0 := by
    dsimp [c]
    linear_combination -(a * s + b * t) * hab
  have htotal : a * (osekKernel p ‖X‖ ‖Y‖ + (s - c) * L) +
      b * (osekKernel p ‖X‖ ‖Y‖ + (t - c) * L) = osekKernel p ‖X‖ ‖Y‖ := by
    linear_combination hab * osekKernel p ‖X‖ ‖Y‖ + hcancel * L
  exact (add_le_add hs ht).trans_eq htotal

end TauCeti
