/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj

/-!
# Metric estimates for accretive and Lipschitz complex curves

This file provides elementary metric estimates for curves `z : ℝ → ℂ`:

* `TauCeti.mul_dist_le_norm_sub_of_accretive`: an accretive curve `z` satisfies the lower
  bilipschitz bound `δ * dist x y ≤ ‖z x - z y‖`.
* `LipschitzWith.add_I_mul`: the graph `t ↦ t + I * h t` of an `L`-Lipschitz function
  `h : ℝ → ℝ` is Lipschitz with constant `√(1 + L²)`.
* `LipschitzWith.sub_div_sub_mem_ofReal_image_Icc`: the difference quotients of an `L`-Lipschitz
  `h : ℝ → ℝ` lie in `[-L, L]`, as complex numbers.
* `LipschitzWith.exists_infDist_mul_sub_le_re`: for an `L`-Lipschitz `h : ℝ → ℝ`, a rotation of
  `s ↦ ζ * s - h s` satisfies the accretivity inequality with constant the distance from `ζ` to
  `[-L, L]`.
-/

public section

open Complex Metric Set
open scoped ComplexConjugate NNReal

namespace TauCeti

/-- Accretivity `δ * (y - x) ≤ (z y - z x).re` for `x ≤ y` implies `δ * dist x y ≤ ‖z x - z y‖`. -/
theorem mul_dist_le_norm_sub_of_accretive {z : ℝ → ℂ} {δ : ℝ}
    (hz : ∀ ⦃x y : ℝ⦄, x ≤ y → δ * (y - x) ≤ (z y - z x).re) (x y : ℝ) :
    δ * dist x y ≤ ‖z x - z y‖ := by
  rw [Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy), norm_sub_rev]
    exact (hz hxy).trans (Complex.re_le_norm _)
  · rw [abs_of_nonneg (sub_nonneg.2 hyx)]
    exact (hz hyx).trans (Complex.re_le_norm _)

/-- For an `L`-Lipschitz `h : ℝ → ℝ`, the Lipschitz graph `t ↦ t + I * h t` is Lipschitz
with constant `√(1 + L²)`. -/
theorem _root_.LipschitzWith.add_I_mul {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    LipschitzWith (NNReal.sqrt (1 + L ^ 2))
      (fun t : ℝ ↦ (t : ℂ) + Complex.I * (h t : ℂ)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Complex.dist_eq_re_im]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_mul_re, Complex.I_mul_im, neg_zero, add_zero, zero_add]
  have hsq : (h x - h y) ^ 2 ≤ (L : ℝ) ^ 2 * (x - y) ^ 2 := by
    simpa only [sq_abs, mul_pow, Real.dist_eq] using
      pow_le_pow_left₀ dist_nonneg (hh.dist_le_mul x y) 2
  calc √((x - y) ^ 2 + (h x - h y) ^ 2)
      ≤ √((1 + (L : ℝ) ^ 2) * (x - y) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = √(1 + (L : ℝ) ^ 2) * |x - y| := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
    _ = (NNReal.sqrt (1 + L ^ 2) : ℝ) * dist x y := by
        simp [Real.dist_eq]

/-- The difference quotients of an `L`-Lipschitz `h : ℝ → ℝ` lie in the segment `[-L, L]` of `ℂ`.
For `x = y` the quotient is `0`. -/
theorem _root_.LipschitzWith.sub_div_sub_mem_ofReal_image_Icc {h : ℝ → ℝ} {L : ℝ≥0}
    (hh : LipschitzWith L h) (x y : ℝ) :
    ((h x : ℂ) - h y) / (x - y) ∈ ofReal '' Icc (-(L : ℝ)) L :=
  ⟨(h x - h y) / (x - y), abs_le.1 (by
    simpa only [Real.dist_eq, abs_div] using
      div_le_of_le_mul₀ dist_nonneg L.coe_nonneg (hh.dist_le_mul x y)), by simp⟩

/-- For an `L`-Lipschitz `h : ℝ → ℝ` and `ζ : ℂ`, there is a rotation `u` of the plane for which the
curve `s ↦ u * (ζ * s - h s)` satisfies the accretivity inequality with constant the distance from
`ζ` to `[-L, L]`. This constant is positive exactly when `ζ` is not in `[-L, L]`. -/
theorem _root_.LipschitzWith.exists_infDist_mul_sub_le_re {h : ℝ → ℝ} {L : ℝ≥0}
    (hh : LipschitzWith L h) (ζ : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ ⦃x y : ℝ⦄, x ≤ y →
      infDist ζ (ofReal '' Icc (-(L : ℝ)) L) * (y - x) ≤
        (u * (ζ * y - h y) - u * (ζ * x - h x)).re := by
  have hK : Convex ℝ (ofReal '' Icc (-(L : ℝ)) L) := by
    simpa using (convex_Icc (-(L : ℝ)) L).linear_image ofRealCLM.toLinearMap
  obtain ⟨k, hk, hmin⟩ : ∃ k ∈ ofReal '' Icc (-(L : ℝ)) L,
      infDist ζ (ofReal '' Icc (-(L : ℝ)) L) = ‖ζ - k‖ := by
    simpa only [dist_eq_norm] using (isCompact_Icc.image continuous_ofReal).exists_infDist_eq_dist
      ((nonempty_Icc.2 (neg_le_self L.coe_nonneg)).image ofReal) ζ
  have hvar := inner_sub_sub_nonpos_of_norm_sub_eq_infDist hK hk hmin.symm
  rw [hmin]
  rcases eq_or_ne ζ k with hζ | hζ
  · obtain ⟨r, -, rfl⟩ := hk
    exact ⟨I, norm_I, fun x y _ ↦ by simp [hζ]⟩
  have hd : 0 < ‖ζ - k‖ := norm_pos_iff.2 (sub_ne_zero.2 hζ)
  have hd' : (‖ζ - k‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hd.ne'
  refine ⟨conj (ζ - k) / ‖ζ - k‖, by simp [-map_sub, hd.ne'], fun x y hxy ↦ ?_⟩
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  have hxy' : (y : ℂ) - x ≠ 0 := sub_ne_zero.2 (ofReal_injective.ne hxy.ne')
  have hq := hvar _ (hh.sub_div_sub_mem_ofReal_image_Icc y x)
  rw [Complex.inner] at hq
  have hself : ((ζ - k) * conj (ζ - k)).re = ‖ζ - k‖ ^ 2 := by
    rw [mul_conj', ← ofReal_pow, ofReal_re]
  have hsplit (v : ℂ) : v / ‖ζ - k‖ * (ζ * y - h y) - v / ‖ζ - k‖ * (ζ * x - h x) =
      ((y - x) / ‖ζ - k‖ : ℝ) * ((ζ - k) * v - ((h y - h x) / (y - x) - k) * v) := by
    push_cast
    field_simp
    ring
  rw [hsplit, re_ofReal_mul, sub_re, hself]
  calc ‖ζ - k‖ * (y - x) = (y - x) / ‖ζ - k‖ * ‖ζ - k‖ ^ 2 := by field_simp
    _ ≤ _ := by gcongr; linarith

end TauCeti
