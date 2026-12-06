/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Curve.Rectangle
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Integrating along the boundary of a symmetric rectangle

An integrand real on the bottom edge and odd under conjugate reflection across the
vertical midline has boundary integral equal to twice the imaginary part of its upper-right
path integral, multiplied by `I`. The sides may degenerate or be oriented in either direction.

The proof adapts the edge reflection in [Axiom Math's contour fold][fold] from the completed
zeta function to arbitrary integrands on native rectangular contours.

[fold]: https://github.com/AxiomMath/ZetaZerosV2/blob/1d7edeb4e67096f9da1b37cd4b763e8b73886655/ZetaZeros/Landau/ContourFold.lean#L499-L625
-/

public section

open Complex ComplexConjugate MeasureTheory Set
open scoped Interval

namespace Complex

private theorem integral_starRingEnd (f : ℝ → ℂ) (a b : ℝ) :
    (∫ x in a..b, conj (f x)) = conj (∫ x in a..b, f x) := by
  simp only [intervalIntegral, map_sub, integral_conj]

private theorem mem_frontier_horizontal {a b T x : ℝ} (hx : x ∈ [[a, b]]) :
    (x + T * I : ℂ) ∈ frontier (Rectangle (a : ℂ) (b + T * I)) := by
  rw [frontier_rectangle]
  left
  simpa [mem_reProdIm] using hx

private theorem mem_frontier_bottom {a b T x : ℝ} (hx : x ∈ [[a, b]]) :
    (x : ℂ) ∈ frontier (Rectangle (a : ℂ) (b + T * I)) := by
  rw [frontier_rectangle]
  left
  simpa [mem_reProdIm] using hx

private theorem mem_frontier_right {a b T t : ℝ} (ht : t ∈ [[0, T]]) :
    (b + t * I : ℂ) ∈ frontier (Rectangle (a : ℂ) (b + T * I)) := by
  rw [frontier_rectangle]
  right
  simpa [mem_reProdIm] using ht

private theorem half_add_mem_uIcc (a b : ℝ) : (a + b) / 2 ∈ [[a, b]] := by
  rw [mem_uIcc]
  rcases le_total a b with hab | hba
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

private theorem integral_bottom_eq_zero {f : ℂ → ℂ} {a b : ℝ}
    (hreal : (∫ x in a..b, f (x : ℂ)).im = 0)
    (hreflect : ∀ x ∈ [[a, b]], f ((a + b - x : ℝ) : ℂ) = -conj (f (x : ℂ))) :
    (∫ x in a..b, f (x : ℂ)) = 0 := by
  have hchange := intervalIntegral.integral_comp_sub_left (a := a) (b := b)
    (fun x : ℝ ↦ f (x : ℂ)) (a + b)
  rw [show a + b - b = a by ring, show a + b - a = b by ring] at hchange
  have hanti : (∫ x in a..b, f ((a + b - x : ℝ) : ℂ)) = -conj (∫ x in a..b, f (x : ℂ)) := by
    rw [← integral_starRingEnd, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr hreflect
  rw [conj_eq_iff_im.mpr hreal] at hanti
  exact self_eq_neg.mp (hchange.symm.trans hanti)

private theorem integral_left_eq_neg_conj_right {f : ℂ → ℂ} {a b T : ℝ}
    (hreflect : ∀ y ∈ [[0, T]], f (a + y * I) = -conj (f (b + y * I))) :
    (∫ y in (0 : ℝ)..T, f (a + y * I)) = -conj (∫ y in (0 : ℝ)..T, f (b + y * I)) := by
  rw [← integral_starRingEnd, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr hreflect

private theorem integral_top_left_eq_neg_conj_right {f : ℂ → ℂ} {a b T : ℝ}
    (hreflect : ∀ x ∈ [[(a + b) / 2, b]],
      f ((a + b - x : ℝ) + T * I) = -conj (f (x + T * I))) :
    (∫ x in a..((a + b) / 2), f (x + T * I)) =
      -conj (∫ x in ((a + b) / 2)..b, f (x + T * I)) := by
  have hchange := intervalIntegral.integral_comp_sub_left (a := (a + b) / 2) (b := b)
    (fun x : ℝ ↦ f (x + T * I)) (a + b)
  rw [show a + b - b = a by ring, show a + b - (a + b) / 2 = (a + b) / 2 by ring] at hchange
  rw [← hchange, ← integral_starRingEnd, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr hreflect

private theorem reflect_ofReal_add_mul_I (m x t : ℝ) :
    (m : ℂ) - conj (x + t * I) = (m - x : ℝ) + t * I := by
  push_cast
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  ring

/-- Fold the contour integral of a conjugate-odd integrand onto the two edges from `b` up to
`b + Ti` and then across to the vertical midline, when the bottom integral is real. Only
identities on the contour are needed. -/
theorem integral_rectBoundary_eq_two_mul_I_im_of_reflect {f : ℂ → ℂ} {a b T : ℝ}
    (hf : ContinuousOn f (frontier (Rectangle (a : ℂ) (b + T * I))))
    (hreal : (∫ x in a..b, f (x : ℂ)).im = 0)
    (hreflect : ∀ z ∈ frontier (Rectangle (a : ℂ) (b + T * I)),
      f ((a + b : ℝ) - conj z) = -conj (f z)) :
    (∫ t in (0 : ℝ)..4, deriv (rectBoundary (a : ℂ) (b + T * I)) t •
      f (rectBoundary (a : ℂ) (b + T * I) t)) =
      2 * I * ↑((I • (∫ y in (0 : ℝ)..T, f (b + y * I)) -
        ∫ x in ((a + b) / 2)..b, f (x + T * I)).im) := by
  have htop : ContinuousOn (fun x : ℝ ↦ f (x + T * I)) [[a, b]] :=
    hf.comp (by fun_prop) fun _ hx ↦ mem_frontier_horizontal hx
  have hm := half_add_mem_uIcc a b
  have hleft := (htop.mono (uIcc_subset_uIcc_left hm)).intervalIntegrable (μ := volume)
  have hright := (htop.mono (uIcc_subset_uIcc_right hm)).intervalIntegrable (μ := volume)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hleft hright
  have hbottom := integral_bottom_eq_zero hreal fun x hx ↦ by
    rw [ofReal_sub, ← conj_ofReal x, hreflect _ (mem_frontier_bottom hx), conj_ofReal]
  have hside := integral_left_eq_neg_conj_right (f := f) (a := a) (b := b) (T := T) fun y hy ↦ by
    have he := reflect_ofReal_add_mul_I (a + b) b y
    rw [add_sub_cancel_right] at he
    rw [← he, hreflect _ (mem_frontier_right hy)]
  have htopFold := integral_top_left_eq_neg_conj_right (f := f) (a := a) (b := b) (T := T)
    fun x hx ↦ by
      rw [← reflect_ofReal_add_mul_I, hreflect _ (mem_frontier_horizontal
        (uIcc_subset_uIcc_right hm hx))]
  have hcalc := integral_rectBoundary hf
  simp only [ofReal_re, ofReal_im, ofReal_zero, add_re, add_im, mul_re, mul_im, I_re, I_im, mul_one,
    mul_zero, sub_zero, zero_add, add_zero, zero_mul] at hcalc
  rw [hcalc, ← hsplit, hbottom, htopFold, hside]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im, smul_eq_mul]
  · simp [Complex.mul_re, Complex.mul_im, smul_eq_mul]
    ring

end Complex
