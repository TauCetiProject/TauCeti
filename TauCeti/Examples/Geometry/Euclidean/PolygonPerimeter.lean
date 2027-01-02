/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MeanWidth
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Convex.MeanWidth.Complex
import TauCeti.Analysis.Convex.Zonotope.MeanWidth
import TauCeti.Analysis.Normed.Affine.Collinear
import TauCeti.Geometry.Euclidean.IntegralGeometry.Polygon

/-!
# Widths and perimeters of some plane polygons

Numerical checks of the width function, the mean width and Cauchy's perimeter formula in the complex
plane.

* The equilateral triangle with side `1` has widths filling the interval `[√3 / 2, 1]`, from its
  height to its diameter (`widthFunction_equilateral_image_sphere`), and mean width `3 / π`
  (`meanWidth_equilateral`).
* The unit square has width `|cos θ| + |sin θ|` in the direction `exp (θ i)`
  (`widthFunction_unitSquare`). The greatest width is `√2`, the diameter
  (`isGreatest_widthFunction_unitSquare`, `diam_unitSquare`).
* For the right triangle `0, 1, i`, the unit square and the quadrilateral
  `0, 3, 4 + 2 i, 1 + 3 i`, the length of the boundary and the integral
  `∫₀^{2π} h_K(exp (θ i)) dθ` of the support function are both the sum of the side lengths:
  `2 + √2`, `4` and `3 + √5 + 2 √10`.
* Negative control: Cauchy's formula needs the interior to be nonempty. The segment `[0, 1]` has
  length `1`, while `π` times its mean width is `2` (`segment_length_and_pi_mul_meanWidth`).
-/

public section

open Complex MeasureTheory Metric Module Set
open scoped RealInnerProductSpace

namespace TauCeti.Examples.PolygonPerimeter

/-- The integral of the support function over the angles is `π` times the mean width. -/
private theorem integral_realSupportFunction_exp {K : Set ℂ} (hK : Bornology.IsBounded K) :
    ∫ θ in 0..2 * Real.pi, realSupportFunction K (exp (θ * I)) = Real.pi * meanWidth K := by
  rw [meanWidth_eq_integral_exp hK, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]

/-! ### The equilateral triangle -/

/-- The equilateral triangle with side `1` has mean width `3 / π`. -/
theorem meanWidth_equilateral :
    meanWidth (convexHull ℝ {0, 1, (⟨1 / 2, √3 / 2⟩ : ℂ)}) = 3 / Real.pi := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : dist (0 : ℂ) 1 = 1 := by simp
  have h2 : dist (1 : ℂ) ⟨1 / 2, √3 / 2⟩ = 1 := by
    rw [dist_eq_re_im, Real.sqrt_eq_one]
    norm_num [div_pow, h3]
  have h4 : dist (⟨1 / 2, √3 / 2⟩ : ℂ) 0 = 1 := by
    rw [dist_eq_re_im, Real.sqrt_eq_one]
    norm_num [div_pow, h3]
  rw [meanWidth_convexHull, meanWidth_triple, h1, h2, h4, finrank_real_complex,
    Probability.sphereAbsMean_two]
  ring

/-- **The widths of the equilateral triangle** with side `1` in the unit directions fill the
interval from its height `√3 / 2` to its diameter `1`. -/
theorem widthFunction_equilateral_image_sphere :
    widthFunction (convexHull ℝ {0, 1, (⟨1 / 2, √3 / 2⟩ : ℂ)}) '' sphere 0 1 =
      Icc (√3 / 2) 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw (u : ℂ) : widthFunction (convexHull ℝ {0, 1, (⟨1 / 2, √3 / 2⟩ : ℂ)}) u =
      max |u.re| (|u.re| / 2 + √3 / 2 * |u.im|) := by
    have h (x y : ℝ) : (|-x| + |x - (x / 2 + y)| + |x / 2 + y|) / 2 = max |x| (|x| / 2 + |y|) := by
      grind
    have h0 : √3 / 2 * |u.im| = |√3 / 2 * u.im| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ √3 / 2 by positivity)]
    rw [widthFunction_convexHull, widthFunction_triple, h0, ← h]
    simp only [Complex.inner, mul_re, conj_re, conj_im, sub_re, sub_im, zero_re, zero_im, one_re,
      one_im]
    congr 3 <;> ring_nf
  refine subset_antisymm (image_subset_iff.2 fun u hu ↦ ?_) ?_
  · -- With `X = |re u|` and `Y = |im u|`, the width is the maximum of `X` and `(X + √3 Y) / 2`.
    have hu1 : |u.re| ^ 2 + |u.im| ^ 2 = 1 := by
      rw [sq_abs, sq_abs, sq, sq, ← normSq_apply, ← Complex.sq_norm, mem_sphere_zero_iff_norm.1 hu,
        one_pow]
    have hX := abs_nonneg u.re
    have hY := abs_nonneg u.im
    rw [mem_preimage, hw]
    generalize |u.re| = X at *
    generalize |u.im| = Y at *
    refine ⟨?_, max_le (by nlinarith) (by nlinarith [sq_nonneg (√3 * X - Y)])⟩
    rcases le_total X (√3 * Y) with h | h
    · refine le_max_of_le_right (le_of_sq_le_sq ?_ (by positivity))
      nlinarith [mul_nonneg hX (sub_nonneg.2 h)]
    · refine le_max_of_le_left (le_of_sq_le_sq ?_ hX)
      nlinarith [mul_self_le_mul_self (by positivity) h]
  · -- The width is `√3 / 2` in the direction `i` and `1` in the direction `1`.
    have hb : Bornology.IsBounded (convexHull ℝ {0, 1, (⟨1 / 2, √3 / 2⟩ : ℂ)}) :=
      isBounded_convexHull.2 (toFinite _).isBounded
    refine ((_root_.isPreconnected_sphere (by simp) (0 : ℂ) 1).image _
      (continuous_widthFunction hb).continuousOn).Icc_subset ⟨I, by simp, ?_⟩ ⟨1, by simp, ?_⟩
    · rw [hw]
      simp [show (0 : ℝ) ≤ √3 / 2 by positivity]
    · rw [hw]
      norm_num [show (2 : ℝ)⁻¹ ≤ 1 by norm_num]

/-! ### The unit square -/

/-- The unit square is the convex hull of its vertices. -/
private theorem unitSquare_eq_convexHull :
    Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 = convexHull ℝ {0, 1, 1 + I, I} := by
  rw [← segment_eq_Icc zero_le_one, ← convexHull_pair, ← convexHull_reProdIm]
  congr 1
  ext z
  simp [mem_reProdIm, Complex.ext_iff]
  tauto

/-- The diagonals of the unit square meet. -/
private theorem unitSquare_diagonals :
    (segment ℝ (0 : ℂ) (1 + I) ∩ segment ℝ 1 I).Nonempty :=
  ⟨(1 + I) / 2, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp; ring⟩,
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp; ring⟩⟩

/-- The unit square has width `|cos θ| + |sin θ|` in the direction `exp (θ i)`. -/
theorem widthFunction_unitSquare (θ : ℝ) :
    widthFunction (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) (exp (θ * I)) =
      |Real.cos θ| + |Real.sin θ| := by
  rw [unitSquare_eq_convexHull, widthFunction_convexHull,
    widthFunction_quadrilateral unitSquare_diagonals]
  simp [Complex.inner, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  ring

/-- The greatest width of the unit square in a unit direction is `√2`, attained on the diagonal. -/
theorem isGreatest_widthFunction_unitSquare :
    IsGreatest (widthFunction (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) '' sphere 0 1) √2 := by
  refine ⟨⟨exp ((Real.pi / 4 : ℝ) * I), mem_sphere_zero_iff_norm.2 (norm_exp_ofReal_mul_I _), ?_⟩,
    forall_mem_image.2 fun u hu ↦ ?_⟩
  · rw [widthFunction_unitSquare, Real.cos_pi_div_four, Real.sin_pi_div_four,
      abs_of_nonneg (by positivity), add_halves]
  · have h := norm_mul_exp_arg_mul_I u
    rw [mem_sphere_zero_iff_norm.1 hu, ofReal_one, one_mul] at h
    rw [← h, widthFunction_unitSquare]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [Real.cos_sq_add_sin_sq u.arg, sq_abs (Real.cos u.arg), sq_abs (Real.sin u.arg),
      sq_nonneg (|Real.cos u.arg| - |Real.sin u.arg|)]

/-- The unit square has diameter `√2`, its greatest width. -/
theorem diam_unitSquare : diam (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) = √2 :=
  (isCompact_Icc.reProdIm isCompact_Icc).isGreatest_widthFunction_sphere.unique
    isGreatest_widthFunction_unitSquare

/-! ### Perimeters and angular integrals of support functions -/

/-- A set of complex numbers containing `0`, `z` and `w`, with `z` and `w` linearly independent over
`ℝ`, is not collinear. -/
private theorem not_collinear_of_mem {s : Set ℂ} {z w : ℂ} (h0 : 0 ∈ s) (hz : z ∈ s) (hw : w ∈ s)
    (h : z.re * w.im ≠ z.im * w.re) : ¬Collinear ℝ s := by
  rw [collinear_iff_of_mem h0]
  rintro ⟨v, hv⟩
  obtain ⟨r, rfl⟩ := hv z hz
  obtain ⟨t, rfl⟩ := hv w hw
  simp at h
  grind

/-- For a plane convex quadrilateral, the length of the boundary and the integral of the support
function over the angles are both the sum `L` of the side lengths. -/
private theorem perimeter_and_integral {a b c d : ℂ} {L : ℝ}
    (h : (segment ℝ a c ∩ segment ℝ b d).Nonempty) (hcol : ¬Collinear ℝ {a, b, c, d})
    (hL : dist a b + dist b c + dist c d + dist d a = L) :
    μHE[1] (frontier (convexHull ℝ {a, b, c, d})) = ENNReal.ofReal L ∧
      ∫ θ in 0..2 * Real.pi, realSupportFunction (convexHull ℝ {a, b, c, d}) (exp (θ * I)) = L := by
  refine ⟨hL ▸ euclideanHausdorffMeasure_frontier_convexHull_quadrilateral finrank_real_complex h
    hcol, ?_⟩
  rw [integral_realSupportFunction_exp (isBounded_convexHull.2 (toFinite _).isBounded),
    meanWidth_convexHull, meanWidth_quadrilateral h, finrank_real_complex,
    Probability.sphereAbsMean_two, hL]
  field_simp

/-- The right triangle `0, 1, i` has perimeter `2 + √2`, which is also the integral of its support
function over the angles. -/
theorem perimeter_rightTriangle :
    μHE[1] (frontier (convexHull ℝ {0, 1, I})) = ENNReal.ofReal (2 + √2) ∧
      ∫ θ in 0..2 * Real.pi, realSupportFunction (convexHull ℝ {0, 1, I}) (exp (θ * I)) =
        2 + √2 := by
  have h := perimeter_and_integral (a := 0) (b := 1) (c := I) (d := I) (L := 2 + √2)
    ⟨I, right_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
    (not_collinear_of_mem (z := 1) (w := I) (by simp) (by simp) (by simp) (by simp))
    (by norm_num [dist_eq_re_im]; ring)
  simpa using h

/-- The unit square has perimeter `4`, which is also the integral of its support function over the
angles. -/
theorem perimeter_unitSquare :
    μHE[1] (frontier (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1)) = 4 ∧
      ∫ θ in 0..2 * Real.pi, realSupportFunction (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) (exp (θ * I)) =
        4 := by
  have h := perimeter_and_integral (L := 4) unitSquare_diagonals
    (not_collinear_of_mem (z := 1) (w := I) (by simp) (by simp) (by simp) (by simp))
    (by norm_num [dist_eq_re_im])
  simpa [unitSquare_eq_convexHull] using h

/-- The quadrilateral `0, 3, 4 + 2 i, 1 + 3 i` has perimeter `3 + √5 + 2 √10`, which is also the
integral of its support function over the angles. -/
theorem perimeter_quadrilateral :
    μHE[1] (frontier (convexHull ℝ {0, 3, 4 + 2 * I, 1 + 3 * I})) =
        ENNReal.ofReal (3 + √5 + 2 * √10) ∧
      ∫ θ in 0..2 * Real.pi,
        realSupportFunction (convexHull ℝ {0, 3, 4 + 2 * I, 1 + 3 * I}) (exp (θ * I)) =
          3 + √5 + 2 * √10 := by
  refine perimeter_and_integral ⟨9 / 4 + 9 / 8 * I,
      ⟨7 / 16, 9 / 16, by norm_num, by norm_num, by norm_num, ?_⟩,
      ⟨5 / 8, 3 / 8, by norm_num, by norm_num, by norm_num, ?_⟩⟩
    (not_collinear_of_mem (z := 3) (w := 1 + 3 * I) (by simp) (by simp) (by simp) (by simp)) ?_
  · simp; ring
  · simp; ring
  · have h9 : √9 = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [dist_eq_re_im]
    norm_num [h9]
    ring

/-- **Cauchy's perimeter formula needs an interior.** The segment `[0, 1]` in the complex plane is
its own boundary and has length `1`, but `π` times its mean width is `2`. -/
theorem segment_length_and_pi_mul_meanWidth :
    μHE[1] (frontier (segment ℝ (0 : ℂ) 1)) = 1 ∧
      Real.pi * meanWidth (segment ℝ (0 : ℂ) 1) = 2 := by
  constructor
  · have hcol : Collinear ℝ (segment ℝ (0 : ℂ) 1) := by
      refine (collinear_iff_of_mem (left_mem_segment ℝ _ _)).2 ⟨1, ?_⟩
      rintro _ ⟨s, t, -, -, -, rfl⟩
      exact ⟨t, by simp⟩
    have hint : interior (segment ℝ (0 : ℂ) 1) = ∅ := not_nonempty_iff_eq_empty.1 fun h ↦
      ((convex_segment _ _).interior_nonempty_iff_not_collinear finrank_real_complex).1 h hcol
    have hcl : IsClosed (segment ℝ (0 : ℂ) 1) :=
      convexHull_pair (𝕜 := ℝ) (0 : ℂ) 1 ▸ (toFinite {0, 1}).isClosed_convexHull ℝ
    simp [hcl.frontier_eq, hint, Measure.euclideanHausdorffMeasure_one]
  · rw [meanWidth_segment, finrank_real_complex, Probability.sphereAbsMean_two]
    simp
    field_simp

end TauCeti.Examples.PolygonPerimeter
