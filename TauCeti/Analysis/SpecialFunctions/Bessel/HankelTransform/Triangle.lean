/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Normalized
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Normalization of the Hankel triangle kernel

For positive `x` and `y` and real `ν > -1/2`, the triangle kernel has integral one against
`hankelMeasure ν`. Thus it is a probability density in the third side of the triangle.
The integrability statement includes the singularities at degenerate triangles.

The substitution `t = (z² - x² - y²) / (2xy)` identifies its weighted density with the
symmetric beta density on `(-1, 1)`. This is the normalization used in Hankel translation.

## References

* S. K. Upadhyay and J. S. Maurya, *The Bessel Wavelet Transform*, Springer Nature Singapore,
  2025, §4.2, (4.9), p. 67 (with their `μ = ν + 1/2`).
-/

public section

noncomputable section

open MeasureTheory Set Real

namespace TauCeti

private def triangleCoordinate (x y z : ℝ) : ℝ := (z ^ 2 - x ^ 2 - y ^ 2) / (2 * x * y)

private theorem triangleCoordinate_mem {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : z ∈ Ioo |x - y| (x + y)) : triangleCoordinate x y z ∈ Ioo (-1) 1 := by
  have hz0 : 0 < z := lt_of_le_of_lt (abs_nonneg _) hz.1
  have hsq : (x - y) ^ 2 < z ^ 2 := by
    nlinarith [sq_abs (x - y), mul_self_lt_mul_self (abs_nonneg (x - y)) hz.1]
  have hsq' : z ^ 2 < (x + y) ^ 2 := by nlinarith [hz.2]
  dsimp only [triangleCoordinate]
  constructor
  · apply (lt_div_iff₀ (by positivity : 0 < 2 * x * y)).2
    nlinarith
  · apply (div_lt_iff₀ (by positivity : 0 < 2 * x * y)).2
    nlinarith

private theorem triangleCoordinate_image {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    triangleCoordinate x y '' Ioo |x - y| (x + y) = Ioo (-1) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact triangleCoordinate_mem hx hy hz
  · intro t ht
    have hr : 0 < 2 * x * y * t + x ^ 2 + y ^ 2 := by
      have := mul_pos (show 0 < 2 * x * y by positivity) (show 0 < t + 1 by linarith [ht.1, ht.2])
      nlinarith [sq_nonneg (x - y)]
    refine ⟨√(2 * x * y * t + x ^ 2 + y ^ 2), ?_, ?_⟩
    · have hs := sq_sqrt hr.le
      have hn := sqrt_nonneg (2 * x * y * t + x ^ 2 + y ^ 2)
      constructor
      · have := mul_pos (show 0 < 2 * x * y by positivity) (show 0 < t + 1 by linarith [ht.1, ht.2])
        nlinarith [sq_abs (x - y), abs_nonneg (x - y)]
      · have := mul_pos (show 0 < 2 * x * y by positivity) (show 0 < 1 - t by linarith [ht.1, ht.2])
        nlinarith
    · dsimp only [triangleCoordinate]
      rw [sq_sqrt hr.le]
      field_simp
      ring

private theorem hasDerivAt_triangleCoordinate (x y z : ℝ) :
    HasDerivAt (triangleCoordinate x y) (z / (x * y)) z := by
  unfold triangleCoordinate
  convert (((hasDerivAt_pow 2 z).sub_const (x ^ 2)).sub_const (y ^ 2)).div_const
    (2 * x * y) using 1
  ring

private theorem triangleCoordinate_monotone {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    MonotoneOn (triangleCoordinate x y) (Ioo |x - y| (x + y)) := by
  intro a ha b _hb hab
  dsimp only [triangleCoordinate]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ha0 : 0 ≤ a := (abs_nonneg _).trans ha.1.le
  nlinarith

private theorem triangle_area_coordinate {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℝ) :
    √((x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)) / 4 =
      (x * y / 2) * √(1 - triangleCoordinate x y z ^ 2) := by
  have halg : (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z) =
      (2 * x * y) ^ 2 * (1 - triangleCoordinate x y z ^ 2) := by
    dsimp only [triangleCoordinate]
    field_simp
    ring
  rw [halg, sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs, abs_of_pos (by positivity : 0 < 2 * x * y)]
  ring

/-- Inside the triangle interval, multiplying the triangle kernel by the Hankel density gives
an affine-square pullback of a symmetric beta density. -/
theorem hankelTriangleKernel_mul_density {ν x y z : ℝ}
    (hz : z ∈ Ioo |x - y| (x + y)) :
    hankelTriangleKernel ν x y z * (z ^ (2 * ν + 1) / (2 ^ ν * Gamma (ν + 1))) =
      Gamma (ν + 1) / (Gamma (ν + 1 / 2) * √π) * (z / (x * y)) *
        (1 - ((z ^ 2 - x ^ 2 - y ^ 2) / (2 * x * y)) ^ 2) ^ (ν - 1 / 2) := by
  have hx : 0 < x := by linarith [hz.1, hz.2, neg_le_abs (x - y)]
  have hy : 0 < y := by linarith [hz.1, hz.2, le_abs_self (x - y)]
  by_cases hΓ : Gamma (ν + 1) = 0
  · simp [hankelTriangleKernel_def, hΓ]
  have hz0 : 0 < z := lt_of_le_of_lt (abs_nonneg _) hz.1
  have hxy : 0 < x * y := mul_pos hx hy
  have ht := triangleCoordinate_mem hx hy hz
  have hq : 0 ≤ 1 - triangleCoordinate x y z ^ 2 := by nlinarith [ht.1, ht.2]
  rw [hankelTriangleKernel_of_lt ν hz, triangle_area_coordinate hx hy z,
    mul_rpow hxy.le hz0.le, mul_rpow (by positivity : 0 ≤ x * y / 2) (sqrt_nonneg _),
    div_rpow hxy.le (by norm_num : (0 : ℝ) ≤ 2),
    ← rpow_div_two_eq_sqrt (2 * ν - 1) hq,
    show (2 * ν - 1) / 2 = ν - 1 / 2 by ring]
  have hzpow : z ^ (2 * ν + 1) * z ^ (-2 * ν) = z := by
    rw [← rpow_add hz0, show 2 * ν + 1 + -2 * ν = 1 by ring, rpow_one]
  have hxypow : (x * y) ^ (-2 * ν) * (x * y) ^ (2 * ν - 1) = (x * y)⁻¹ := by
    rw [← rpow_add hxy, show -2 * ν + (2 * ν - 1) = -1 by ring, rpow_neg_one]
  have htwo : (2 : ℝ) ^ (3 * ν - 1) = 2 ^ ν * 2 ^ (2 * ν - 1) := by
    rw [← rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  calc
    _ = (2 ^ (3 * ν - 1) / (2 ^ ν * 2 ^ (2 * ν - 1))) *
        (Gamma (ν + 1) ^ 2 / (Gamma (ν + 1) * Gamma (ν + 1 / 2) * √π)) *
        (z ^ (2 * ν + 1) * z ^ (-2 * ν)) *
        ((x * y) ^ (-2 * ν) * (x * y) ^ (2 * ν - 1)) *
        (1 - triangleCoordinate x y z ^ 2) ^ (ν - 1 / 2) := by ring
    _ = _ := by
      rw [hzpow, hxypow, htwo, div_self (by positivity :
        (2 : ℝ) ^ ν * 2 ^ (2 * ν - 1) ≠ 0), one_mul]
      dsimp only [triangleCoordinate]
      field_simp

private theorem triangle_density_eq_indicator (ν x y : ℝ) :
    (fun z : ℝ ↦ z ^ (2 * ν + 1) / (2 ^ ν * Gamma (ν + 1)) *
      hankelTriangleKernel ν x y z) =
    (Ioo |x - y| (x + y)).indicator (fun z ↦
      Gamma (ν + 1) / (Gamma (ν + 1 / 2) * √π) *
        ((z / (x * y)) * (1 - triangleCoordinate x y z ^ 2) ^ (ν - 1 / 2))) := by
  ext z
  by_cases hz : z ∈ Ioo |x - y| (x + y)
  · rw [indicator_of_mem hz, mul_comm, hankelTriangleKernel_mul_density hz]
    rw [mul_assoc]
    rfl
  · simp only [indicator_of_notMem hz, hankelTriangleKernel_of_not ν hz, mul_zero]

private theorem integrableOn_triangle_pullback {ν x y : ℝ} (hν : -1 / 2 < ν)
    (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun z ↦ (z / (x * y)) *
      (1 - triangleCoordinate x y z ^ 2) ^ (ν - 1 / 2)) (Ioo |x - y| (x + y)) := by
  have h := integrableOn_Ioo_one_sub_sq_rpow (show 0 < ν + 1 / 2 by linarith)
  rw [← triangleCoordinate_image hx hy] at h
  have hi := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioo (fun z _ ↦ (hasDerivAt_triangleCoordinate x y z).hasDerivWithinAt)
    (triangleCoordinate_monotone hx hy) _).1 h
  simpa only [smul_eq_mul, show ν + 1 / 2 - 1 = ν - 1 / 2 by ring] using hi

/-- The triangle kernel is integrable in its third argument against the Hankel measure,
including at the singular endpoints when `-1/2 < ν < 1/2`. -/
theorem integrable_hankelTriangleKernel {ν : ℝ} (hν : -1 / 2 < ν) (x y : ℝ) :
    Integrable (hankelTriangleKernel ν x y) (hankelMeasure ν) := by
  by_cases hxy : 0 < x ∧ 0 < y
  swap
  · have hzero : hankelTriangleKernel ν x y = 0 := by
      ext z
      apply hankelTriangleKernel_of_not
      intro hz
      exact hxy ⟨by linarith [hz.1, hz.2, neg_le_abs (x - y)],
        by linarith [hz.1, hz.2, le_abs_self (x - y)]⟩
    rw [hzero]
    exact integrable_zero _ _ _
  obtain ⟨hx, hy⟩ := hxy
  have hν' : -1 < ν := by linarith
  have hi := (integrable_indicator_iff measurableSet_Ioo).2
    ((integrableOn_triangle_pullback hν hx hy).const_mul
      (Gamma (ν + 1) / (Gamma (ν + 1 / 2) * √π)))
  rw [← triangle_density_eq_indicator ν x y] at hi
  apply (integrable_hankelMeasure_iff hν').2
  have hc : 2 ^ ν * Gamma (ν + 1) ≠ 0 := by
    have := Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
    positivity
  apply ((hi.const_mul (2 ^ ν * Gamma (ν + 1))).integrableOn).congr_fun _ measurableSet_Ioi
  intro z _
  simp only [smul_eq_mul]
  field_simp [(mul_ne_zero_iff.mp hc).2]

/-- The triangle kernel has mass one in its third argument for positive first and second
arguments. Equivalently, it is a probability density relative to the Hankel measure. -/
@[simp]
theorem integral_hankelTriangleKernel {ν x y : ℝ} (hν : -1 / 2 < ν)
    (hx : 0 < x) (hy : 0 < y) :
    ∫ z, hankelTriangleKernel ν x y z ∂hankelMeasure ν = 1 := by
  rw [integral_hankelMeasure (by linarith : -1 < ν)]
  simp only [smul_eq_mul]
  rw [triangle_density_eq_indicator ν x y,
    integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo |x - y| (x + y) ⊆ Ioi 0 from
      fun z hz ↦ lt_of_le_of_lt (abs_nonneg _) hz.1), integral_const_mul]
  have heq := integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioo (fun z _ ↦ (hasDerivAt_triangleCoordinate x y z).hasDerivWithinAt)
    (triangleCoordinate_monotone hx hy) (fun t ↦ (1 - t ^ 2) ^ (ν - 1 / 2))
  rw [triangleCoordinate_image hx hy] at heq
  simp only [smul_eq_mul] at heq
  rw [← heq]
  have hbeta := integral_Ioo_one_sub_sq_rpow (show 0 < ν + 1 / 2 by linarith)
  rw [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring] at hbeta
  rw [hbeta, ProbabilityTheory.beta, Gamma_one_half_eq,
    show 1 / 2 + (ν + 1 / 2) = ν + 1 by ring]
  have hΓ := (Gamma_pos_of_pos (show 0 < ν + 1 by linarith)).ne'
  have hΓ' := (Gamma_pos_of_pos (show 0 < ν + 1 / 2 by linarith)).ne'
  rw [mul_comm (√π), div_mul_div_cancel₀ (mul_ne_zero hΓ' (sqrt_pos.2 pi_pos).ne'),
    div_self hΓ]

end TauCeti
