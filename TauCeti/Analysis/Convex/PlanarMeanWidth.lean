/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.Convex.MeanWidth

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.Zonotope.MeanWidth
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Planar mean width and angular support integrals

On the unit circle `S¹` of the complex plane `ℂ`, spherical averages against
`TauCeti.Probability.uniformSphereMeasure ℂ` equal normalized angular integrals over any period
`[a, a + 2 * π]` (`TauCeti.Probability.integral_uniformSphereMeasure_complex`) and Mathlib's
`Real.circleAverage f 0 1`
(`TauCeti.Probability.integral_uniformSphereMeasure_complex_eq_circleAverage`). Combined with the
unconditional identity `Set.meanWidth_eq_two_mul_integral_realSupportFunction`, the planar mean
width formula

`meanWidth K = (1 / π) * ∫ θ in 0..2 * π, realSupportFunction K (Complex.exp (θ * Complex.I))`

holds unconditionally for every set `K : Set ℂ` (`Set.meanWidth_eq_integral_exp`), over any period
`[a, a + 2 * π]` (`Set.meanWidth_eq_integral_exp_period`), with no compactness or boundedness
hypothesis. Rewritten as
`π * meanWidth K = ∫ θ in 0..2 * π, realSupportFunction K (Complex.exp (θ * Complex.I))`
(`Set.pi_mul_meanWidth_eq_integral_exp`), this links mean width directly to the Cauchy perimeter
integral on `S¹`.

Using the half-period formula for even functions on `S¹`
(`TauCeti.Probability.integral_uniformSphereMeasure_complex_of_even`), mean width also equals the
half-period average of `Set.widthFunction K` (`Set.meanWidth_eq_integral_widthFunction_exp`), and
for origin-symmetric sets `-K = K` it equals `(2 / π)` times the half-period integral of
`Set.realSupportFunction K` (`Set.meanWidth_eq_two_div_pi_mul_integral_exp_half_period`). Via
`TauCeti.Probability.integral_uniformSphereMeasure_orthonormalBasis`, the angular formulas extend
to every two-dimensional real inner product space equipped with an orthonormal basis
(`Set.meanWidth_eq_integral_orthonormalBasis`,
`Set.meanWidth_eq_integral_widthFunction_orthonormalBasis`) and to `EuclideanSpace ℝ (Fin 2)`
(`Set.meanWidth_eq_integral_fin_two`).

Finally, we record regularity (`Set.intervalIntegrable_realSupportFunction_exp`,
`Set.intervalIntegrable_widthFunction_exp`), nonnegativity and translation invariance of the
angular support integral for bounded sets, constant-width evaluations including Barbier's angular
integral (`Set.meanWidth_eq_of_widthFunction_exp_eq`,
`Set.integral_realSupportFunction_exp_eq_of_widthFunction_exp_eq`), and closed-form evaluations for
discs, segments, and axis-aligned rectangles `Complex.reProdIm (Icc x₁ x₂) (Icc y₁ y₂)`.

## Main declarations

* `Set.meanWidth_eq_integral_exp`, `Set.meanWidth_eq_integral_exp_period`,
  `Set.pi_mul_meanWidth_eq_integral_exp`: planar mean width and Cauchy angular integral formulas.
* `Set.meanWidth_eq_circleAverage_widthFunction`,
  `Set.meanWidth_eq_two_mul_circleAverage_realSupportFunction`,
  `Set.meanWidth_eq_integral_widthFunction_exp_period`,
  `Set.meanWidth_eq_integral_widthFunction_exp_half_period`,
  `Set.meanWidth_eq_integral_widthFunction_exp`,
  `Set.meanWidth_eq_two_div_pi_mul_integral_exp_half_period`: circle-average and half-period forms.
* `Set.meanWidth_eq_integral_orthonormalBasis`,
  `Set.meanWidth_eq_integral_widthFunction_orthonormalBasis`,
  `Set.meanWidth_eq_integral_fin_two`: planar mean width in general two-dimensional spaces and `ℝ²`.
* `Set.intervalIntegrable_realSupportFunction_exp`, `Set.intervalIntegrable_widthFunction_exp`,
  `Set.integral_realSupportFunction_exp_nonneg`, `Set.integral_realSupportFunction_exp_vadd`,
  `Set.meanWidth_eq_of_widthFunction_exp_eq`,
  `Set.integral_realSupportFunction_exp_eq_of_widthFunction_exp_eq`,
  `Set.integral_realSupportFunction_exp_closedBall`, `Set.integral_realSupportFunction_exp_segment`,
  `Set.meanWidth_reProdIm_Icc`, `Set.integral_realSupportFunction_exp_reProdIm_Icc`: regularity,
  constant-width, and explicit planar evaluations.

## References

* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University
  Press, 2014, Section 1.7 and Section 4.2.
* H. L. Resnikoff, *On Curves and Surfaces of Constant Width*, arXiv:1504.06733, Section 2.2.2.
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Real Set TauCeti.Probability
open scoped EuclideanSpace Pointwise RealInnerProductSpace

namespace Set

/-! ### Planar mean width formulas -/

section PlanarFormulas

/-- **Planar mean width formula over any period `[a, a + 2 * π]`.** In the complex plane, the mean
width of any set `K` is `(1 / π) * ∫ θ in a..a + 2 * π, h_K(exp (θ * I))`. No compactness or
boundedness hypothesis is needed on `K`. -/
theorem meanWidth_eq_integral_exp_period (K : Set ℂ) (a : ℝ) :
    meanWidth K = (1 / π) *
      ∫ θ in a..a + 2 * π, realSupportFunction K (Complex.exp (θ * Complex.I)) := by
  rw [meanWidth_eq_two_mul_integral_realSupportFunction K,
    integral_uniformSphereMeasure_complex (realSupportFunction K) a, smul_eq_mul, ← mul_assoc]
  congr 1
  field_simp [pi_ne_zero]

/-- **Planar mean width formula.** In the complex plane, the mean width of any set `K` is
`(1 / π) * ∫ θ in 0..2 * π, h_K(exp (θ * I))`. No compactness or boundedness hypothesis is needed
on `K`. -/
theorem meanWidth_eq_integral_exp (K : Set ℂ) :
    meanWidth K = (1 / π) *
      ∫ θ in (0 : ℝ)..(2 * π), realSupportFunction K (Complex.exp (θ * Complex.I)) := by
  simpa only [zero_add] using meanWidth_eq_integral_exp_period K 0

/-- **Cauchy angular integral identity.** For every set `K : Set ℂ`, `π * meanWidth K` equals the
angular support integral `∫ θ in 0..2 * π, h_K(exp (θ * I))`. -/
theorem pi_mul_meanWidth_eq_integral_exp (K : Set ℂ) :
    π * meanWidth K =
      ∫ θ in (0 : ℝ)..(2 * π), realSupportFunction K (Complex.exp (θ * Complex.I)) := by
  rw [meanWidth_eq_integral_exp K, ← mul_assoc, mul_one_div_cancel pi_ne_zero, one_mul]

/-- The mean width of a set `K : Set ℂ` is the circle average of its width function on the unit
circle. -/
theorem meanWidth_eq_circleAverage_widthFunction (K : Set ℂ) :
    meanWidth K = Real.circleAverage (widthFunction K) 0 1 := by
  rw [meanWidth_def]
  exact integral_uniformSphereMeasure_complex_eq_circleAverage (widthFunction K)

/-- The mean width of a set `K : Set ℂ` is twice the circle average of its support function on the
unit circle. -/
theorem meanWidth_eq_two_mul_circleAverage_realSupportFunction (K : Set ℂ) :
    meanWidth K = 2 * Real.circleAverage (realSupportFunction K) 0 1 := by
  rw [meanWidth_eq_two_mul_integral_realSupportFunction K,
    integral_uniformSphereMeasure_complex_eq_circleAverage]

/-- The mean width of `K : Set ℂ` is the normalized full-period integral of its width function. -/
theorem meanWidth_eq_integral_widthFunction_exp_period (K : Set ℂ) (a : ℝ) :
    meanWidth K = (1 / (2 * π)) *
      ∫ θ in a..a + 2 * π, widthFunction K (Complex.exp (θ * Complex.I)) := by
  rw [meanWidth_def, integral_uniformSphereMeasure_complex (widthFunction K) a, smul_eq_mul,
    one_div]

/-- **Half-period width formula.** Since the width function is even, the mean width of `K : Set ℂ`
equals `(1 / π) * ∫ θ in a..a + π, w_K(exp (θ * I))` over any half-period `[a, a + π]`. -/
theorem meanWidth_eq_integral_widthFunction_exp_half_period (K : Set ℂ) (a : ℝ) :
    meanWidth K = (1 / π) *
      ∫ θ in a..a + π, widthFunction K (Complex.exp (θ * Complex.I)) := by
  rw [meanWidth_def, integral_uniformSphereMeasure_complex_of_even
    (fun z _ ↦ widthFunction_neg K z) a, smul_eq_mul, one_div]

/-- The mean width of `K : Set ℂ` equals `(1 / π) * ∫ θ in 0..π, w_K(exp (θ * I))`. -/
theorem meanWidth_eq_integral_widthFunction_exp (K : Set ℂ) :
    meanWidth K = (1 / π) *
      ∫ θ in (0 : ℝ)..π, widthFunction K (Complex.exp (θ * Complex.I)) := by
  simpa only [zero_add] using meanWidth_eq_integral_widthFunction_exp_half_period K 0

/-- For an origin-symmetric set `-K = K` in `ℂ`, the support function is even, so its mean width
equals `(2 / π) * ∫ θ in a..a + π, h_K(exp (θ * I))` over any half-period `[a, a + π]`. -/
theorem meanWidth_eq_two_div_pi_mul_integral_exp_half_period {K : Set ℂ} (hK : -K = K) (a : ℝ) :
    meanWidth K = (2 / π) *
      ∫ θ in a..a + π, realSupportFunction K (Complex.exp (θ * Complex.I)) := by
  have heven : ∀ z ∈ sphere (0 : ℂ) 1,
      realSupportFunction K (-z) = realSupportFunction K z := fun z _ ↦ by
    rw [← realSupportFunction_neg, hK]
  rw [meanWidth_eq_two_mul_integral_realSupportFunction K,
    integral_uniformSphereMeasure_complex_of_even heven a, smul_eq_mul, ← mul_assoc, div_eq_mul_inv]

/-- **Planar mean width in an arbitrary two-dimensional real inner product space.** Given an
orthonormal basis `b : OrthonormalBasis (Fin 2) ℝ E`, the mean width of any `K : Set E` is
`(1 / π) * ∫ θ in a..a + 2 * π, h_K(cos θ • b 0 + sin θ • b 1)`. -/
theorem meanWidth_eq_integral_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis (Fin 2) ℝ E) (K : Set E) (a : ℝ) :
    meanWidth K = (1 / π) *
      ∫ θ in a..a + 2 * π, realSupportFunction K (cos θ • b 0 + sin θ • b 1) := by
  rw [meanWidth_eq_two_mul_integral_realSupportFunction K,
    integral_uniformSphereMeasure_orthonormalBasis b (realSupportFunction K) a, smul_eq_mul,
    ← mul_assoc]
  congr 1
  field_simp [pi_ne_zero]

/-- **Half-period width formula in an arbitrary two-dimensional real inner product space.** Given
an orthonormal basis `b : OrthonormalBasis (Fin 2) ℝ E`, the mean width of any `K : Set E` is
`(1 / π) * ∫ θ in a..a + π, w_K(cos θ • b 0 + sin θ • b 1)`. -/
theorem meanWidth_eq_integral_widthFunction_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis (Fin 2) ℝ E) (K : Set E) (a : ℝ) :
    meanWidth K = (1 / π) *
      ∫ θ in a..a + π, widthFunction K (cos θ • b 0 + sin θ • b 1) := by
  let Φ : ℂ ≃ₗᵢ[ℝ] E := Complex.isometryOfOrthonormal b
  have hK : meanWidth K = meanWidth (Φ.symm '' K) := by rw [meanWidth_image_linearIsometryEquiv]
  rw [hK, meanWidth_eq_integral_widthFunction_exp_half_period _ a]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [widthFunction_image_linearIsometryEquiv, LinearIsometryEquiv.symm_symm]
  simp only [Φ, Complex.isometryOfOrthonormal_apply, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- **Planar mean width in `ℝ²`.** For any set `K : Set (EuclideanSpace ℝ (Fin 2))` and base angle
`a : ℝ`, `meanWidth K = (1 / π) * ∫ θ in a..a + 2 * π, h_K(!₂[cos θ, sin θ])`. -/
theorem meanWidth_eq_integral_fin_two (K : Set (EuclideanSpace ℝ (Fin 2))) (a : ℝ) :
    meanWidth K = (1 / π) *
      ∫ θ in a..a + 2 * π, realSupportFunction K !₂[cos θ, sin θ] := by
  rw [meanWidth_eq_two_mul_integral_realSupportFunction K,
    integral_uniformSphereMeasure_fin_two (realSupportFunction K) a, smul_eq_mul, ← mul_assoc]
  congr 1
  field_simp [pi_ne_zero]

end PlanarFormulas

/-! ### Regularity, constant width, and explicit planar evaluations -/

section Applications

/-- For a bounded set `K : Set ℂ`, `θ ↦ h_K(exp (θ * I))` is interval integrable on every interval
`[a, b]`. -/
theorem intervalIntegrable_realSupportFunction_exp {K : Set ℂ} (hK : IsBounded K) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ realSupportFunction K (Complex.exp (θ * Complex.I)))
      volume a b :=
  ((continuous_realSupportFunction hK).comp (by fun_prop)).intervalIntegrable a b

/-- For a bounded set `K : Set ℂ`, `θ ↦ w_K(exp (θ * I))` is interval integrable on every interval
`[a, b]`. -/
theorem intervalIntegrable_widthFunction_exp {K : Set ℂ} (hK : IsBounded K) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ widthFunction K (Complex.exp (θ * Complex.I)))
      volume a b :=
  ((continuous_widthFunction hK).comp (by fun_prop)).intervalIntegrable a b

/-- The planar Cauchy integral `∫ θ in 0..2 * π, h_K(exp (θ * I))` of a bounded set is
nonnegative. -/
theorem integral_realSupportFunction_exp_nonneg {K : Set ℂ} (hK : IsBounded K) :
    0 ≤ ∫ θ in (0 : ℝ)..(2 * π), realSupportFunction K (Complex.exp (θ * Complex.I)) := by
  rw [← pi_mul_meanWidth_eq_integral_exp]
  exact mul_nonneg pi_pos.le (meanWidth_nonneg hK)

/-- The planar Cauchy integral `∫ θ in 0..2 * π, h_K(exp (θ * I))` of a bounded set is invariant
under translation. -/
theorem integral_realSupportFunction_exp_vadd {K : Set ℂ} (hK : IsBounded K) (a : ℂ) :
    ∫ θ in (0 : ℝ)..(2 * π), realSupportFunction (a +ᵥ K) (Complex.exp (θ * Complex.I)) =
      ∫ θ in (0 : ℝ)..(2 * π), realSupportFunction K (Complex.exp (θ * Complex.I)) := by
  rw [← pi_mul_meanWidth_eq_integral_exp, ← pi_mul_meanWidth_eq_integral_exp, meanWidth_vadd hK]

/-- A planar set of constant width `w` along `θ ∈ [0, π]` has mean width `w`. -/
theorem meanWidth_eq_of_widthFunction_exp_eq {K : Set ℂ} {w : ℝ}
    (hw : ∀ θ ∈ Icc (0 : ℝ) π, widthFunction K (Complex.exp (θ * Complex.I)) = w) :
    meanWidth K = w := by
  rw [meanWidth_eq_integral_widthFunction_exp K,
    intervalIntegral.integral_congr (g := fun _ ↦ w) (fun θ hθ ↦ hw θ (by
      rwa [uIcc_of_le pi_pos.le] at hθ))]
  simp [pi_ne_zero]

/-- **Barbier's angular integral.** A planar set of constant width `w` along `θ ∈ [0, π]` satisfies
`∫ θ in 0..2 * π, h_K(exp (θ * I)) = π * w`. -/
theorem integral_realSupportFunction_exp_eq_of_widthFunction_exp_eq {K : Set ℂ} {w : ℝ}
    (hw : ∀ θ ∈ Icc (0 : ℝ) π, widthFunction K (Complex.exp (θ * Complex.I)) = w) :
    ∫ θ in (0 : ℝ)..(2 * π), realSupportFunction K (Complex.exp (θ * Complex.I)) = π * w := by
  rw [← pi_mul_meanWidth_eq_integral_exp, meanWidth_eq_of_widthFunction_exp_eq hw]

/-- A closed disc of radius `r ≥ 0` has angular support integral `2 * π * r` (its circumference). -/
theorem integral_realSupportFunction_exp_closedBall (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ θ in (0 : ℝ)..(2 * π),
      realSupportFunction (closedBall c r) (Complex.exp (θ * Complex.I)) = 2 * π * r := by
  rw [← pi_mul_meanWidth_eq_integral_exp, meanWidth_closedBall c hr]
  ring

/-- The angular support integral of a complex segment `[z, w]` is `2 * ‖z - w‖`. -/
theorem integral_realSupportFunction_exp_segment (z w : ℂ) :
    ∫ θ in (0 : ℝ)..(2 * π),
      realSupportFunction (segment ℝ z w) (Complex.exp (θ * Complex.I)) = 2 * ‖z - w‖ := by
  rw [← pi_mul_meanWidth_eq_integral_exp, meanWidth_segment, Complex.finrank_real_complex,
    sphereAbsMean_two]
  field_simp [pi_ne_zero]

private theorem reProdIm_Icc_eq_segment_add {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    Complex.reProdIm (Icc x₁ x₂) (Icc y₁ y₂) =
      segment ℝ (x₁ : ℂ) (x₂ : ℂ) +
        segment ℝ ((y₁ : ℂ) * Complex.I) ((y₂ : ℂ) * Complex.I) := by
  let fR : ℝ →ₗ[ℝ] ℂ := LinearMap.smulRight (LinearMap.id (R := ℝ) (M := ℝ)) 1
  have h1 : segment ℝ (x₁ : ℂ) (x₂ : ℂ) = Complex.ofReal '' Icc x₁ x₂ := by
    rw [← segment_eq_Icc hx]
    simpa [fR, Complex.real_smul] using (image_segment ℝ fR.toAffineMap x₁ x₂).symm
  let fI : ℝ →ₗ[ℝ] ℂ := LinearMap.smulRight (LinearMap.id (R := ℝ) (M := ℝ)) Complex.I
  have h2 : segment ℝ ((y₁ : ℂ) * Complex.I) ((y₂ : ℂ) * Complex.I) =
      (fun y : ℝ ↦ (y : ℂ) * Complex.I) '' Icc y₁ y₂ := by
    rw [← segment_eq_Icc hy]
    simpa [fI, Complex.real_smul] using (image_segment ℝ fI.toAffineMap y₁ y₂).symm
  rw [h1, h2]
  ext z
  simp only [Complex.mem_reProdIm, mem_add, mem_image, mem_Icc]
  refine ⟨fun ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ ↦ ⟨(z.re : ℂ), ⟨z.re, ⟨hx1, hx2⟩, rfl⟩,
    (z.im : ℂ) * Complex.I, ⟨z.im, ⟨hy1, hy2⟩, rfl⟩, Complex.re_add_im z⟩, ?_⟩
  rintro ⟨_, ⟨x, hx', rfl⟩, _, ⟨y, hy', rfl⟩, rfl⟩
  simp [hx'.left, hx'.right, hy'.left, hy'.right]

/-- An axis-aligned rectangle `Complex.reProdIm (Icc x₁ x₂) (Icc y₁ y₂)` in `ℂ`
(with `x₁ ≤ x₂`, `y₁ ≤ y₂`) has mean width `(2 / π) * ((x₂ - x₁) + (y₂ - y₁))`. -/
theorem meanWidth_reProdIm_Icc {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    meanWidth (Complex.reProdIm (Icc x₁ x₂) (Icc y₁ y₂)) =
      (2 / π) * ((x₂ - x₁) + (y₂ - y₁)) := by
  rw [reProdIm_Icc_eq_segment_add hx hy,
    meanWidth_add ⟨(x₁ : ℂ), left_mem_segment ℝ _ _⟩
      ⟨(y₁ : ℂ) * Complex.I, left_mem_segment ℝ _ _⟩
      (Metric.isBounded_closedBall.subset (segment_subset_closedBall_left _ _))
      (Metric.isBounded_closedBall.subset (segment_subset_closedBall_left _ _)),
    meanWidth_segment, meanWidth_segment, Complex.finrank_real_complex, sphereAbsMean_two]
  have h1 : ‖(x₁ : ℂ) - (x₂ : ℂ)‖ = x₂ - x₁ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hx)]
  have h2 : ‖(y₁ : ℂ) * Complex.I - (y₂ : ℂ) * Complex.I‖ = y₂ - y₁ := by
    rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hy)]
  rw [h1, h2]
  ring

/-- The angular support integral of an axis-aligned rectangle
`Complex.reProdIm (Icc x₁ x₂) (Icc y₁ y₂)` in `ℂ` is its perimeter
`2 * ((x₂ - x₁) + (y₂ - y₁))`. -/
theorem integral_realSupportFunction_exp_reProdIm_Icc {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂)
    (hy : y₁ ≤ y₂) :
    ∫ θ in (0 : ℝ)..(2 * π),
      realSupportFunction (Complex.reProdIm (Icc x₁ x₂) (Icc y₁ y₂))
        (Complex.exp (θ * Complex.I)) = 2 * ((x₂ - x₁) + (y₂ - y₁)) := by
  rw [← pi_mul_meanWidth_eq_integral_exp, meanWidth_reProdIm_Icc hx hy]
  field_simp [pi_ne_zero]

end Applications

/-! ### Worked evaluations and sharpness examples -/

section Examples

private theorem complex_inner_exp (z : ℂ) (θ : ℝ) :
    ⟪z, Complex.exp (θ * Complex.I)⟫ = z.re * cos θ + z.im * sin θ := by
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- Check: the unit disc in `ℂ` has angular support integral `2 * π` and mean width `2`. -/
example :
    ∫ θ in (0 : ℝ)..(2 * π),
      realSupportFunction (closedBall (0 : ℂ) 1) (Complex.exp (θ * Complex.I)) = 2 * π ∧
      meanWidth (closedBall (0 : ℂ) 1) = 2 :=
  ⟨by simpa using integral_realSupportFunction_exp_closedBall (0 : ℂ) zero_le_one,
    by simpa using meanWidth_closedBall (0 : ℂ) zero_le_one⟩

/-- Check: the square `[-1, 1] × [-1, 1]` in `ℂ` has angular support integral `8` and mean width
`8 / π`, agreeing with the zonotope formula `2 * 2 * (2 / π) = 8 / π`. -/
example :
    ∫ θ in (0 : ℝ)..(2 * π),
      realSupportFunction (Complex.reProdIm (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1))
        (Complex.exp (θ * Complex.I)) = 8 ∧
      meanWidth (Complex.reProdIm (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1)) = 8 / π := by
  rw [integral_realSupportFunction_exp_reProdIm_Icc (by norm_num) (by norm_num),
    meanWidth_reProdIm_Icc (by norm_num) (by norm_num)]
  constructor <;> ring

/-- Sharpness of evenness in `TauCeti.Probability.integral_uniformSphereMeasure_complex_of_even`:
`f z = z.im` has spherical average `0`, whereas its half-period average over `[0, π]` is
`2 / π ≠ 0`. -/
example :
    ∫ u : sphere (0 : ℂ) 1, (u : ℂ).im ∂uniformSphereMeasure ℂ ≠
      π⁻¹ • ∫ θ in (0 : ℝ)..π, (Complex.exp (θ * Complex.I)).im := by
  have hlhs : ∫ u : sphere (0 : ℂ) 1, (u : ℂ).im ∂uniformSphereMeasure ℂ = 0 := by
    rw [integral_uniformSphereMeasure_complex (fun z : ℂ ↦ z.im) 0, zero_add]
    simp only [Complex.exp_ofReal_mul_I_im, integral_sin, cos_two_pi, cos_zero, sub_self, smul_zero]
  have hrhs : π⁻¹ • ∫ θ in (0 : ℝ)..π, (Complex.exp (θ * Complex.I)).im = 2 / π := by
    simp only [Complex.exp_ofReal_mul_I_im, integral_sin, cos_pi, cos_zero, smul_eq_mul]
    ring
  rw [hlhs, hrhs]
  exact (div_pos two_pos pi_pos).ne

/-- Sharpness of origin symmetry `-K = K` in
`Set.meanWidth_eq_two_div_pi_mul_integral_exp_half_period`: the singleton `{I}` has mean width `0`,
whereas `(2 / π) * ∫ θ in 0..π, h_{I}(exp (θ * I)) = 4 / π ≠ 0`. -/
example :
    meanWidth ({Complex.I} : Set ℂ) ≠
      (2 / π) * ∫ θ in (0 : ℝ)..π, realSupportFunction ({Complex.I} : Set ℂ)
        (Complex.exp (θ * Complex.I)) := by
  have hinner (θ : ℝ) : ⟪Complex.I, Complex.exp (θ * Complex.I)⟫ = sin θ := by
    rw [complex_inner_exp, Complex.I_re, Complex.I_im]
    ring
  simp only [meanWidth_singleton, realSupportFunction_singleton, hinner, integral_sin, cos_pi,
    cos_zero]
  exact (show (0 : ℝ) < (2 / π) * (1 - -1) by positivity).ne

private theorem realSupportFunction_quadrant_eq {c : ℝ} (θ : ℝ) :
    realSupportFunction {z : ℂ | c ≤ z.re ∧ c ≤ z.im} (Complex.exp (θ * Complex.I)) =
      if cos θ ≤ 0 ∧ sin θ ≤ 0 then c * (cos θ + sin θ) else 0 := by
  set Q : Set ℂ := {z : ℂ | c ≤ z.re ∧ c ≤ z.im}
  split_ifs with hle
  · rcases hle with ⟨hcos, hsin⟩
    have hmem : (⟨c, c⟩ : ℂ) ∈ Q := ⟨le_rfl, le_rfl⟩
    have hbdd : BddAbove ((fun x ↦ ⟪x, Complex.exp (θ * Complex.I)⟫) '' Q) :=
      ⟨c * (cos θ + sin θ), forall_mem_image.2 fun z hz ↦ by
        rw [complex_inner_exp]; nlinarith [hz.left, hz.right]⟩
    refine le_antisymm ((realSupportFunction_le_iff ⟨_, hmem⟩ hbdd).2 fun z hz ↦ by
      rw [complex_inner_exp]; nlinarith [hz.left, hz.right]) ?_
    have hlow := le_realSupportFunction hmem hbdd
    rw [complex_inner_exp] at hlow
    linarith
  · rw [realSupportFunction_eq_sSup]
    refine Real.sSup_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
    rw [not_and_or, not_le, not_le] at hle
    rcases hle with hcos | hsin
    · let t : ℝ := max c ((M - c * sin θ + 1) / cos θ)
      have hle' := hM (mem_image_of_mem _ (show (⟨t, c⟩ : ℂ) ∈ Q from ⟨le_max_left _ _, le_rfl⟩))
      rw [complex_inner_exp] at hle'
      linarith [(div_le_iff₀ hcos).1 (le_max_right c ((M - c * sin θ + 1) / cos θ))]
    · let t : ℝ := max c ((M - c * cos θ + 1) / sin θ)
      have hle' := hM (mem_image_of_mem _ (show (⟨c, t⟩ : ℂ) ∈ Q from ⟨le_rfl, le_max_left _ _⟩))
      rw [complex_inner_exp] at hle'
      linarith [(div_le_iff₀ hsin).1 (le_max_right c ((M - c * cos θ + 1) / sin θ))]

private theorem intervalIntegrable_quadrant_integrand (c a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ if cos θ ≤ 0 ∧ sin θ ≤ 0 then c * (cos θ + sin θ) else 0)
      volume a b := by
  have hmeas : Measurable (fun θ : ℝ ↦ if cos θ ≤ 0 ∧ sin θ ≤ 0 then c * (cos θ + sin θ) else 0) :=
    Measurable.ite
      ((measurableSet_Iic.preimage continuous_cos.measurable).inter
        (measurableSet_Iic.preimage continuous_sin.measurable))
      (by fun_prop) measurable_const
  refine (intervalIntegrable_const (c := |c| * 2)).mono_fun' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (by linarith [abs_cos_le_one θ, abs_sin_le_one θ])) (abs_nonneg c)
  · rw [norm_zero]
    positivity

private theorem integral_realSupportFunction_exp_quadrant (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π),
      realSupportFunction {z : ℂ | c ≤ z.re ∧ c ≤ z.im} (Complex.exp (θ * Complex.I)) =
        -2 * c := by
  let f : ℝ → ℝ := fun θ ↦ if cos θ ≤ 0 ∧ sin θ ≤ 0 then c * (cos θ + sin θ) else 0
  simp_rw [realSupportFunction_quadrant_eq]
  have hI1 : ∫ θ in (0 : ℝ)..π, f θ = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le pi_pos.le (g := fun _ ↦ 0) fun θ hθ ↦ by
      simp [f, not_le.2 (sin_pos_of_pos_of_lt_pi hθ.left hθ.right)],
      intervalIntegral.integral_zero]
  have hI2 : ∫ θ in π..(3 * π / 2), f θ = -2 * c := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith [pi_pos])
      (g := fun θ ↦ c * (cos θ + sin θ)) fun θ hθ ↦ by
        have hcos : cos θ ≤ 0 := by
          simpa [cos_sub_pi] using neg_nonpos.2 (cos_nonneg_of_mem_Icc (x := θ - π)
            ⟨by linarith [hθ.left, pi_pos], by linarith [hθ.right]⟩)
        have hsin : sin θ ≤ 0 := by
          simpa [sin_sub_pi] using neg_nonpos.2 (sin_nonneg_of_nonneg_of_le_pi (x := θ - π)
            (by linarith [hθ.left]) (by linarith [hθ.right, pi_pos]))
        simp [f, hcos, hsin],
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (continuous_cos.intervalIntegrable _ _)
        (continuous_sin.intervalIntegrable _ _), integral_cos, integral_sin,
      show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, cos_add_pi, sin_pi_div_two,
      cos_pi_div_two, sin_pi, cos_pi]
    ring
  have hI3 : ∫ θ in (3 * π / 2)..(2 * π), f θ = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith [pi_pos]) (g := fun _ ↦ 0)
      fun θ hθ ↦ by
        have hcos : 0 < cos θ := by
          simpa [cos_two_pi_sub] using cos_pos_of_mem_Ioo (x := 2 * π - θ)
            ⟨by linarith [hθ.right, pi_pos], by linarith [hθ.left]⟩
        simp [f, not_le.2 hcos], intervalIntegral.integral_zero]
  have hint := intervalIntegrable_quadrant_integrand c
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 π) (hint π (2 * π)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint π (3 * π / 2))
      (hint (3 * π / 2) (2 * π)), hI1, hI2, hI3, zero_add, add_zero]

/-- Sharpness of `IsBounded K` in `Set.integral_realSupportFunction_exp_nonneg` and
`Set.integral_realSupportFunction_exp_vadd`: the unbounded shifted quadrant
`K = (1 + I) +ᵥ {z | 0 ≤ z.re ∧ 0 ≤ z.im}` has negative angular support integral `-2 < 0`
(and mean width `-2 / π < 0`), while the unshifted quadrant has integral `0`. -/
example :
    let K₀ : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im}
    let K₁ : Set ℂ := {z : ℂ | 1 ≤ z.re ∧ 1 ≤ z.im}
    (1 + Complex.I) +ᵥ K₀ = K₁ ∧
      (∫ θ in (0 : ℝ)..(2 * π), realSupportFunction K₁ (Complex.exp (θ * Complex.I)) < 0) ∧
      (∫ θ in (0 : ℝ)..(2 * π), realSupportFunction ((1 + Complex.I) +ᵥ K₀)
          (Complex.exp (θ * Complex.I)) ≠
        ∫ θ in (0 : ℝ)..(2 * π), realSupportFunction K₀ (Complex.exp (θ * Complex.I))) := by
  intro K₀ K₁
  have hvadd : (1 + Complex.I) +ᵥ K₀ = K₁ := by
    ext z
    simp only [mem_vadd_set, vadd_eq_add, mem_ofPred_eq, K₀, K₁]
    exact ⟨fun ⟨w, ⟨hw1, hw2⟩, h⟩ ↦ h ▸ ⟨by simp; linarith [hw1], by simp; linarith [hw2]⟩,
      fun ⟨hz1, hz2⟩ ↦ ⟨z - (1 + Complex.I), ⟨by simp; linarith [hz1], by simp; linarith [hz2]⟩,
        add_sub_cancel _ _⟩⟩
  have h0 := integral_realSupportFunction_exp_quadrant 0
  have h1 := integral_realSupportFunction_exp_quadrant 1
  refine ⟨hvadd, by simpa [K₁] using h1.trans_lt (by norm_num : (-2 : ℝ) * 1 < 0), ?_⟩
  rw [hvadd]
  simp [K₀, K₁, h0, h1]

private theorem realSupportFunction_parabola_eq {θ : ℝ} (hcos : cos θ < 0) :
    realSupportFunction {z : ℂ | z.im ^ 2 / 4 ≤ z.re} (Complex.exp (θ * Complex.I)) =
      sin θ ^ 2 / (-cos θ) := by
  set P : Set ℂ := {z : ℂ | z.im ^ 2 / 4 ≤ z.re}
  have hle_val (z : ℂ) (hz : z ∈ P) :
      ⟪z, Complex.exp (θ * Complex.I)⟫ ≤ sin θ ^ 2 / (-cos θ) := by
    rw [complex_inner_exp]
    have h1 : z.re * cos θ ≤ (z.im ^ 2 / 4) * cos θ := mul_le_mul_of_nonpos_right hz hcos.le
    have h2 : (z.im ^ 2 / 4) * cos θ + z.im * sin θ - sin θ ^ 2 / (-cos θ) =
        (cos θ / 4) * (z.im + 2 * sin θ / cos θ) ^ 2 := by field_simp [hcos.ne]; ring
    have h3 : (cos θ / 4) * (z.im + 2 * sin θ / cos θ) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hbdd : BddAbove ((fun x ↦ ⟪x, Complex.exp (θ * Complex.I)⟫) '' P) :=
    ⟨sin θ ^ 2 / (-cos θ), forall_mem_image.2 hle_val⟩
  let y : ℝ := -2 * sin θ / cos θ
  have hy_mem : (⟨y ^ 2 / 4, y⟩ : ℂ) ∈ P := by simp [P]
  refine le_antisymm ((realSupportFunction_le_iff ⟨_, hy_mem⟩ hbdd).2 hle_val) ?_
  have hlow := le_realSupportFunction hy_mem hbdd
  rw [complex_inner_exp] at hlow
  have heq : y ^ 2 / 4 * cos θ + y * sin θ = sin θ ^ 2 / (-cos θ) := by
    dsimp only [y]
    field_simp [hcos.ne]
    ring
  linarith

private theorem half_inv_le_realSupportFunction_parabola {θ : ℝ}
    (hθ : θ ∈ Ioc (π / 2) (3 * π / 4)) :
    ‖(1 / 2 : ℝ) * (θ - π / 2)⁻¹‖ ≤
      ‖realSupportFunction {z : ℂ | z.im ^ 2 / 4 ≤ z.re} (Complex.exp (θ * Complex.I))‖ := by
  have hcos : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ.left (by linarith [hθ.right, pi_pos])
  rw [realSupportFunction_parabola_eq hcos, Real.norm_eq_abs, Real.norm_eq_abs]
  have ht0 : 0 < θ - π / 2 := sub_pos.2 hθ.left
  have hnegcos : -cos θ = sin (θ - π / 2) := by rw [sin_sub_pi_div_two]
  have hsin_pos : 0 < sin (θ - π / 2) :=
    sin_pos_of_pos_of_lt_pi ht0 (by linarith [hθ.right, pi_pos])
  have hcos_ge : √2 / 2 ≤ cos (θ - π / 2) := by
    rw [← cos_pi_div_four]
    exact cos_le_cos_of_nonneg_of_le_pi ht0.le (by linarith [pi_pos]) (by linarith [hθ.right])
  have hsq_ge : (1 / 2 : ℝ) ≤ sin θ ^ 2 := by
    rw [← cos_sub_pi_div_two]
    have h := pow_le_pow_left₀ (by positivity) hcos_ge 2
    rw [div_pow, sq_sqrt two_pos.le] at h
    linarith
  rw [hnegcos, abs_of_pos (mul_pos (by norm_num) (inv_pos.2 ht0)),
    abs_of_nonneg (div_nonneg (sq_nonneg _) hsin_pos.le), div_eq_mul_inv]
  exact mul_le_mul hsq_ge (inv_anti₀ hsin_pos (sin_lt ht0).le) (inv_nonneg.2 ht0.le) (sq_nonneg _)

/-- Sharpness of `IsBounded K` in `Set.intervalIntegrable_realSupportFunction_exp` and
`Set.intervalIntegrable_widthFunction_exp`: for the unbounded convex parabola
`P = {z : ℂ | z.im ^ 2 / 4 ≤ z.re}`, `h_P(exp (θ * I)) = sin θ ^ 2 / (-cos θ)` on
`(π / 2, 3 * π / 4]` and fails to be interval integrable on `[0, 2 * π]`. -/
example :
    ¬ IntervalIntegrable
        (fun θ : ℝ ↦ realSupportFunction {z : ℂ | z.im ^ 2 / 4 ≤ z.re}
          (Complex.exp (θ * Complex.I))) volume 0 (2 * π) := by
  intro hint
  have hsub : IntervalIntegrable
      (fun θ : ℝ ↦ realSupportFunction {z : ℂ | z.im ^ 2 / 4 ≤ z.re}
        (Complex.exp (θ * Complex.I))) volume (π / 2) (3 * π / 4) :=
    hint.mono_set (by
      rw [uIcc_of_le (by linarith [pi_pos]), uIcc_of_le two_pi_pos.le]
      exact Icc_subset_Icc (by positivity) (by linarith [pi_pos]))
  have hdom : IntervalIntegrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * (θ - π / 2)⁻¹)
      volume (π / 2) (3 * π / 4) := by
    refine hsub.mono_fun (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hmem
    rw [uIoc_of_le (by linarith [pi_pos])] at hmem
    exact half_inv_le_realSupportFunction_parabola hmem
  have h3 : IntervalIntegrable (fun θ : ℝ ↦ (θ - π / 2)⁻¹) volume (π / 2) (3 * π / 4) := by
    simpa [← mul_assoc] using hdom.const_mul 2
  have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 (π / 4) := by
    simpa [show 3 * π / 4 - π / 2 = π / 4 by ring] using h3.comp_add_right (π / 2)
  rcases (intervalIntegrable_inv_iff (a := 0) (b := π / 4)).1 hinv with h0 | hmem
  · linarith [pi_pos]
  · exact hmem left_mem_uIcc

/-- Sharpness of `0 ≤ r` in `Set.integral_realSupportFunction_exp_closedBall`: for `r = -1`, the
closed ball is empty with integral `0 ≠ 2 * π * (-1)`. -/
example :
    ∫ θ in (0 : ℝ)..(2 * π),
      realSupportFunction (closedBall (0 : ℂ) (-1)) (Complex.exp (θ * Complex.I)) ≠
        2 * π * (-1) := by
  rw [closedBall_eq_empty.2 (by norm_num)]
  simp only [realSupportFunction_empty, intervalIntegral.integral_zero]
  linarith [pi_pos]

/-- Sharpness of `x₁ ≤ x₂` in `Set.meanWidth_reProdIm_Icc` and
`Set.integral_realSupportFunction_exp_reProdIm_Icc`: when `x₁ = 2 > 0 = x₂`, the rectangle is empty
with mean width `0 ≠ (2 / π) * ((0 - 2) + (1 - 0))`. -/
example :
    meanWidth (Complex.reProdIm (Icc (2 : ℝ) 0) (Icc (0 : ℝ) 1)) ≠
      (2 / π) * ((0 - 2) + (1 - 0)) := by
  have hempty : Complex.reProdIm (Icc (2 : ℝ) 0) (Icc (0 : ℝ) 1) = ∅ := by
    rw [Icc_eq_empty_of_lt (by norm_num : (0 : ℝ) < 2)]
    simp [Complex.reProdIm]
  rw [hempty, meanWidth_empty]
  have : 0 < 2 / π := div_pos two_pos pi_pos
  linarith

/-- Sharpness of constant width along `[0, π]` in `Set.meanWidth_eq_of_widthFunction_exp_eq`:
the segment `[0, 1]` has width `1` at `θ = 0`, yet `meanWidth = 2 / π ≠ 1`. -/
example :
    widthFunction (segment ℝ (0 : ℂ) 1) (Complex.exp ((0 : ℝ) * Complex.I)) = 1 ∧
      meanWidth (segment ℝ (0 : ℂ) 1) ≠ 1 := by
  refine ⟨by simp, fun h ↦ ?_⟩
  rw [meanWidth_segment, Complex.finrank_real_complex, sphereAbsMean_two] at h
  simp only [zero_sub, norm_neg, norm_one, mul_one] at h
  have := congrArg (· * π) h
  field_simp [pi_ne_zero] at this
  linarith [pi_gt_three]

end Examples

end Set
