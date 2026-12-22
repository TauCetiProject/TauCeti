/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.Complex.VerticalStrip.Disk
public import TauCeti.Analysis.Complex.VerticalStrip.PoissonKernel.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Cayley
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Circle averages as strip Poisson integrals

For `0 < θ < 1` the map `TauCeti.Complex.HadamardThreeLines.stripToDisk θ` sends the strip
`0 ≤ re z ≤ 1` into the closed unit disc, `θ` to the centre and the two boundary lines into the
unit circle. This file proves that it carries the strip Poisson kernels seen from `θ` to normalized
arc length on the circle: for every `φ` integrable on the unit circle,

`⨍ φ = ∫ P(θ, t) φ (stripToDisk θ (t i)) dt + ∫ P(1 - θ, t) φ (stripToDisk θ (1 + t i)) dt`,

where `⨍ φ` is the average of `φ` over the unit circle and `P` is
`TauCeti.Complex.HadamardThreeLines.stripPoissonKernel`
(`TauCeti.Complex.HadamardThreeLines.circleAverage_eq_stripPoisson_integrals`). Through it, the
harmonic-majorant bound for the complex interpolation method, which is stated with circle averages
of majorants of the logarithmic boundary norms, becomes a bound by their Poisson integrals along the
two boundary lines.

## The argument

Write `c = cos (π θ)` and `s = sin (π θ)`. On the line `re z = 0` the value `exp (π i z)` is the
positive number `exp (-π t)` at `z = t i`, and on `re z = 1` it is `-exp (-π t)`. For a real `r`,
`(r - exp (π i θ)) / (r - exp (-π i θ)) = (x - i) / (x + i)` with `x = (r - c) / s`, so both lines
are sent to boundary points `(x - i) / (x + i)` of the Cayley transform, the line `re z = 0` onto
`x > -c / s` and the line `re z = 1` onto `x < -c / s`. The Cayley change of variables
`TauCeti.circleAverage_eq_integral_upperHalfPlanePoissonKernel_smul` writes `⨍ φ` as the integral
of `φ ((x - i) / (x + i))` against the density `1 / (π (1 + x ^ 2))`, and the substitutions
`x = (± exp (-π t) - c) / s` on the two half-lines carry that density to `P(θ, t)` and
`P(1 - θ, t)`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.3, pp. 93–94.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Lemma C.2.9.
-/

public section

open Complex MeasureTheory Set
open Real (circleAverage)
open scoped ComplexConjugate Real

namespace TauCeti.Complex.HadamardThreeLines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : ℝ}

/-- The coordinate `x = (σ exp (-π t) - cos (π θ)) / sin (π θ)` on the real line of the boundary
point of the strip at height `t`, on the line `re z = 0` for `σ = 1` and on `re z = 1` for
`σ = -1`. -/
private noncomputable def boundaryCoord (θ σ t : ℝ) : ℝ :=
  (σ * Real.exp (-(π * t)) - Real.cos (π * θ)) / Real.sin (π * θ)

/-- For real `r`, `(r - exp (π i θ)) / (r - exp (-π i θ))` is the Cayley boundary point
`(x - i) / (x + i)` of `x = (r - cos (π θ)) / sin (π θ)`. -/
private theorem ofReal_sub_div_ofReal_sub_conj (hθ : θ ∈ Ioo 0 1) (r : ℝ) :
    ((r : ℂ) - exp (π * I * θ)) / ((r : ℂ) - conj (exp (π * I * θ))) =
      (((r - Real.cos (π * θ)) / Real.sin (π * θ) : ℝ) - I) /
        (((r - Real.cos (π * θ)) / Real.sin (π * θ) : ℝ) + I) := by
  have hs := (sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2).ne'
  rw [show (π : ℂ) * I * θ = ((π * θ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin]
  generalize Real.cos (π * θ) = c
  generalize Real.sin (π * θ) = s at hs ⊢
  have h₁ : (r : ℂ) - (c - s * I) ≠ 0 := fun h ↦ hs <| by simpa using congrArg im h
  have h₂ : (((r - c) / s : ℝ) : ℂ) + I ≠ 0 := fun h ↦ by simpa using congrArg im h
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  rw [map_add, map_mul, conj_ofReal, conj_ofReal, conj_I, mul_neg, ← sub_eq_add_neg,
    div_eq_div_iff h₁ h₂]
  push_cast
  field_simp
  ring

/-- On the line `re z = 0`, `stripToDisk θ` is the Cayley boundary point of `boundaryCoord θ 1`. -/
private theorem stripToDisk_mul_I_eq (hθ : θ ∈ Ioo 0 1) (t : ℝ) :
    stripToDisk θ (t * I) = ((boundaryCoord θ 1 t : ℂ) - I) / ((boundaryCoord θ 1 t : ℂ) + I) := by
  have h : exp (π * I * (t * I)) = ((1 * Real.exp (-(π * t)) : ℝ) : ℂ) := by
    rw [one_mul, ofReal_exp]
    congr 1
    push_cast
    linear_combination (π * t : ℂ) * I_sq
  rw [stripToDisk_def, h, ofReal_sub_div_ofReal_sub_conj hθ, boundaryCoord]

/-- On the line `re z = 1`, `stripToDisk θ` is the Cayley boundary point of
`boundaryCoord θ (-1)`. -/
private theorem stripToDisk_one_add_mul_I_eq (hθ : θ ∈ Ioo 0 1) (t : ℝ) :
    stripToDisk θ (1 + t * I) =
      ((boundaryCoord θ (-1) t : ℂ) - I) / ((boundaryCoord θ (-1) t : ℂ) + I) := by
  have h : exp (π * I * (1 + t * I)) = ((-1 * Real.exp (-(π * t)) : ℝ) : ℂ) := by
    rw [show (π : ℂ) * I * (1 + t * I) = π * I + ((-(π * t) : ℝ) : ℂ) by
        push_cast; linear_combination (π * t : ℂ) * I_sq,
      exp_add, exp_pi_mul_I, ← ofReal_exp]
    push_cast
    ring
  rw [stripToDisk_def, h, ofReal_sub_div_ofReal_sub_conj hθ, boundaryCoord]

private theorem hasDerivAt_boundaryCoord (θ σ t : ℝ) :
    HasDerivAt (boundaryCoord θ σ) (-(σ * π * Real.exp (-(π * t))) / Real.sin (π * θ)) t := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -(π * t)) (-π) t := by
    simpa using (hasDerivAt_id t).const_mul (-π)
  have h := ((hlin.exp.const_mul σ).sub_const (Real.cos (π * θ))).div_const (Real.sin (π * θ))
  rw [show boundaryCoord θ σ = fun t ↦ (σ * Real.exp (-(π * t)) - Real.cos (π * θ)) /
      Real.sin (π * θ) from funext fun t ↦ by rw [boundaryCoord]]
  convert h using 1
  ring

private theorem injective_boundaryCoord (hθ : θ ∈ Ioo 0 1) {σ : ℝ} (hσ : σ ≠ 0) :
    Function.Injective (boundaryCoord θ σ) := fun t₁ t₂ h ↦ by
  have hs := (sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2).ne'
  simp only [boundaryCoord] at h
  field_simp at h
  have he : Real.exp (-(π * t₁)) = Real.exp (-(π * t₂)) := mul_left_cancel₀ hσ (by linarith)
  exact mul_left_cancel₀ Real.pi_pos.ne' (neg_injective (Real.exp_injective he))

/-- For `σ = ±1`, `x` is a value of `boundaryCoord θ σ` exactly when
`σ (sin (π θ) x + cos (π θ))`, the value of `exp (-π t)` it requires, is positive. -/
private theorem mem_range_boundaryCoord (hθ : θ ∈ Ioo 0 1) {σ : ℝ} (hσ : |σ| = 1) (x : ℝ) :
    x ∈ range (boundaryCoord θ σ) ↔ 0 < σ * (Real.sin (π * θ) * x + Real.cos (π * θ)) := by
  have hs := (sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2).ne'
  have hσ₂ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  constructor
  · rintro ⟨t, rfl⟩
    have h : σ * (Real.sin (π * θ) * boundaryCoord θ σ t + Real.cos (π * θ)) =
        Real.exp (-(π * t)) := by
      simp only [boundaryCoord]
      field_simp
      linear_combination Real.exp (-(π * t)) * hσ₂
    exact h ▸ Real.exp_pos _
  · intro hx
    refine ⟨-Real.log (σ * (Real.sin (π * θ) * x + Real.cos (π * θ))) / π, ?_⟩
    have hlog : -(π * (-Real.log (σ * (Real.sin (π * θ) * x + Real.cos (π * θ))) / π)) =
        Real.log (σ * (Real.sin (π * θ) * x + Real.cos (π * θ))) := by
      field_simp [Real.pi_pos.ne']
    simp only [boundaryCoord, hlog, Real.exp_log hx]
    field_simp
    linear_combination (Real.sin (π * θ) * x + Real.cos (π * θ)) * hσ₂

/-- The line `re z = 0` is sent onto the half-line `x > -cos (π θ) / sin (π θ)`. -/
private theorem range_boundaryCoord_one (hθ : θ ∈ Ioo 0 1) :
    range (boundaryCoord θ 1) = Ioi (-Real.cos (π * θ) / Real.sin (π * θ)) := by
  ext x
  rw [mem_range_boundaryCoord hθ abs_one, one_mul, mem_Ioi,
    div_lt_iff₀ (sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2)]
  constructor <;> intro h <;> linarith

/-- The line `re z = 1` is sent onto the half-line `x < -cos (π θ) / sin (π θ)`. -/
private theorem range_boundaryCoord_neg_one (hθ : θ ∈ Ioo 0 1) :
    range (boundaryCoord θ (-1)) = Iio (-Real.cos (π * θ) / Real.sin (π * θ)) := by
  ext x
  rw [mem_range_boundaryCoord hθ (by simp), neg_one_mul, mem_Iio,
    lt_div_iff₀ (sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2)]
  constructor <;> intro h <;> linarith

/-- The algebra behind `abs_deriv_mul_upperHalfPlanePoissonKernel`, with `e = exp (-π t)`,
`c = cos (π θ)`, `s = sin (π θ)` and `p = π`: both sides are `e s / (e ^ 2 + 1 - 2 σ e c)`. -/
private theorem mul_div_mul_one_add_sq_inv {e s c σ p : ℝ} (he : 0 < e) (hs : 0 < s) (hp : 0 < p)
    (hσ : σ ^ 2 = 1) (hsc : s ^ 2 + c ^ 2 = 1) :
    p * e / s * (p * (1 + ((σ * e - c) / s) ^ 2))⁻¹ = s / (2 * ((e⁻¹ + e) / 2 - σ * c)) := by
  have h₁ : s ^ 2 + (σ * e - c) ^ 2 = e ^ 2 + 1 - 2 * σ * e * c := by
    linear_combination e ^ 2 * hσ + hsc
  have h₂ : 2 * ((e⁻¹ + e) / 2 - σ * c) = (e ^ 2 + 1 - 2 * σ * e * c) / e := by
    field_simp
    ring
  rw [h₂, div_pow, one_add_div (pow_ne_zero 2 hs.ne'), h₁]
  field_simp

/-- The Jacobian of `boundaryCoord θ σ`, `σ = ±1`, carries the Poisson density `1 / (π (1 + x²))`
of the upper half-plane at `i` to the strip density
`sin (π θ) / (2 (cosh (π t) - σ cos (π θ)))`. -/
private theorem abs_deriv_mul_upperHalfPlanePoissonKernel (hθ : θ ∈ Ioo 0 1) {σ : ℝ}
    (hσ : |σ| = 1) (t : ℝ) :
    |-(σ * π * Real.exp (-(π * t))) / Real.sin (π * θ)| *
        upperHalfPlanePoissonKernel I (boundaryCoord θ σ t) =
      Real.sin (π * θ) / (2 * (Real.cosh (π * t) - σ * Real.cos (π * θ))) := by
  have hs := sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2
  simp only [abs_div, abs_neg, abs_mul, hσ, abs_of_pos Real.pi_pos, abs_of_pos (Real.exp_pos _),
    abs_of_pos hs, one_mul, upperHalfPlanePoissonKernel_I, boundaryCoord, Real.cosh_eq]
  rw [show Real.exp (π * t) = (Real.exp (-(π * t)))⁻¹ by rw [Real.exp_neg, inv_inv]]
  exact mul_div_mul_one_add_sq_inv (Real.exp_pos _) hs Real.pi_pos
    (by rw [← sq_abs, hσ, one_pow]) (Real.sin_sq_add_cos_sq _)

/-- The substitution `x = boundaryCoord θ σ t`, `σ = ±1`, in the Cayley form of the circle
average, on the half-line swept out by one boundary line of the strip. -/
private theorem setIntegral_range_boundaryCoord (hθ : θ ∈ Ioo 0 1) {σ : ℝ} (hσ : |σ| = 1)
    (φ : ℂ → E) :
    ∫ x in range (boundaryCoord θ σ),
        upperHalfPlanePoissonKernel I x • φ (((x : ℂ) - I) / ((x : ℂ) + I)) =
      ∫ t : ℝ, (Real.sin (π * θ) / (2 * (Real.cosh (π * t) - σ * Real.cos (π * θ)))) •
        φ (((boundaryCoord θ σ t : ℂ) - I) / ((boundaryCoord θ σ t : ℂ) + I)) := by
  have hσ₀ : σ ≠ 0 := by
    rintro rfl
    norm_num at hσ
  rw [← image_univ, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ ↦ (hasDerivAt_boundaryCoord θ σ t).hasDerivWithinAt)
    (injective_boundaryCoord hθ hσ₀).injOn, Measure.restrict_univ]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_smul, abs_deriv_mul_upperHalfPlanePoissonKernel hθ hσ]

/-- **Circle averages as strip Poisson integrals.** For `0 < θ < 1` and `φ` integrable on the unit
circle, the average of `φ` over the unit circle is the sum of the integrals of
`φ ∘ stripToDisk θ` along the two boundary lines of the strip against the Poisson kernels
`P(θ, ·)` and `P(1 - θ, ·)` of the strip seen from `θ`. -/
theorem circleAverage_eq_stripPoisson_integrals (hθ : θ ∈ Ioo 0 1) {φ : ℂ → E}
    (hφ : CircleIntegrable φ 0 1) :
    circleAverage φ 0 1 =
      (∫ t : ℝ, stripPoissonKernel θ t • φ (stripToDisk θ (t * I))) +
        ∫ t : ℝ, stripPoissonKernel (1 - θ) t • φ (stripToDisk θ (1 + t * I)) := by
  -- Pass to the Cayley integral over the real line and split it at `-cot (π θ)`, the image of
  -- the upper end of the strip; the two half-lines are swept out by the two boundary lines.
  rw [circleAverage_eq_integral_upperHalfPlanePoissonKernel_smul,
    ← integral_add_compl measurableSet_Ioi
      (integrable_upperHalfPlanePoissonKernel_smul_of_circleIntegrable hφ),
    compl_Ioi, integral_Iic_eq_integral_Iio, ← range_boundaryCoord_one hθ,
    ← range_boundaryCoord_neg_one hθ, setIntegral_range_boundaryCoord hθ abs_one,
    setIntegral_range_boundaryCoord hθ (by simp)]
  congr 1 <;> refine integral_congr_ae (.of_forall fun t ↦ ?_) <;> dsimp only
  · rw [stripPoissonKernel_def, one_mul, stripToDisk_mul_I_eq hθ]
  · rw [stripPoissonKernel_one_sub, neg_one_mul, sub_neg_eq_add, stripToDisk_one_add_mul_I_eq hθ]

end TauCeti.Complex.HadamardThreeLines
