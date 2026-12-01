/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.Complex.VerticalStrip.UnitDisc
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Poisson kernels and probability measures of the vertical strip

Pulling normalized arc length on `sphere 0 1` back along `TauCeti.stripToUnitDisc θ` for
`0 < θ < 1` gives the strip Poisson kernels `stripPoissonKernel₀ θ` (total mass `1 - θ`) and
`stripPoissonKernel₁ θ` (total mass `θ`), the probability measures `stripPoissonMeasure₀ θ` and
`stripPoissonMeasure₁ θ`, arc pullback identities on `(0, 2πθ)` and `(2πθ, 2π)`, and the
whole-circle formula `circleAverage_eq_integral_stripPoissonKernel_smul_add`.

## Main declarations

* `TauCeti.stripPoissonKernel₀`, `TauCeti.stripPoissonKernel₁`: the left- and right-boundary Poisson
  kernels of the unit vertical strip.
* `TauCeti.stripPoissonMeasure₀`, `TauCeti.stripPoissonMeasure₁`,
  `TauCeti.stripPoissonMeasure₀_apply`, `TauCeti.stripPoissonMeasure₁_apply`,
  `TauCeti.integrable_stripPoissonMeasure₀_iff`, `TauCeti.integrable_stripPoissonMeasure₁_iff`,
  `TauCeti.integral_stripPoissonMeasure₀`, `TauCeti.integral_stripPoissonMeasure₁`: the normalized
  strip Poisson measures and their integrability and integration formulas for `0 < θ < 1`.
* `TauCeti.hasDerivAt_rightBoundaryAngle`, `TauCeti.hasDerivAt_leftBoundaryAngle`: derivatives of
  the strip boundary angle parametrizations in terms of the strip Poisson kernels.
* `TauCeti.integrableOn_circleMap_Ioo_iff_integrable_stripPoissonKernel₁_smul`,
  `TauCeti.setIntegral_circleMap_Ioo_eq_stripPoissonKernel₁_smul`,
  `TauCeti.integrableOn_circleMap_Ioo_iff_integrable_stripPoissonKernel₀_smul`,
  `TauCeti.setIntegral_circleMap_Ioo_eq_stripPoissonKernel₀_smul`: single-arc integrability and
  change-of-variables formulas for `0 < θ < 1`.
* `TauCeti.circleIntegrable_iff_integrable_stripPoissonKernel_smul` and
  `TauCeti.circleAverage_eq_integral_stripPoissonKernel_smul_add`: whole-circle integrability and
  change of variables for `0 < θ < 1`.

## References

* I. I. Hirschman, *A convexity theorem for certain groups of transformations*, J. Analyse Math.
  **2** (1952), 209–218.
* A.-P. Calderón, *Intermediate spaces and interpolation, the complex method*, Studia Math. **24**
  (1964), 113–190, §9.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976, Lemma 4.3.2.
-/

public noncomputable section

open Complex
open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

namespace TauCeti

/-! ### Strip Poisson kernels -/

/-- The left-boundary Poisson kernel of the vertical strip `0 ≤ re z ≤ 1` at `z = θ ∈ (0, 1)`. -/
def stripPoissonKernel₀ (θ t : ℝ) : ℝ :=
  Real.sin (π * θ) / (2 * (Real.cosh (π * t) - Real.cos (π * θ)))

/-- Explicit formula for `stripPoissonKernel₀`. -/
theorem stripPoissonKernel₀_def (θ t : ℝ) : stripPoissonKernel₀ θ t =
    Real.sin (π * θ) / (2 * (Real.cosh (π * t) - Real.cos (π * θ))) := (rfl)

/-- The right-boundary Poisson kernel of the vertical strip `0 ≤ re z ≤ 1` at `z = θ ∈ (0, 1)`. -/
def stripPoissonKernel₁ (θ t : ℝ) : ℝ :=
  Real.sin (π * θ) / (2 * (Real.cosh (π * t) + Real.cos (π * θ)))

/-- Explicit formula for `stripPoissonKernel₁`. -/
theorem stripPoissonKernel₁_def (θ t : ℝ) : stripPoissonKernel₁ θ t =
    Real.sin (π * θ) / (2 * (Real.cosh (π * t) + Real.cos (π * θ))) := (rfl)

/-- Replacing `θ` by `1 - θ` exchanges the two strip Poisson kernels. -/
theorem stripPoissonKernel₀_eq_stripPoissonKernel₁_one_sub (θ t : ℝ) :
    stripPoissonKernel₀ θ t = stripPoissonKernel₁ (1 - θ) t := by
  rw [stripPoissonKernel₀, stripPoissonKernel₁, mul_sub π 1 θ, mul_one,
    Real.sin_pi_sub, Real.cos_pi_sub]; ring

/-- Replacing `θ` by `1 - θ` exchanges the two strip Poisson kernels. -/
theorem stripPoissonKernel₁_eq_stripPoissonKernel₀_one_sub (θ t : ℝ) :
    stripPoissonKernel₁ θ t = stripPoissonKernel₀ (1 - θ) t := by
  rw [stripPoissonKernel₀_eq_stripPoissonKernel₁_one_sub, sub_sub_cancel]

/-- `stripPoissonKernel₀ θ` is an even function of `t`. -/
@[simp]
theorem stripPoissonKernel₀_neg (θ t : ℝ) : stripPoissonKernel₀ θ (-t) = stripPoissonKernel₀ θ t :=
  by simp [stripPoissonKernel₀, mul_neg, Real.cosh_neg]

/-- `stripPoissonKernel₁ θ` is an even function of `t`. -/
@[simp]
theorem stripPoissonKernel₁_neg (θ t : ℝ) : stripPoissonKernel₁ θ (-t) = stripPoissonKernel₁ θ t :=
  by simp [stripPoissonKernel₁, mul_neg, Real.cosh_neg]

private theorem cosh_add_cos_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (t : ℝ) :
    0 < Real.cosh (π * t) + Real.cos (π * θ) :=
  have hcos : -1 < Real.cos (π * θ) := Real.cos_pi ▸ Real.strictAntiOn_cos
    ⟨by nlinarith [pi_pos, hθ.1], by nlinarith [pi_pos, hθ.2]⟩ ⟨pi_pos.le, le_rfl⟩
    (by nlinarith [pi_pos, hθ.2])
  by linarith [Real.one_le_cosh (π * t)]

/-- For `0 < θ < 1`, `stripPoissonKernel₁ θ` is strictly positive everywhere. -/
theorem stripPoissonKernel₁_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (t : ℝ) : 0 < stripPoissonKernel₁ θ t :=
  div_pos (sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2) (mul_pos two_pos (cosh_add_cos_pos hθ t))

/-- For `0 < θ < 1`, `stripPoissonKernel₀ θ` is strictly positive everywhere. -/
theorem stripPoissonKernel₀_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (t : ℝ) : 0 < stripPoissonKernel₀ θ t :=
  stripPoissonKernel₀_eq_stripPoissonKernel₁_one_sub θ t ▸
    stripPoissonKernel₁_pos (sub_mem_Ioo_zero_iff_right.2 hθ) t

/-- For `0 < θ < 1`, `stripPoissonKernel₁ θ` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_stripPoissonKernel₁ {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Continuous (stripPoissonKernel₁ θ) :=
  continuous_const.div (by fun_prop) fun t ↦ (mul_pos two_pos (cosh_add_cos_pos hθ t)).ne'

/-- For `0 < θ < 1`, `stripPoissonKernel₀ θ` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_stripPoissonKernel₀ {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Continuous (stripPoissonKernel₀ θ) :=
  funext (stripPoissonKernel₀_eq_stripPoissonKernel₁_one_sub θ) ▸
    continuous_stripPoissonKernel₁ (sub_mem_Ioo_zero_iff_right.2 hθ)

/-! ### Boundary angle derivatives and single-arc pullbacks -/

/-- For `0 < θ < 1`, the derivative of `rightBoundaryAngle θ` at `t` is
`2 * π * stripPoissonKernel₁ θ t`. -/
theorem hasDerivAt_rightBoundaryAngle {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (t : ℝ) :
    HasDerivAt (rightBoundaryAngle θ) (2 * π * stripPoissonKernel₁ θ t) t := by
  set s := Real.sin (π * θ); set c := Real.cos (π * θ)
  have hu := ((((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul (-π))).add_const
    c).div_const s).neg
  refine (((hasDerivAt_cayleyAngle _).comp t hu).congr_of_eventuallyEq (.of_forall fun x ↦ by
    simp [rightBoundaryAngle_def, s, c, neg_mul])).congr_deriv ?_
  have hs : s ≠ 0 := (sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2).ne'
  have hden : 0 < Real.cosh (π * t) + c := cosh_add_cos_pos hθ t
  have h1 : 1 + (-((Real.exp (-π * t) + c) / s)) ^ 2 ≠ 0 := by positivity
  rw [stripPoissonKernel₁]; dsimp only [s, c] at *
  simp only [id_eq, Function.comp_apply, Pi.neg_apply, neg_mul, mul_one] at *
  field_simp [hs, hden.ne', h1]
  rw [Real.cosh_eq, Real.exp_neg, Real.sin_sq]
  field_simp [Real.exp_ne_zero (π * t)]; ring

/-- For `0 < θ < 1`, the derivative of `leftBoundaryAngle θ` at `t` is
`-(2 * π * stripPoissonKernel₀ θ t)`. -/
theorem hasDerivAt_leftBoundaryAngle {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (t : ℝ) :
    HasDerivAt (leftBoundaryAngle θ) (-(2 * π * stripPoissonKernel₀ θ t)) t := by
  rw [funext (leftBoundaryAngle_def θ), stripPoissonKernel₀_eq_stripPoissonKernel₁_one_sub]
  exact (hasDerivAt_rightBoundaryAngle (sub_mem_Ioo_zero_iff_right.2 hθ) t).const_sub (2 * π)

private theorem boundary_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g d k : ℝ → ℝ} {b : ℝ → ℂ} {s : Set ℝ} (ψ : ℂ → E)
    (hrange : range g = s) (hinj : Function.Injective g)
    (hd : ∀ t, HasDerivAt g (d t) t) (habs : ∀ t, |d t| = 2 * π * k t)
    (hb : ∀ t, circleMap 0 1 (g t) = b t) :
    (IntegrableOn (fun φ ↦ ψ (circleMap 0 1 φ)) s ↔ Integrable (fun t ↦ k t • ψ (b t))) ∧
      (∫ φ in s, ψ (circleMap 0 1 φ)) = (2 * π) • ∫ t, k t • ψ (b t) := by
  have hsmul : (fun t ↦ |d t| • ψ (circleMap 0 1 (g t))) =
      fun t ↦ (2 * π) • (k t • ψ (b t)) :=
    funext fun t ↦ by rw [habs, hb, mul_smul]
  refine ⟨?_, ?_⟩
  · rw [← hrange, ← image_univ, integrableOn_image_iff_integrableOn_abs_deriv_smul .univ
      (fun t _ ↦ (hd t).hasDerivWithinAt) hinj.injOn, integrableOn_univ, hsmul]
    exact integrable_smul_iff two_pi_pos.ne' _
  · rw [← hrange, ← image_univ, integral_image_eq_integral_abs_deriv_smul .univ
      (fun t _ ↦ (hd t).hasDerivWithinAt) hinj.injOn, setIntegral_univ, ← integral_smul]
    exact integral_congr_ae (.of_forall (congr_fun hsmul))

private theorem rightBoundary_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (ψ : ℂ → E) :
    (IntegrableOn (fun φ ↦ ψ (circleMap 0 1 φ)) (Ioo 0 (2 * π * θ)) ↔
      Integrable (fun t ↦ stripPoissonKernel₁ θ t • ψ (stripToUnitDisc θ (1 + t * I)))) ∧
      (∫ φ in Ioo 0 (2 * π * θ), ψ (circleMap 0 1 φ)) =
        (2 * π) • ∫ t, stripPoissonKernel₁ θ t • ψ (stripToUnitDisc θ (1 + t * I)) :=
  boundary_pullback ψ (range_rightBoundaryAngle hθ)
    (strictMono_rightBoundaryAngle hθ).injective (hasDerivAt_rightBoundaryAngle hθ)
    (fun t ↦ abs_of_pos (mul_pos two_pi_pos (stripPoissonKernel₁_pos hθ t)))
    (circleMap_rightBoundaryAngle hθ)

private theorem leftBoundary_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (ψ : ℂ → E) :
    (IntegrableOn (fun φ ↦ ψ (circleMap 0 1 φ)) (Ioo (2 * π * θ) (2 * π)) ↔
      Integrable (fun t ↦ stripPoissonKernel₀ θ t • ψ (stripToUnitDisc θ (t * I)))) ∧
      (∫ φ in Ioo (2 * π * θ) (2 * π), ψ (circleMap 0 1 φ)) =
        (2 * π) • ∫ t, stripPoissonKernel₀ θ t • ψ (stripToUnitDisc θ (t * I)) :=
  boundary_pullback ψ (range_leftBoundaryAngle hθ)
    (strictAnti_leftBoundaryAngle hθ).injective (hasDerivAt_leftBoundaryAngle hθ)
    (fun t ↦ (abs_neg _).trans (abs_of_pos (mul_pos two_pi_pos (stripPoissonKernel₀_pos hθ t))))
    (circleMap_leftBoundaryAngle hθ)

/-- For `0 < θ < 1`, integrability of `φ ↦ ψ (circleMap 0 1 φ)` on the right-boundary angle
interval `(0, 2πθ)` is equivalent to integrability against `stripPoissonKernel₁ θ` along the
right boundary line `1 + t * I`. -/
theorem integrableOn_circleMap_Ioo_iff_integrable_stripPoissonKernel₁_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (ψ : ℂ → E) :
    IntegrableOn (fun φ ↦ ψ (circleMap 0 1 φ)) (Ioo 0 (2 * π * θ)) ↔
      Integrable (fun t ↦ stripPoissonKernel₁ θ t • ψ (stripToUnitDisc θ (1 + t * I))) :=
  (rightBoundary_pullback hθ ψ).1

/-- For `0 < θ < 1`, the integral of `φ ↦ ψ (circleMap 0 1 φ)` over `(0, 2πθ)` equals `2π` times
the integral against `stripPoissonKernel₁ θ` along the right boundary line `1 + t * I`. -/
theorem setIntegral_circleMap_Ioo_eq_stripPoissonKernel₁_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (ψ : ℂ → E) :
    (∫ φ in Ioo 0 (2 * π * θ), ψ (circleMap 0 1 φ)) =
      (2 * π) • ∫ t, stripPoissonKernel₁ θ t • ψ (stripToUnitDisc θ (1 + t * I)) :=
  (rightBoundary_pullback hθ ψ).2

/-- For `0 < θ < 1`, integrability of `φ ↦ ψ (circleMap 0 1 φ)` on the left-boundary angle
interval `(2πθ, 2π)` is equivalent to integrability against `stripPoissonKernel₀ θ` along the left
boundary line `t * I`. -/
theorem integrableOn_circleMap_Ioo_iff_integrable_stripPoissonKernel₀_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (ψ : ℂ → E) :
    IntegrableOn (fun φ ↦ ψ (circleMap 0 1 φ)) (Ioo (2 * π * θ) (2 * π)) ↔
      Integrable (fun t ↦ stripPoissonKernel₀ θ t • ψ (stripToUnitDisc θ (t * I))) :=
  (leftBoundary_pullback hθ ψ).1

/-- For `0 < θ < 1`, the integral of `φ ↦ ψ (circleMap 0 1 φ)` over `(2πθ, 2π)` equals `2π` times
the integral against `stripPoissonKernel₀ θ` along the left boundary line `t * I`. -/
theorem setIntegral_circleMap_Ioo_eq_stripPoissonKernel₀_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (ψ : ℂ → E) :
    (∫ φ in Ioo (2 * π * θ) (2 * π), ψ (circleMap 0 1 φ)) =
      (2 * π) • ∫ t, stripPoissonKernel₀ θ t • ψ (stripToUnitDisc θ (t * I)) :=
  (leftBoundary_pullback hθ ψ).2

/-! ### Kernel integrability, total mass, and strip Poisson measures -/

/-- For `0 < θ < 1`, the right-boundary strip Poisson kernel is integrable on `ℝ`. -/
theorem integrable_stripPoissonKernel₁ {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Integrable (stripPoissonKernel₁ θ) := by
  simpa using (integrableOn_circleMap_Ioo_iff_integrable_stripPoissonKernel₁_smul hθ
    (fun _ ↦ (1 : ℝ))).1 (integrableOn_const (hs := measure_Ioo_lt_top.ne))

/-- For `0 < θ < 1`, the left-boundary strip Poisson kernel is integrable on `ℝ`. -/
theorem integrable_stripPoissonKernel₀ {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Integrable (stripPoissonKernel₀ θ) :=
  funext (stripPoissonKernel₀_eq_stripPoissonKernel₁_one_sub θ) ▸
    integrable_stripPoissonKernel₁ (sub_mem_Ioo_zero_iff_right.2 hθ)

/-- For `0 < θ < 1`, the right-boundary strip Poisson kernel has total integral `θ` on `ℝ`. -/
@[simp]
theorem integral_stripPoissonKernel₁ {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ∫ t, stripPoissonKernel₁ θ t = θ := by
  have h := setIntegral_circleMap_Ioo_eq_stripPoissonKernel₁_smul hθ (fun _ ↦ (1 : ℝ))
  simp only [setIntegral_const, Real.volume_real_Ioo, sub_zero,
    max_eq_left (mul_nonneg two_pi_pos.le hθ.1.le), smul_eq_mul, mul_one] at h
  exact mul_left_cancel₀ two_pi_pos.ne' h.symm

/-- For `0 < θ < 1`, the left-boundary strip Poisson kernel has total integral `1 - θ` on `ℝ`. -/
@[simp]
theorem integral_stripPoissonKernel₀ {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ∫ t, stripPoissonKernel₀ θ t = 1 - θ := by
  simp_rw [stripPoissonKernel₀_eq_stripPoissonKernel₁_one_sub]
  exact integral_stripPoissonKernel₁ (sub_mem_Ioo_zero_iff_right.2 hθ)

/-- Left-boundary measure `(1 - θ)⁻¹ μ₀(θ, t) dt` on `ℝ`, a probability measure when
`0 < θ < 1`. -/
def stripPoissonMeasure₀ (θ : ℝ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal ((1 - θ)⁻¹ * stripPoissonKernel₀ θ t)

/-- Explicit formula for `stripPoissonMeasure₀`. -/
theorem stripPoissonMeasure₀_def (θ : ℝ) : stripPoissonMeasure₀ θ =
    volume.withDensity fun t ↦ ENNReal.ofReal ((1 - θ)⁻¹ * stripPoissonKernel₀ θ t) := (rfl)

/-- Evaluation of `stripPoissonMeasure₀ θ` on a measurable set. -/
theorem stripPoissonMeasure₀_apply (θ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    stripPoissonMeasure₀ θ s =
      ∫⁻ t in s, ENNReal.ofReal ((1 - θ)⁻¹ * stripPoissonKernel₀ θ t) :=
  withDensity_apply _ hs

/-- Right-boundary measure `θ⁻¹ μ₁(θ, t) dt` on `ℝ`, a probability measure when `0 < θ < 1`. -/
def stripPoissonMeasure₁ (θ : ℝ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (θ⁻¹ * stripPoissonKernel₁ θ t)

/-- Explicit formula for `stripPoissonMeasure₁`. -/
theorem stripPoissonMeasure₁_def (θ : ℝ) : stripPoissonMeasure₁ θ =
    volume.withDensity fun t ↦ ENNReal.ofReal (θ⁻¹ * stripPoissonKernel₁ θ t) := (rfl)

/-- Evaluation of `stripPoissonMeasure₁ θ` on a measurable set. -/
theorem stripPoissonMeasure₁_apply (θ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    stripPoissonMeasure₁ θ s =
      ∫⁻ t in s, ENNReal.ofReal (θ⁻¹ * stripPoissonKernel₁ θ t) :=
  withDensity_apply _ hs

/-- For every real `θ`, replacing `θ` by `1 - θ` exchanges the two strip Poisson measures. -/
theorem stripPoissonMeasure₀_eq_stripPoissonMeasure₁_one_sub (θ : ℝ) :
    stripPoissonMeasure₀ θ = stripPoissonMeasure₁ (1 - θ) := by
  simp_rw [stripPoissonMeasure₀, stripPoissonMeasure₁,
    stripPoissonKernel₀_eq_stripPoissonKernel₁_one_sub]

/-- For every real `θ`, replacing `θ` by `1 - θ` exchanges the two strip Poisson measures. -/
theorem stripPoissonMeasure₁_eq_stripPoissonMeasure₀_one_sub (θ : ℝ) :
    stripPoissonMeasure₁ θ = stripPoissonMeasure₀ (1 - θ) := by
  rw [stripPoissonMeasure₀_eq_stripPoissonMeasure₁_one_sub, sub_sub_cancel]

/-- For `0 < θ < 1`, `stripPoissonMeasure₁ θ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_stripPoissonMeasure₁ {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    IsProbabilityMeasure (stripPoissonMeasure₁ θ) := ⟨by
  simp [stripPoissonMeasure₁, ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_stripPoissonKernel₁ hθ).const_mul θ⁻¹) (.of_forall fun t ↦
      mul_nonneg (inv_nonneg.2 hθ.1.le) (stripPoissonKernel₁_pos hθ t).le),
    integral_const_mul, hθ, hθ.1.ne']⟩

/-- For `0 < θ < 1`, `stripPoissonMeasure₀ θ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_stripPoissonMeasure₀ {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    IsProbabilityMeasure (stripPoissonMeasure₀ θ) :=
  stripPoissonMeasure₀_eq_stripPoissonMeasure₁_one_sub θ ▸
    isProbabilityMeasure_stripPoissonMeasure₁ (sub_mem_Ioo_zero_iff_right.2 hθ)

/-- For `0 < θ < 1`, integrability against `stripPoissonMeasure₁ θ` is equivalent to
integrability of the `stripPoissonKernel₁ θ`-weighted function. -/
theorem integrable_stripPoissonMeasure₁_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (f : ℝ → E) :
    Integrable f (stripPoissonMeasure₁ θ) ↔
      Integrable (fun t ↦ stripPoissonKernel₁ θ t • f t) := by
  rw [stripPoissonMeasure₁, integrable_withDensity_iff_integrable_smul'
    ((continuous_stripPoissonKernel₁ hθ).const_mul _).measurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hθ.1.le)
    (stripPoissonKernel₁_pos hθ _).le), mul_smul]
  exact integrable_smul_iff (inv_ne_zero hθ.1.ne') _

/-- For `0 < θ < 1`, integrability against `stripPoissonMeasure₀ θ` is equivalent to
integrability of the `stripPoissonKernel₀ θ`-weighted function. -/
theorem integrable_stripPoissonMeasure₀_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (f : ℝ → E) :
    Integrable f (stripPoissonMeasure₀ θ) ↔
      Integrable (fun t ↦ stripPoissonKernel₀ θ t • f t) := by
  rw [stripPoissonMeasure₀_eq_stripPoissonMeasure₁_one_sub,
    integrable_stripPoissonMeasure₁_iff (sub_mem_Ioo_zero_iff_right.2 hθ)]
  simp_rw [stripPoissonKernel₀_eq_stripPoissonKernel₁_one_sub]

/-- For `0 < θ < 1`, Bochner integration against `stripPoissonMeasure₁ θ` equals `θ⁻¹` times
integration against `stripPoissonKernel₁ θ`. -/
theorem integral_stripPoissonMeasure₁ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (f : ℝ → E) :
    ∫ t, f t ∂stripPoissonMeasure₁ θ = θ⁻¹ • ∫ t, stripPoissonKernel₁ θ t • f t := by
  rw [stripPoissonMeasure₁, integral_withDensity_eq_integral_toReal_smul
    ((continuous_stripPoissonKernel₁ hθ).const_mul _).measurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hθ.1.le)
    (stripPoissonKernel₁_pos hθ _).le), mul_smul, integral_smul]

/-- For `0 < θ < 1`, Bochner integration against `stripPoissonMeasure₀ θ` equals `(1 - θ)⁻¹` times
integration against `stripPoissonKernel₀ θ`. -/
theorem integral_stripPoissonMeasure₀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (f : ℝ → E) :
    ∫ t, f t ∂stripPoissonMeasure₀ θ = (1 - θ)⁻¹ • ∫ t, stripPoissonKernel₀ θ t • f t := by
  rw [stripPoissonMeasure₀_eq_stripPoissonMeasure₁_one_sub,
    integral_stripPoissonMeasure₁ (sub_mem_Ioo_zero_iff_right.2 hθ)]
  simp_rw [stripPoissonKernel₀_eq_stripPoissonKernel₁_one_sub]

/-! ### Circle averages pulled back to the strip boundary -/

private theorem Ioc_union_Ioc_two_pi {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Ioc 0 (2 * π * θ) ∪ Ioc (2 * π * θ) (2 * π) = Ioc 0 (2 * π) :=
  Ioc_union_Ioc_eq_Ioc (mul_nonneg two_pi_pos.le hθ.1.le)
    (mul_le_of_le_one_right two_pi_pos.le hθ.2.le)

/-- For `0 < θ < 1`, circle-integrability on the unit circle is equivalent to integrability
against both strip Poisson kernels along the boundary lines of the strip. -/
theorem circleIntegrable_iff_integrable_stripPoissonKernel_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {ψ : ℂ → E} :
    CircleIntegrable ψ 0 1 ↔
      Integrable (fun t ↦ stripPoissonKernel₀ θ t • ψ (stripToUnitDisc θ (t * I))) ∧
        Integrable (fun t ↦ stripPoissonKernel₁ θ t • ψ (stripToUnitDisc θ (1 + t * I))) := by
  have hIoc : IntegrableOn (fun φ ↦ ψ (circleMap 0 1 φ)) (Ioc 0 (2 * π)) ↔
      IntegrableOn (fun φ ↦ ψ (circleMap 0 1 φ)) (Ioo 0 (2 * π * θ)) ∧
        IntegrableOn (fun φ ↦ ψ (circleMap 0 1 φ)) (Ioo (2 * π * θ) (2 * π)) := by
    rw [← Ioc_union_Ioc_two_pi hθ, integrableOn_union,
      integrableOn_Ioc_iff_integrableOn_Ioo, integrableOn_Ioc_iff_integrableOn_Ioo]
  rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le,
    hIoc, and_comm, integrableOn_circleMap_Ioo_iff_integrable_stripPoissonKernel₁_smul hθ ψ,
    integrableOn_circleMap_Ioo_iff_integrable_stripPoissonKernel₀_smul hθ ψ]

/-- **Change of variables from the unit circle to the strip boundary.** For `0 < θ < 1` and
circle-integrable data `ψ` on `sphere 0 1`, `circleAverage ψ 0 1` equals the sum of the two
boundary integrals against `stripPoissonKernel₀ θ` and `stripPoissonKernel₁ θ`. -/
theorem circleAverage_eq_integral_stripPoissonKernel_smul_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {ψ : ℂ → E} (hψ : CircleIntegrable ψ 0 1) :
    circleAverage ψ 0 1 =
      (∫ t, stripPoissonKernel₀ θ t • ψ (stripToUnitDisc θ (t * I))) +
        ∫ t, stripPoissonKernel₁ θ t • ψ (stripToUnitDisc θ (1 + t * I)) := by
  have hψ' : IntegrableOn (fun φ ↦ ψ (circleMap 0 1 φ))
      (Ioc 0 (2 * π * θ) ∪ Ioc (2 * π * θ) (2 * π)) := by
    rw [Ioc_union_Ioc_two_pi hθ]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).1
      ((circleIntegrable_def _ _ _).1 hψ)
  obtain ⟨hψ₀₁, hψ₁₂⟩ := integrableOn_union.1 hψ'
  have hsplit : (∫ φ in 0..(2 * π), ψ (circleMap 0 1 φ)) =
      (∫ φ in Ioo (2 * π * θ) (2 * π), ψ (circleMap 0 1 φ)) +
        ∫ φ in Ioo 0 (2 * π * θ), ψ (circleMap 0 1 φ) := by
    rw [intervalIntegral.integral_of_le two_pi_pos.le, ← Ioc_union_Ioc_two_pi hθ,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hψ₀₁ hψ₁₂,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, add_comm]
  rw [circleAverage_def, hsplit,
    setIntegral_circleMap_Ioo_eq_stripPoissonKernel₀_smul hθ ψ,
    setIntegral_circleMap_Ioo_eq_stripPoissonKernel₁_smul hθ ψ,
    ← smul_add, inv_smul_smul₀ two_pi_pos.ne']

end TauCeti

end
