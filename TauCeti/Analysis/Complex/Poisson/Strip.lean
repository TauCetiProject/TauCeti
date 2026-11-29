/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Integral
public import TauCeti.Analysis.Complex.VerticalStrip.Basic
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.UpperHalfPlane.Log
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Integral.Circle.Integral

/-!
# Conformal map and Poisson kernels of the vertical strip

For `0 < θ < 1`, `stripToUnitDisc θ z = (exp (i π z) - exp (i π θ)) / (exp (i π z) - exp (-i π θ))`
maps `verticalStrip 0 1` bijectively onto `ball 0 1` (`bijOn_stripToUnitDisc`) with `θ ↦ 0` and
sends `t ↦ i t` and `t ↦ 1 + i t` onto complementary open arcs of `sphere 0 1`
(`range_stripToUnitDisc_mul_I`, `range_stripToUnitDisc_one_add_mul_I`). Continuous boundary
functions sharing common limits at `±∞` glue to a continuous function on `sphere 0 1`
(`exists_continuousOn_sphere_comp_stripToUnitDisc`), and pulling normalized arc length back gives
`stripPoissonKernel₀ θ` (mass `1 - θ`), `stripPoissonKernel₁ θ` (mass `θ`), the probability
measures `stripPoissonMeasure₀ θ` and `stripPoissonMeasure₁ θ`, and
`circleAverage_eq_integral_stripPoissonKernel_smul_add`.

## Main declarations

* `TauCeti.stripToUnitDisc`, `TauCeti.unitDiscToStrip`, `TauCeti.injOn_stripToUnitDisc`,
  `TauCeti.surjOn_stripToUnitDisc`, `TauCeti.bijOn_stripToUnitDisc`,
  `TauCeti.range_stripToUnitDisc_mul_I`, `TauCeti.range_stripToUnitDisc_one_add_mul_I`.
* `TauCeti.stripPoissonKernel₀`, `TauCeti.stripPoissonKernel₁`,
  `TauCeti.stripPoissonMeasure₀`, `TauCeti.stripPoissonMeasure₁`,
  `TauCeti.stripPoissonMeasure₀_apply`, `TauCeti.stripPoissonMeasure₁_apply`,
  `TauCeti.integrable_stripPoissonMeasure₀_iff`, `TauCeti.integrable_stripPoissonMeasure₁_iff`,
  `TauCeti.integral_stripPoissonMeasure₀`, `TauCeti.integral_stripPoissonMeasure₁`.
* `TauCeti.exists_continuousOn_sphere_comp_stripToUnitDisc`,
  `TauCeti.circleIntegrable_iff_integrable_stripPoissonKernel_smul`, and
  `TauCeti.circleAverage_eq_integral_stripPoissonKernel_smul_add`.

## References

* I. I. Hirschman, *A convexity theorem for certain groups of transformations*, J. Analyse Math.
  **2** (1952), 209–218.
* A.-P. Calderón, *Intermediate spaces and interpolation, the complex method*, Studia Math. **24**
  (1964), 113–190, §9.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976, Lemma 4.3.2.
-/

public noncomputable section

open Complex Complex.HadamardThreeLines TauCeti.Complex.HadamardThreeLines
open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

namespace TauCeti

/-! ### Conformal map from the strip to the unit disc -/

/-- The conformal map `(exp (i π z) - exp (i π θ)) / (exp (i π z) - exp (-i π θ))` sending the
open strip `0 < re z < 1` onto `ball 0 1` and the real point `θ ∈ (0, 1)` to `0`. -/
def stripToUnitDisc (θ : ℝ) (z : ℂ) : ℂ :=
  (exp (I * π * z) - exp (I * π * θ)) / (exp (I * π * z) - exp (-I * π * θ))

/-- Explicit formula for `stripToUnitDisc`. -/
theorem stripToUnitDisc_def (θ : ℝ) (z : ℂ) : stripToUnitDisc θ z =
    (exp (I * π * z) - exp (I * π * θ)) / (exp (I * π * z) - exp (-I * π * θ)) := (rfl)

/-- At `z = θ`, `stripToUnitDisc θ` vanishes. -/
@[simp]
theorem stripToUnitDisc_self (θ : ℝ) : stripToUnitDisc θ θ = 0 := by simp [stripToUnitDisc]

private noncomputable def expNorm (θ : ℝ) (w : ℂ) : ℂ :=
  (w - Real.cos (π * θ)) / Real.sin (π * θ)

private theorem im_expNorm {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (w : ℂ) :
    0 ≤ (expNorm θ w).im ↔ 0 ≤ w.im := by
  have hs := sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2
  rw [expNorm, div_ofReal_im, sub_im, ofReal_im, sub_zero, div_nonneg_iff]
  exact ⟨fun h ↦ h.elim (fun h' ↦ h'.1) (fun h' ↦ absurd hs h'.2.not_gt),
    fun h ↦ Or.inl ⟨h, hs.le⟩⟩

private theorem im_expNorm_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (w : ℂ) :
    0 < (expNorm θ w).im ↔ 0 < w.im := by
  have hs := sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2
  rw [expNorm, div_ofReal_im, sub_im, ofReal_im, sub_zero, div_pos_iff]
  exact ⟨fun h ↦ h.elim (fun h' ↦ h'.1) (fun h' ↦ absurd hs h'.2.not_gt),
    fun h ↦ Or.inl ⟨h, hs⟩⟩

private theorem exp_I_mul_pi_ofReal (θ : ℝ) :
    exp (I * π * θ) = (Real.cos (π * θ) : ℂ) + Real.sin (π * θ) * I := by
  have harg : I * ↑π * ↑θ = ((π * θ : ℝ) : ℂ) * I := by push_cast; ring
  rw [harg, exp_ofReal_mul_I]

private theorem exp_neg_I_mul_pi_ofReal (θ : ℝ) :
    exp (-I * π * θ) = (Real.cos (π * θ) : ℂ) - Real.sin (π * θ) * I := by
  have harg : -I * ↑π * ↑θ = ((-(π * θ) : ℝ) : ℂ) * I := by push_cast; ring
  rw [harg, exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, ofReal_neg]; ring

private theorem sub_I_div_add_I_expNorm {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (w : ℂ) :
    (expNorm θ w - I) / (expNorm θ w + I) =
      (w - exp (I * π * θ)) / (w - exp (-I * π * θ)) := by
  have hs : (Real.sin (π * θ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2).ne'
  rw [expNorm, exp_I_mul_pi_ofReal, exp_neg_I_mul_pi_ofReal]
  field_simp [hs]
  congr 1 <;> ring

private theorem stripToUnitDisc_eq_cayley_expNorm {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (z : ℂ) :
    stripToUnitDisc θ z =
      (expNorm θ (exp (π * (I * z))) - I) / (expNorm θ (exp (π * (I * z))) + I) := by
  rw [sub_I_div_add_I_expNorm hθ, stripToUnitDisc, show I * ↑π * z = ↑π * (I * z) by ring]

private theorem I_mul_mem_closedStrip_im {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    I * z ∈ {w : ℂ | w.im ∈ Icc 0 1} := by
  simpa [mem_verticalClosedStrip_iff] using hz

private theorem I_mul_mem_strip_im {z : ℂ} (hz : z ∈ verticalStrip 0 1) :
    I * z ∈ {w : ℂ | w.im ∈ Ioo 0 1} := by
  simpa [mem_verticalStrip_iff] using hz

/-- For `0 < θ < 1`, `stripToUnitDisc θ` is complex-differentiable at every point of the closed
strip. -/
theorem differentiableAt_stripToUnitDisc {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) : DifferentiableAt ℂ (stripToUnitDisc θ) z := by
  have him : 0 ≤ (expNorm θ (exp (π * (I * z)))).im :=
    (im_expNorm hθ _).2 <| by simpa using
      ((bijOn_exp_pi_mul_add_closedStrip 0).mapsTo (I_mul_mem_closedStrip_im hz)).1
  have hden : exp (I * π * z) - exp (-I * π * θ) ≠ 0 := by
    have hne := add_I_ne_zero_of_im_nonneg him
    have hs : (Real.sin (π * θ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2).ne'
    rw [show I * ↑π * z = ↑π * (I * z) by ring,
      show exp (↑π * (I * z)) - exp (-I * ↑π * ↑θ) =
        (expNorm θ (exp (↑π * (I * z))) + I) * Real.sin (π * θ) by
          rw [expNorm, exp_neg_I_mul_pi_ofReal]; field_simp [hs]; ring]
    exact mul_ne_zero hne hs
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) hden

/-- `stripToUnitDisc θ` is complex-differentiable on the closed strip `0 ≤ re z ≤ 1`. -/
theorem differentiableOn_stripToUnitDisc {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    DifferentiableOn ℂ (stripToUnitDisc θ) (verticalClosedStrip 0 1) :=
  fun _ hz ↦ (differentiableAt_stripToUnitDisc hθ hz).differentiableWithinAt

/-- `stripToUnitDisc θ` is holomorphic on `verticalStrip 0 1` and continuous on its closure. -/
theorem diffContOnCl_stripToUnitDisc {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    DiffContOnCl ℂ (stripToUnitDisc θ) (verticalStrip 0 1) :=
  ⟨(differentiableOn_stripToUnitDisc hθ).mono (verticalStrip_subset_verticalClosedStrip 0 1),
    (differentiableOn_stripToUnitDisc hθ).continuousOn.mono (closure_verticalStrip_subset 0 1)⟩

/-- On the open strip `0 < re z < 1`, `stripToUnitDisc θ` takes values in the open unit disc. -/
theorem stripToUnitDisc_mem_ball {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {z : ℂ}
    (hz : z ∈ verticalStrip 0 1) : stripToUnitDisc θ z ∈ ball 0 1 := by
  rw [stripToUnitDisc_eq_cayley_expNorm hθ]
  refine bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo ?_
  exact (im_expNorm_pos hθ _).2 <| by
    simpa using (bijOn_exp_pi_mul_add_strip 0).mapsTo (I_mul_mem_strip_im hz)

/-- On the closed strip `0 ≤ re z ≤ 1`, `stripToUnitDisc θ` has norm at most `1`. -/
theorem norm_stripToUnitDisc_le_one {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) : ‖stripToUnitDisc θ z‖ ≤ 1 := by
  rw [stripToUnitDisc_eq_cayley_expNorm hθ]
  exact mem_closedBall_zero_iff.1 (bijOn_sub_I_div_add_I_im_nonneg.mapsTo <|
    (im_expNorm hθ _).2 <| by simpa using
      ((bijOn_exp_pi_mul_add_closedStrip 0).mapsTo (I_mul_mem_closedStrip_im hz)).1).1

private theorem exp_I_mul_pi_mul_I (t : ℝ) : exp (I * π * (t * I)) = Real.exp (-π * t) := by
  have harg : I * ↑π * (↑t * I) = ((-π * t : ℝ) : ℂ) := by
    push_cast; linear_combination (π * t : ℂ) * I_mul_I
  rw [harg, ofReal_exp]

private theorem exp_I_mul_pi_one_add_mul_I (t : ℝ) :
    exp (I * π * (1 + t * I)) = -(Real.exp (-π * t) : ℂ) := by
  have harg : I * ↑π * (1 + ↑t * I) = ((-π * t : ℝ) : ℂ) + ↑π * I := by
    push_cast; linear_combination (π * t : ℂ) * I_mul_I
  rw [harg, Complex.exp_add, exp_pi_mul_I, ofReal_exp, mul_neg_one]

/-- Conjugation exchanges the two boundary lines of `stripToUnitDisc` under `θ ↔ 1 - θ`. -/
theorem star_stripToUnitDisc_one_sub_one_add_mul_I (θ t : ℝ) :
    star (stripToUnitDisc (1 - θ) (1 + t * I)) = stripToUnitDisc θ (t * I) := by
  have harg : I * ↑π * ↑(1 - θ) = -I * ↑π * ↑θ + ↑π * I := by push_cast; ring
  have he : (starRingEnd ℂ) (exp (I * ↑π * ↑(1 - θ))) = -exp (I * ↑π * ↑θ) := by
    rw [harg, Complex.exp_add, exp_pi_mul_I, mul_neg_one, map_neg, ← exp_conj]
    congr 2; simp
  rw [stripToUnitDisc, stripToUnitDisc, exp_I_mul_pi_one_add_mul_I, exp_I_mul_pi_mul_I]
  simp only [RCLike.star_def, neg_mul, Complex.exp_neg, map_div₀, map_sub, map_neg, map_inv₀,
    conj_ofReal, he, inv_neg]
  rw [← neg_div_neg_eq]; congr 1 <;> ring

/-- The right boundary line `re z = 1` maps into the unit circle. -/
theorem stripToUnitDisc_one_add_mul_I_mem_sphere {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (t : ℝ) :
    stripToUnitDisc θ (1 + t * I) ∈ sphere 0 1 := by
  rw [stripToUnitDisc_eq_cayley_expNorm hθ,
    show ↑π * (I * (1 + ↑t * I)) = I * ↑π * (1 + ↑t * I) by ring, exp_I_mul_pi_one_add_mul_I]
  have hre : expNorm θ (-Real.exp (-π * t) : ℂ) =
      (((-Real.exp (-π * t) - Real.cos (π * θ)) / Real.sin (π * θ) : ℝ) : ℂ) := by
    simp [expNorm]
  rw [hre, mem_sphere_zero_iff_norm, norm_div]
  exact norm_sub_I_div_norm_add_I_ofReal _

/-- The left boundary line `re z = 0` maps into the unit circle. -/
theorem stripToUnitDisc_mul_I_mem_sphere {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (t : ℝ) :
    stripToUnitDisc θ (t * I) ∈ sphere 0 1 := by
  rw [← star_stripToUnitDisc_one_sub_one_add_mul_I, mem_sphere_zero_iff_norm, norm_star,
    ← mem_sphere_zero_iff_norm]
  exact stripToUnitDisc_one_add_mul_I_mem_sphere (sub_mem_Ioo_zero_iff_right.2 hθ) t

/-! ### Strip Poisson kernels and probability measures -/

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

/-! ### Boundary angle parametrizations and total mass -/

private def rightBoundaryAngle (θ t : ℝ) : ℝ :=
  cayleyAngle (-((Real.exp (-π * t) + Real.cos (π * θ)) / Real.sin (π * θ)))

private def leftBoundaryAngle (θ t : ℝ) : ℝ := 2 * π - rightBoundaryAngle (1 - θ) t

private theorem circleMap_rightBoundaryAngle {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (t : ℝ) :
    circleMap 0 1 (rightBoundaryAngle θ t) = stripToUnitDisc θ (1 + t * I) := by
  rw [circleMap_zero_one, rightBoundaryAngle, exp_cayleyAngle_mul_I,
    stripToUnitDisc_eq_cayley_expNorm hθ,
    show ↑π * (I * (1 + ↑t * I)) = I * ↑π * (1 + ↑t * I) by ring, exp_I_mul_pi_one_add_mul_I]
  have hexp : (((-((Real.exp (-π * t) + Real.cos (π * θ)) / Real.sin (π * θ)) : ℝ) : ℂ)) =
      expNorm θ (-Real.exp (-π * t) : ℂ) := by
    simp only [expNorm, ofReal_neg, ofReal_div, ofReal_add, ofReal_cos, ofReal_sin]
    ring
  rw [hexp]

private theorem circleMap_leftBoundaryAngle {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (t : ℝ) :
    circleMap 0 1 (leftBoundaryAngle θ t) = stripToUnitDisc θ (t * I) := by
  have harg : ((2 * π - rightBoundaryAngle (1 - θ) t : ℝ) : ℂ) * I =
      2 * ↑π * I + (-(rightBoundaryAngle (1 - θ) t) : ℝ) * I := by
    push_cast; ring
  rw [← star_stripToUnitDisc_one_sub_one_add_mul_I,
    ← circleMap_rightBoundaryAngle (sub_mem_Ioo_zero_iff_right.2 hθ)]
  simp only [leftBoundaryAngle, circleMap, zero_add, ofReal_one, one_mul]
  rw [harg, Complex.exp_add, exp_two_pi_mul_I, one_mul, RCLike.star_def, ← exp_conj]
  congr 1; simp

private theorem hasDerivAt_rightBoundaryAngle {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (t : ℝ) :
    HasDerivAt (rightBoundaryAngle θ) (2 * π * stripPoissonKernel₁ θ t) t := by
  set s := Real.sin (π * θ); set c := Real.cos (π * θ)
  have hu := ((((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul (-π))).add_const
    c).div_const s).neg
  refine (((hasDerivAt_cayleyAngle _).comp t hu).congr_of_eventuallyEq (.of_forall fun x ↦ by
    simp [rightBoundaryAngle, s, c, neg_mul])).congr_deriv ?_
  have hs : s ≠ 0 := (sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2).ne'
  have hden : 0 < Real.cosh (π * t) + c := cosh_add_cos_pos hθ t
  have h1 : 1 + (-((Real.exp (-π * t) + c) / s)) ^ 2 ≠ 0 := by positivity
  rw [stripPoissonKernel₁]; dsimp only [s, c] at *
  simp only [id_eq, Function.comp_apply, Pi.neg_apply, neg_mul, mul_one] at *
  field_simp [hs, hden.ne', h1]
  rw [Real.cosh_eq, Real.exp_neg, Real.sin_sq]
  field_simp [Real.exp_ne_zero (π * t)]; ring

private theorem hasDerivAt_leftBoundaryAngle {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (t : ℝ) :
    HasDerivAt (leftBoundaryAngle θ) (-(2 * π * stripPoissonKernel₀ θ t)) t := by
  rw [stripPoissonKernel₀_eq_stripPoissonKernel₁_one_sub]
  exact (hasDerivAt_rightBoundaryAngle (sub_mem_Ioo_zero_iff_right.2 hθ) t).const_sub (2 * π)

private theorem strictMono_rightBoundaryAngle {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    StrictMono (rightBoundaryAngle θ) :=
  strictMono_of_deriv_pos fun t ↦ (hasDerivAt_rightBoundaryAngle hθ t).deriv.symm ▸
    mul_pos two_pi_pos (stripPoissonKernel₁_pos hθ t)

private theorem strictAnti_leftBoundaryAngle {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    StrictAnti (leftBoundaryAngle θ) := fun _ _ hab ↦
  sub_lt_sub_left (strictMono_rightBoundaryAngle (sub_mem_Ioo_zero_iff_right.2 hθ) hab) _

private theorem tendsto_rightBoundaryAngle_atBot {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Tendsto (rightBoundaryAngle θ) atBot (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-π * t)) atBot atTop := Real.tendsto_exp_atTop.comp
    ((tendsto_neg_atBot_atTop.const_mul_atTop pi_pos).congr fun _ ↦ by ring)
  have hneg : Tendsto (fun t : ℝ ↦ -((Real.exp (-π * t) + Real.cos (π * θ)) / Real.sin (π * θ)))
      atBot atBot :=
    tendsto_neg_atTop_atBot.comp <|
      (hexp.atTop_add (tendsto_const_nhds (x := Real.cos (π * θ)))).atTop_div_const
        (sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2)
  have hlim : π + 2 * -(π / 2) = 0 := by ring
  exact (hlim ▸ (tendsto_const_nhds (x := π)).add
    (((tendsto_nhdsWithin_iff.1 Real.tendsto_arctan_atBot).1.comp hneg).const_mul 2)).congr
    fun _ ↦ by simp [rightBoundaryAngle, cayleyAngle_def]

private theorem tendsto_rightBoundaryAngle_atTop {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Tendsto (rightBoundaryAngle θ) atTop (𝓝 (2 * π * θ)) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-π * t)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.const_mul_atBot pi_pos).congr fun _ ↦ by ring)
  have hval : cayleyAngle (-((0 + Real.cos (π * θ)) / Real.sin (π * θ))) = 2 * π * θ := by
    rw [cayleyAngle_def, zero_add, Real.arctan_neg,
      ← Real.sin_pi_div_two_sub (π * θ), ← Real.cos_pi_div_two_sub (π * θ),
      ← Real.tan_eq_sin_div_cos, Real.arctan_tan (by nlinarith [pi_pos, hθ.2])
        (by nlinarith [pi_pos, hθ.1])]; ring
  exact (hval ▸ ((by simp only [cayleyAngle_def]; fun_prop : Continuous fun x : ℝ ↦
    cayleyAngle (-((x + Real.cos (π * θ)) / Real.sin (π * θ)))).tendsto 0).comp hexp).congr
    fun _ ↦ by simp [rightBoundaryAngle]

private theorem tendsto_leftBoundaryAngle_atBot {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Tendsto (leftBoundaryAngle θ) atBot (𝓝 (2 * π)) :=
  sub_zero (2 * π) ▸ (tendsto_const_nhds (x := 2 * π)).sub
    (tendsto_rightBoundaryAngle_atBot (sub_mem_Ioo_zero_iff_right.2 hθ))

private theorem tendsto_leftBoundaryAngle_atTop {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Tendsto (leftBoundaryAngle θ) atTop (𝓝 (2 * π * θ)) := by
  have hlim : 2 * π - 2 * π * (1 - θ) = 2 * π * θ := by ring
  exact hlim ▸ (tendsto_const_nhds (x := 2 * π)).sub
    (tendsto_rightBoundaryAngle_atTop (sub_mem_Ioo_zero_iff_right.2 hθ))

private theorem range_rightBoundaryAngle {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    range (rightBoundaryAngle θ) = Ioo 0 (2 * π * θ) := by
  have hmono := strictMono_rightBoundaryAngle hθ
  have hbot := tendsto_rightBoundaryAngle_atBot hθ
  have htop := tendsto_rightBoundaryAngle_atTop hθ
  have hcont : Continuous (rightBoundaryAngle θ) := Continuous.congr
    (by fun_prop : Continuous fun t : ℝ ↦
      π + 2 * Real.arctan (-((Real.exp (-π * t) + Real.cos (π * θ)) / Real.sin (π * θ))))
    fun _ ↦ by simp [rightBoundaryAngle, cayleyAngle_def]
  refine Subset.antisymm ?_ fun y hy ↦ intermediate_value_univ₂_eventually₂ hcont continuous_const
    (hbot.eventually_le_const hy.1) (htop.eventually_const_le hy.2)
  rintro _ ⟨t, rfl⟩
  exact ⟨lt_of_le_of_lt (le_of_tendsto hbot ((eventually_le_atBot (t - 1)).mono fun _ hx ↦
      hmono.monotone hx)) (hmono (sub_one_lt t)),
    lt_of_lt_of_le (hmono (lt_add_one t)) (ge_of_tendsto htop ((eventually_ge_atTop (t + 1)).mono
      fun _ hx ↦ hmono.monotone hx))⟩

private theorem range_leftBoundaryAngle {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    range (leftBoundaryAngle θ) = Ioo (2 * π * θ) (2 * π) := by
  ext y
  have h : y ∈ range (leftBoundaryAngle θ) ↔ 2 * π - y ∈ range (rightBoundaryAngle (1 - θ)) :=
    exists_congr fun _ ↦ by simp only [leftBoundaryAngle]; constructor <;> intro h <;> linarith
  have hsub : 2 * π - 2 * π * (1 - θ) = 2 * π * θ := by ring
  rw [h, range_rightBoundaryAngle (sub_mem_Ioo_zero_iff_right.2 hθ), sub_mem_Ioo_iff_right,
    sub_zero, hsub]

/-- For `0 < θ < 1`, `t ↦ stripToUnitDisc θ (1 + t * I)` parametrizes the open unit-circle arc
with angles `(0, 2πθ)`. -/
theorem range_stripToUnitDisc_one_add_mul_I {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    range (fun t : ℝ ↦ stripToUnitDisc θ (1 + t * I)) =
      circleMap 0 1 '' Ioo 0 (2 * π * θ) := by
  have h : (fun t : ℝ ↦ stripToUnitDisc θ (1 + t * I)) = circleMap 0 1 ∘ rightBoundaryAngle θ :=
    funext fun t ↦ (circleMap_rightBoundaryAngle hθ t).symm
  rw [h, Set.range_comp, range_rightBoundaryAngle hθ]

/-- For `0 < θ < 1`, `t ↦ stripToUnitDisc θ (t * I)` parametrizes the open unit-circle arc with
angles `(2πθ, 2π)`. -/
theorem range_stripToUnitDisc_mul_I {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    range (fun t : ℝ ↦ stripToUnitDisc θ (t * I)) =
      circleMap 0 1 '' Ioo (2 * π * θ) (2 * π) := by
  have h : (fun t : ℝ ↦ stripToUnitDisc θ (t * I)) = circleMap 0 1 ∘ leftBoundaryAngle θ :=
    funext fun t ↦ (circleMap_leftBoundaryAngle hθ t).symm
  rw [h, Set.range_comp, range_leftBoundaryAngle hθ]

/-- Along the right strip boundary `1 + t * I`, `stripToUnitDisc θ` tends to `1` as `t → -∞`. -/
theorem tendsto_stripToUnitDisc_one_add_mul_I_atBot {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Tendsto (fun t : ℝ ↦ stripToUnitDisc θ (1 + t * I)) atBot (𝓝 1) := by
  have hfun : (fun t : ℝ ↦ stripToUnitDisc θ (1 + t * I)) = circleMap 0 1 ∘ rightBoundaryAngle θ :=
    funext fun t ↦ (circleMap_rightBoundaryAngle hθ t).symm
  have h0 : circleMap (0 : ℂ) 1 0 = 1 := by simp [circleMap]
  rw [hfun, ← h0]
  exact ((continuous_circleMap 0 1).tendsto 0).comp (tendsto_rightBoundaryAngle_atBot hθ)

/-- Along the right strip boundary `1 + t * I`, `stripToUnitDisc θ` tends to
`circleMap 0 1 (2 * π * θ)` as `t → +∞`. -/
theorem tendsto_stripToUnitDisc_one_add_mul_I_atTop {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Tendsto (fun t : ℝ ↦ stripToUnitDisc θ (1 + t * I)) atTop (𝓝 (circleMap 0 1 (2 * π * θ))) := by
  have hfun : (fun t : ℝ ↦ stripToUnitDisc θ (1 + t * I)) = circleMap 0 1 ∘ rightBoundaryAngle θ :=
    funext fun t ↦ (circleMap_rightBoundaryAngle hθ t).symm
  rw [hfun]
  exact ((continuous_circleMap 0 1).tendsto _).comp (tendsto_rightBoundaryAngle_atTop hθ)

/-- Along the left strip boundary `t * I`, `stripToUnitDisc θ` tends to `1` as `t → -∞`. -/
theorem tendsto_stripToUnitDisc_mul_I_atBot {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Tendsto (fun t : ℝ ↦ stripToUnitDisc θ (t * I)) atBot (𝓝 1) := by
  have hfun : (fun t : ℝ ↦ stripToUnitDisc θ (t * I)) = circleMap 0 1 ∘ leftBoundaryAngle θ :=
    funext fun t ↦ (circleMap_leftBoundaryAngle hθ t).symm
  have h1 : circleMap (0 : ℂ) 1 (2 * π) = 1 := by simp [circleMap]
  rw [hfun, ← h1]
  exact ((continuous_circleMap 0 1).tendsto _).comp (tendsto_leftBoundaryAngle_atBot hθ)

/-- Along the left strip boundary `t * I`, `stripToUnitDisc θ` tends to
`circleMap 0 1 (2 * π * θ)` as `t → +∞`. -/
theorem tendsto_stripToUnitDisc_mul_I_atTop {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Tendsto (fun t : ℝ ↦ stripToUnitDisc θ (t * I)) atTop (𝓝 (circleMap 0 1 (2 * π * θ))) := by
  have hfun : (fun t : ℝ ↦ stripToUnitDisc θ (t * I)) = circleMap 0 1 ∘ leftBoundaryAngle θ :=
    funext fun t ↦ (circleMap_leftBoundaryAngle hθ t).symm
  rw [hfun]
  exact ((continuous_circleMap 0 1).tendsto _).comp (tendsto_leftBoundaryAngle_atTop hθ)

private theorem rightBoundary_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (ψ : ℂ → E) :
    (IntegrableOn (fun φ ↦ ψ (circleMap 0 1 φ)) (Ioo 0 (2 * π * θ)) ↔
      Integrable (fun t ↦ stripPoissonKernel₁ θ t • ψ (stripToUnitDisc θ (1 + t * I)))) ∧
      (∫ φ in Ioo 0 (2 * π * θ), ψ (circleMap 0 1 φ)) =
        (2 * π) • ∫ t, stripPoissonKernel₁ θ t • ψ (stripToUnitDisc θ (1 + t * I)) :=
  let hrange := range_rightBoundaryAngle hθ
  let hinj := (strictMono_rightBoundaryAngle hθ).injective
  let hd := hasDerivAt_rightBoundaryAngle hθ
  let habs t := abs_of_pos (mul_pos two_pi_pos (stripPoissonKernel₁_pos hθ t))
  let hb := circleMap_rightBoundaryAngle hθ
  ⟨integrableOn_circleMap_iff_of_hasDerivAt hrange hinj hd habs hb,
    setIntegral_circleMap_eq_of_hasDerivAt hrange hinj hd habs hb⟩

private theorem leftBoundary_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (ψ : ℂ → E) :
    (IntegrableOn (fun φ ↦ ψ (circleMap 0 1 φ)) (Ioo (2 * π * θ) (2 * π)) ↔
      Integrable (fun t ↦ stripPoissonKernel₀ θ t • ψ (stripToUnitDisc θ (t * I)))) ∧
      (∫ φ in Ioo (2 * π * θ) (2 * π), ψ (circleMap 0 1 φ)) =
        (2 * π) • ∫ t, stripPoissonKernel₀ θ t • ψ (stripToUnitDisc θ (t * I)) :=
  let hrange := range_leftBoundaryAngle hθ
  let hinj := (strictAnti_leftBoundaryAngle hθ).injective
  let hd := hasDerivAt_leftBoundaryAngle hθ
  let habs t := (abs_neg _).trans (abs_of_pos (mul_pos two_pi_pos (stripPoissonKernel₀_pos hθ t)))
  let hb := circleMap_leftBoundaryAngle hθ
  ⟨integrableOn_circleMap_iff_of_hasDerivAt hrange hinj hd habs hb,
    setIntegral_circleMap_eq_of_hasDerivAt hrange hinj hd habs hb⟩

/-- The right-boundary strip Poisson kernel is integrable on `ℝ`. -/
theorem integrable_stripPoissonKernel₁ {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Integrable (stripPoissonKernel₁ θ) := by
  simpa using (rightBoundary_pullback hθ (fun _ ↦ (1 : ℝ))).1.1
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))

/-- The left-boundary strip Poisson kernel is integrable on `ℝ`. -/
theorem integrable_stripPoissonKernel₀ {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    Integrable (stripPoissonKernel₀ θ) :=
  funext (stripPoissonKernel₀_eq_stripPoissonKernel₁_one_sub θ) ▸
    integrable_stripPoissonKernel₁ (sub_mem_Ioo_zero_iff_right.2 hθ)

/-- The right-boundary strip Poisson kernel has total integral `θ` on `ℝ`. -/
@[simp]
theorem integral_stripPoissonKernel₁ {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ∫ t, stripPoissonKernel₁ θ t = θ := by
  have h := (rightBoundary_pullback hθ (fun _ ↦ (1 : ℝ))).2
  simp only [setIntegral_const, Real.volume_real_Ioo, sub_zero,
    max_eq_left (mul_nonneg two_pi_pos.le hθ.1.le), smul_eq_mul, mul_one] at h
  exact mul_left_cancel₀ two_pi_pos.ne' h.symm

/-- The left-boundary strip Poisson kernel has total integral `1 - θ` on `ℝ`. -/
@[simp]
theorem integral_stripPoissonKernel₀ {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ∫ t, stripPoissonKernel₀ θ t = 1 - θ := by
  simp_rw [stripPoissonKernel₀_eq_stripPoissonKernel₁_one_sub]
  exact integral_stripPoissonKernel₁ (sub_mem_Ioo_zero_iff_right.2 hθ)

/-- Normalized probability measure `(1 - θ)⁻¹ μ₀(θ, t) dt` on the left boundary of the strip. -/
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

/-- Normalized probability measure `θ⁻¹ μ₁(θ, t) dt` on the right boundary of the strip. -/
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

/-- Replacing `θ` by `1 - θ` exchanges the two strip Poisson probability measures. -/
theorem stripPoissonMeasure₀_eq_stripPoissonMeasure₁_one_sub (θ : ℝ) :
    stripPoissonMeasure₀ θ = stripPoissonMeasure₁ (1 - θ) := by
  simp_rw [stripPoissonMeasure₀, stripPoissonMeasure₁,
    stripPoissonKernel₀_eq_stripPoissonKernel₁_one_sub]

/-- Replacing `θ` by `1 - θ` exchanges the two strip Poisson probability measures. -/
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

/-- Integrability against `stripPoissonMeasure₁ θ` is equivalent to integrability of the
`stripPoissonKernel₁ θ`-weighted function. -/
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

/-- Integrability against `stripPoissonMeasure₀ θ` is equivalent to integrability of the
`stripPoissonKernel₀ θ`-weighted function. -/
theorem integrable_stripPoissonMeasure₀_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (f : ℝ → E) :
    Integrable f (stripPoissonMeasure₀ θ) ↔
      Integrable (fun t ↦ stripPoissonKernel₀ θ t • f t) := by
  rw [stripPoissonMeasure₀_eq_stripPoissonMeasure₁_one_sub,
    integrable_stripPoissonMeasure₁_iff (sub_mem_Ioo_zero_iff_right.2 hθ)]
  simp_rw [stripPoissonKernel₀_eq_stripPoissonKernel₁_one_sub]

/-- Bochner integration against `stripPoissonMeasure₁ θ` equals `θ⁻¹` times integration against
`stripPoissonKernel₁ θ`. -/
theorem integral_stripPoissonMeasure₁ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (f : ℝ → E) :
    ∫ t, f t ∂stripPoissonMeasure₁ θ = θ⁻¹ • ∫ t, stripPoissonKernel₁ θ t • f t := by
  rw [stripPoissonMeasure₁, integral_withDensity_eq_integral_toReal_smul
    ((continuous_stripPoissonKernel₁ hθ).const_mul _).measurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hθ.1.le)
    (stripPoissonKernel₁_pos hθ _).le), mul_smul, integral_smul]

/-- Bochner integration against `stripPoissonMeasure₀ θ` equals `(1 - θ)⁻¹` times integration
against `stripPoissonKernel₀ θ`. -/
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

/-- Circle-integrability on the unit circle is equivalent to integrability against both strip
Poisson kernels along the boundary lines of the strip. -/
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
    hIoc, and_comm, (rightBoundary_pullback hθ ψ).1, (leftBoundary_pullback hθ ψ).1]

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
  rw [circleAverage_def, hsplit, (leftBoundary_pullback hθ ψ).2,
    (rightBoundary_pullback hθ ψ).2, ← smul_add, inv_smul_smul₀ two_pi_pos.ne']

/-! ### Gluing strip boundary data onto the unit circle -/

private def unitDiscToExpStrip (θ : ℝ) (w : ℂ) : ℂ :=
  (exp (I * π * θ) - w * exp (-I * π * θ)) / (1 - w)

private theorem exp_I_pi_sub_exp_neg_I_pi_ne_zero {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    exp (I * π * θ) - exp (-I * π * θ) ≠ 0 := by
  rw [exp_I_mul_pi_ofReal, exp_neg_I_mul_pi_ofReal,
    show (Real.cos (π * θ) : ℂ) + Real.sin (π * θ) * I -
      ((Real.cos (π * θ) : ℂ) - Real.sin (π * θ) * I) =
      2 * I * Real.sin (π * θ) by ring]
  exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
    (ofReal_ne_zero.2 (sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2).ne')

private theorem unitDiscToExpStrip_eq_of_ne_one (θ : ℝ) {w : ℂ} (hw : w ≠ 1) :
    unitDiscToExpStrip θ w = Real.sin (π * θ) * (I * (1 + w) / (1 - w)) + Real.cos (π * θ) := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.2 hw.symm
  rw [unitDiscToExpStrip, exp_I_mul_pi_ofReal, exp_neg_I_mul_pi_ofReal]
  field_simp [h1w]
  ring

private theorem expNorm_unitDiscToExpStrip {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {w : ℂ} (hw : w ≠ 1) :
    expNorm θ (unitDiscToExpStrip θ w) = I * (1 + w) / (1 - w) := by
  have hs : (Real.sin (π * θ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2).ne'
  rw [unitDiscToExpStrip_eq_of_ne_one θ hw, expNorm, add_sub_cancel_right,
    mul_div_cancel_left₀ _ hs]

private theorem stripToUnitDisc_cayley_im_nonneg {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {w : ℂ}
    (hw : 0 ≤ w.im) :
    (w - exp (I * π * θ)) / (w - exp (-I * π * θ)) ≠ 1 ∧
      unitDiscToExpStrip θ ((w - exp (I * π * θ)) / (w - exp (-I * π * θ))) = w := by
  have him : 0 ≤ (expNorm θ w).im := (im_expNorm hθ w).2 hw
  have hmem := bijOn_sub_I_div_add_I_im_nonneg.mapsTo him
  have hne1 : (w - exp (I * π * θ)) / (w - exp (-I * π * θ)) ≠ 1 := by
    rw [← sub_I_div_add_I_expNorm hθ]; exact hmem.2
  refine ⟨hne1, ?_⟩
  have hs : (Real.sin (π * θ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2).ne'
  rw [unitDiscToExpStrip_eq_of_ne_one θ hne1, ← sub_I_div_add_I_expNorm hθ,
    I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_of_im_nonneg him), expNorm,
    mul_div_cancel₀ _ hs, sub_add_cancel]

private theorem unitDiscToExpStrip_stripToUnitDisc {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) :
    unitDiscToExpStrip θ (stripToUnitDisc θ z) = exp (I * π * z) := by
  have him : 0 ≤ (exp (I * π * z)).im := by
    simpa [show I * ↑π * z = ↑π * (I * z) by ring] using
      ((bijOn_exp_pi_mul_add_closedStrip 0).mapsTo (I_mul_mem_closedStrip_im hz)).1
  exact (stripToUnitDisc_cayley_im_nonneg hθ him).2

/-- The inverse conformal map `w ↦ log ((exp (i π θ) - w exp (-i π θ)) / (1 - w)) / (i π)`
sending `ball 0 1` onto `verticalStrip 0 1` for `0 < θ < 1`. -/
def unitDiscToStrip (θ : ℝ) (w : ℂ) : ℂ :=
  Complex.log ((exp (I * π * θ) - w * exp (-I * π * θ)) / (1 - w)) / (I * π)

/-- Explicit formula for `unitDiscToStrip`. -/
theorem unitDiscToStrip_def (θ : ℝ) (w : ℂ) : unitDiscToStrip θ w =
    Complex.log ((exp (I * π * θ) - w * exp (-I * π * θ)) / (1 - w)) / (I * π) := (rfl)

private theorem unitDiscToStrip_eq_log_div (θ : ℝ) (w : ℂ) :
    unitDiscToStrip θ w = Complex.log (unitDiscToExpStrip θ w) / (I * π) := (rfl)

private theorem I_mul_unitDiscToStrip (θ : ℝ) (w : ℂ) :
    I * unitDiscToStrip θ w = Complex.log (unitDiscToExpStrip θ w) / π := by
  rw [unitDiscToStrip_eq_log_div, mul_div_assoc', mul_div_mul_left _ _ I_ne_zero]

private theorem im_unitDiscToExpStrip_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {w : ℂ}
    (hw : w ∈ ball 0 1) : 0 < (unitDiscToExpStrip θ w).im := by
  have hw1 : w ≠ 1 := fun h ↦ by have := mem_ball_zero_iff.1 hw; simp [h] at this
  rw [unitDiscToExpStrip_eq_of_ne_one θ hw1, add_im, mul_im, ofReal_re, ofReal_im, zero_mul,
    add_zero, ofReal_im, add_zero]
  exact mul_pos (sin_pi_mul_pos_of_pos_of_lt_one hθ.1 hθ.2)
    (bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw)

/-- For `0 < θ < 1`, `unitDiscToStrip θ` is complex-differentiable at every point of `ball 0 1`. -/
theorem differentiableAt_unitDiscToStrip {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {w : ℂ}
    (hw : w ∈ ball 0 1) : DifferentiableAt ℂ (unitDiscToStrip θ) w := by
  have hw1 : (1 - w : ℂ) ≠ 0 := sub_ne_zero.2 fun h ↦ by
    have := mem_ball_zero_iff.1 hw; simp [← h] at this
  have hlog : DifferentiableAt ℂ Complex.log (unitDiscToExpStrip θ w) :=
    Complex.differentiableAt_log
      (Complex.mem_slitPlane_iff.2 (Or.inr (im_unitDiscToExpStrip_pos hθ hw).ne'))
  have hnum : DifferentiableAt ℂ (unitDiscToExpStrip θ) w :=
    ((differentiableAt_const _).sub (differentiableAt_id.mul_const _)).div
      ((differentiableAt_const _).sub differentiableAt_id) hw1
  rw [show unitDiscToStrip θ = fun u ↦ (Complex.log ∘ unitDiscToExpStrip θ) u / (I * π) from
    funext (unitDiscToStrip_eq_log_div θ)]
  exact (hlog.comp w hnum).div_const (I * π)

/-- `unitDiscToStrip θ` is complex-differentiable on the open unit disc `ball 0 1`. -/
theorem differentiableOn_unitDiscToStrip {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    DifferentiableOn ℂ (unitDiscToStrip θ) (ball 0 1) :=
  fun _ hw ↦ (differentiableAt_unitDiscToStrip hθ hw).differentiableWithinAt

/-- For `0 < θ < 1`, `unitDiscToStrip θ` maps `ball 0 1` into `verticalStrip 0 1`. -/
theorem unitDiscToStrip_mem_verticalStrip {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {w : ℂ}
    (hw : w ∈ ball 0 1) : unitDiscToStrip θ w ∈ verticalStrip 0 1 := by
  have hmem := ((bijOn_exp_pi_mul_add_strip 0).symm
    (invOn_log_sub_div_pi_exp_pi_mul_add_strip 0).symm).mapsTo (im_unitDiscToExpStrip_pos hθ hw)
  rw [mem_verticalStrip_iff, show (unitDiscToStrip θ w).re = (I * unitDiscToStrip θ w).im by simp]
  simpa [I_mul_unitDiscToStrip] using hmem

/-- `unitDiscToStrip θ` is a right inverse of `stripToUnitDisc θ` on `ball 0 1`. -/
@[simp]
theorem stripToUnitDisc_unitDiscToStrip {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {w : ℂ}
    (hw : w ∈ ball 0 1) : stripToUnitDisc θ (unitDiscToStrip θ w) = w := by
  have hw1 : w ≠ 1 := fun h ↦ by have := mem_ball_zero_iff.1 hw; simp [h] at this
  have hexp : exp (I * π * unitDiscToStrip θ w) = unitDiscToExpStrip θ w := by
    rw [show I * ↑π * unitDiscToStrip θ w = ↑π * (I * unitDiscToStrip θ w) by ring,
      I_mul_unitDiscToStrip]
    simpa using (invOn_log_sub_div_pi_exp_pi_mul_add_strip 0).2 (im_unitDiscToExpStrip_pos hθ hw)
  rw [stripToUnitDisc, hexp, ← sub_I_div_add_I_expNorm hθ, expNorm_unitDiscToExpStrip hθ hw1,
    sub_I_div_add_I_I_mul_one_add_div_one_sub hw1]

/-- `unitDiscToStrip θ` is a left inverse of `stripToUnitDisc θ` on `verticalStrip 0 1`. -/
@[simp]
theorem unitDiscToStrip_stripToUnitDisc {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {z : ℂ}
    (hz : z ∈ verticalStrip 0 1) : unitDiscToStrip θ (stripToUnitDisc θ z) = z := by
  have hlog := (invOn_log_sub_div_pi_exp_pi_mul_add_strip 0).1 (I_mul_mem_strip_im hz)
  have hiz : I * unitDiscToStrip θ (stripToUnitDisc θ z) = I * z := by
    rw [I_mul_unitDiscToStrip,
      unitDiscToExpStrip_stripToUnitDisc hθ (verticalStrip_subset_verticalClosedStrip 0 1 hz),
      show I * ↑π * z = ↑π * (I * z) by ring]
    simpa using hlog
  exact mul_left_cancel₀ I_ne_zero hiz

/-- For `0 < θ < 1`, `stripToUnitDisc θ` is injective on `verticalStrip 0 1`. -/
theorem injOn_stripToUnitDisc {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    InjOn (stripToUnitDisc θ) (verticalStrip 0 1) :=
  Set.LeftInvOn.injOn fun _ hz ↦ unitDiscToStrip_stripToUnitDisc hθ hz

/-- For `0 < θ < 1`, `stripToUnitDisc θ` maps `verticalStrip 0 1` onto `ball 0 1`. -/
theorem surjOn_stripToUnitDisc {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    SurjOn (stripToUnitDisc θ) (verticalStrip 0 1) (ball 0 1) :=
  fun u hu ↦ ⟨unitDiscToStrip θ u, unitDiscToStrip_mem_verticalStrip hθ hu,
    stripToUnitDisc_unitDiscToStrip hθ hu⟩

/-- For `0 < θ < 1`, `stripToUnitDisc θ` maps `verticalStrip 0 1` bijectively onto `ball 0 1`. -/
theorem bijOn_stripToUnitDisc {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    BijOn (stripToUnitDisc θ) (verticalStrip 0 1) (ball 0 1) :=
  ⟨fun _ hz ↦ stripToUnitDisc_mem_ball hθ hz, injOn_stripToUnitDisc hθ,
    surjOn_stripToUnitDisc hθ⟩

private theorem cayley_ofReal {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (r : ℝ) :
    ((r : ℂ) - exp (I * π * θ)) / ((r : ℂ) - exp (-I * π * θ)) ≠ 1 ∧
      (unitDiscToExpStrip θ (((r : ℂ) - exp (I * π * θ)) / ((r : ℂ) - exp (-I * π * θ)))).re =
        r := by
  have h := stripToUnitDisc_cayley_im_nonneg hθ (by simp : 0 ≤ (r : ℂ).im)
  exact ⟨h.1, by rw [h.2, ofReal_re]⟩

private theorem abs_re_unitDiscToExpStrip_of_mem_sphere (θ : ℝ) {w : ℂ} (hw : w ∈ sphere 0 1) :
    |(unitDiscToExpStrip θ w).re| = ‖unitDiscToExpStrip θ w‖ := by
  rcases eq_or_ne w 1 with rfl | hw1
  · simp [unitDiscToExpStrip]
  have him : (unitDiscToExpStrip θ w).im = 0 := by
    rw [unitDiscToExpStrip_eq_of_ne_one θ hw1,
      ← Complex.ofReal_inverseCayleyCoord (mem_sphere_zero_iff_norm.1 hw),
      ← ofReal_mul, ← ofReal_add, ofReal_im]
  rw [← Complex.re_add_im (unitDiscToExpStrip θ w), him]; simp

private def glueBoundary {α : Type*} (θ : ℝ) (cBot cTop : α) (u₀ u₁ : ℝ → α) (w : ℂ) : α :=
  let x := (unitDiscToExpStrip θ w).re
  if w = 1 then cBot else if x = 0 then cTop
  else if 0 < x then u₀ (-Real.log x / π) else u₁ (-Real.log (-x) / π)

private theorem glueBoundary_stripToUnitDisc_mul_I {α : Type*} {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (cBot cTop : α) (u₀ u₁ : ℝ → α) (t : ℝ) :
    glueBoundary θ cBot cTop u₀ u₁ (stripToUnitDisc θ (t * I)) = u₀ t := by
  obtain ⟨hne1, hx⟩ := cayley_ofReal hθ (Real.exp (-π * t))
  rw [stripToUnitDisc_def, exp_I_mul_pi_mul_I]
  simp only [glueBoundary, hx, hne1, (Real.exp_pos _).ne', ↓reduceIte, Real.exp_pos, Real.log_exp]
  congr 1; field_simp [pi_pos.ne']

private theorem glueBoundary_stripToUnitDisc_one_add_mul_I {α : Type*} {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (cBot cTop : α) (u₀ u₁ : ℝ → α) (t : ℝ) :
    glueBoundary θ cBot cTop u₀ u₁ (stripToUnitDisc θ (1 + t * I)) = u₁ t := by
  obtain ⟨hne1, hx⟩ := cayley_ofReal hθ (-Real.exp (-π * t))
  have hneg : -Real.exp (-π * t) < 0 := neg_lt_zero.2 (Real.exp_pos _)
  rw [stripToUnitDisc_def, exp_I_mul_pi_one_add_mul_I, ← ofReal_neg]
  simp only [glueBoundary, hx, hne1, hneg.ne, ↓reduceIte, not_lt.2 hneg.le, neg_neg, Real.log_exp]
  congr 1; field_simp [pi_pos.ne']

private theorem glueBoundary_mem_of_ne {α : Type*} {θ : ℝ} {cBot cTop : α} {u₀ u₁ : ℝ → α}
    {s : Set α} {w : ℂ} (hw : w ≠ 1) (hx : (unitDiscToExpStrip θ w).re ≠ 0)
    (h₀ : u₀ (-Real.log |(unitDiscToExpStrip θ w).re| / π) ∈ s)
    (h₁ : u₁ (-Real.log |(unitDiscToExpStrip θ w).re| / π) ∈ s) :
    glueBoundary θ cBot cTop u₀ u₁ w ∈ s := by
  simp only [glueBoundary, hw, hx, ↓reduceIte]
  split_ifs with hpos
  · rwa [abs_of_pos hpos] at h₀
  · rwa [abs_of_neg (lt_of_le_of_ne (not_lt.1 hpos) hx)] at h₁

private theorem continuousWithinAt_glueBoundary_one {α : Type*} [TopologicalSpace α]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {cBot cTop : α} {u₀ u₁ : ℝ → α}
    (hu₀ : Tendsto u₀ atBot (𝓝 cBot)) (hu₁ : Tendsto u₁ atBot (𝓝 cBot)) :
    ContinuousWithinAt (glueBoundary θ cBot cTop u₀ u₁) (sphere 0 1) 1 := by
  rw [ContinuousWithinAt, Filter.tendsto_iff_forall_eventually_mem]
  simp only [glueBoundary, ↓reduceIte]
  intro s hs
  obtain ⟨T, hT⟩ := Filter.mem_atBot_sets.1 ((hu₀.eventually hs).and (hu₁.eventually hs))
  set B := max 1 (Real.exp (-π * T))
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hpos : 0 < ‖exp (I * π * θ) - (1 : ℂ) * exp (-I * π * θ)‖ := by
    simpa using norm_pos_iff.2 (exp_I_pi_sub_exp_neg_I_pi_ne_zero hθ)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds
      (((by fun_prop : Continuous fun w : ℂ ↦ ‖exp (I * π * θ) - w * exp (-I * π * θ)‖).tendsto
        1).eventually_const_lt (half_lt_self hpos)),
    eventually_nhdsWithin_of_eventually_nhds
      (((by fun_prop : Continuous fun w : ℂ ↦ ‖(1 : ℂ) - w‖).tendsto 1).eventually_lt_const
        (by simp only [sub_self, norm_zero]; exact div_pos (half_pos hpos) hB))] with w hw hnum hden
  by_cases hw1 : w = 1
  · simpa [hw1] using mem_of_mem_nhds hs
  have hgt : B < |(unitDiscToExpStrip θ w).re| := by
    rw [abs_re_unitDiscToExpStrip_of_mem_sphere θ hw, unitDiscToExpStrip, norm_div,
      lt_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hw1)))]
    linarith [(lt_div_iff₀ hB).1 hden]
  have hlog : -Real.log |(unitDiscToExpStrip θ w).re| / π ≤ T := by
    have hle := Real.log_exp (-π * T) ▸ Real.log_le_log (Real.exp_pos _)
      ((le_max_right 1 _).trans hgt.le)
    rw [div_le_iff₀ pi_pos]; linarith
  exact glueBoundary_mem_of_ne hw1 (abs_pos.1 (hB.trans hgt)) (hT _ hlog).1 (hT _ hlog).2

private theorem continuousOn_glueBoundary {α : Type*} [TopologicalSpace α]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {cBot cTop : α} {u₀ u₁ : ℝ → α}
    (hu₀c : Continuous u₀) (hu₁c : Continuous u₁)
    (hu₀_bot : Tendsto u₀ atBot (𝓝 cBot)) (hu₁_bot : Tendsto u₁ atBot (𝓝 cBot))
    (hu₀_top : Tendsto u₀ atTop (𝓝 cTop)) (hu₁_top : Tendsto u₁ atTop (𝓝 cTop)) :
    ContinuousOn (glueBoundary θ cBot cTop u₀ u₁) (sphere 0 1) := by
  intro w₀ _
  by_cases hw₀1 : w₀ = 1
  · exact hw₀1 ▸ continuousWithinAt_glueBoundary_one hθ hu₀_bot hu₁_bot
  have hcx : ContinuousAt (fun w ↦ (unitDiscToExpStrip θ w).re) w₀ :=
    Complex.continuous_re.continuousAt.comp
      ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 (Ne.symm hw₀1)))
  rcases lt_trichotomy ((unitDiscToExpStrip θ w₀).re) 0 with hneg | hzero | hpos
  · refine ((hu₁c.continuousAt.comp (f := fun w ↦ -Real.log (-(unitDiscToExpStrip θ w).re) / π)
      (((Real.continuousAt_log (neg_pos.2 hneg).ne').comp
        (f := fun w ↦ -(unitDiscToExpStrip θ w).re) hcx.neg).neg.div_const π)).congr_of_eventuallyEq
      ?_).continuousWithinAt
    filter_upwards [eventually_ne_nhds hw₀1, hcx.eventually_lt_const hneg] with w hw1 hlt
    simp [glueBoundary, hw1, hlt.ne, not_lt.2 hlt.le]
  · refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
    simp only [glueBoundary, hw₀1, hzero, ↓reduceIte]
    intro s hs
    obtain ⟨T, hT⟩ := Filter.mem_atTop_sets.1 ((hu₀_top.eventually hs).and (hu₁_top.eventually hs))
    filter_upwards [eventually_ne_nhds hw₀1,
      (continuous_abs.continuousAt.comp hcx).eventually_lt_const
        (by simp [hzero, Real.exp_pos] : |(unitDiscToExpStrip θ w₀).re| < Real.exp (-π * T))]
      with w hw1 hw
    by_cases hx : (unitDiscToExpStrip θ w).re = 0
    · simpa [hw1, hx] using mem_of_mem_nhds hs
    have hlog : T ≤ -Real.log |(unitDiscToExpStrip θ w).re| / π := by
      have hle := Real.log_exp (-π * T) ▸ Real.log_le_log (abs_pos.2 hx) hw.le
      rw [le_div_iff₀ pi_pos]; linarith
    exact glueBoundary_mem_of_ne hw1 hx (hT _ hlog).1 (hT _ hlog).2
  · refine ((hu₀c.continuousAt.comp (f := fun w ↦ -Real.log ((unitDiscToExpStrip θ w).re) / π)
      (((Real.continuousAt_log hpos.ne').comp (f := fun w ↦ (unitDiscToExpStrip θ w).re)
        hcx).neg.div_const π)).congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [eventually_ne_nhds hw₀1, hcx.eventually_const_lt hpos] with w hw1 hgt
    simp [glueBoundary, hw1, hgt.ne', hgt]

/-- Given continuous functions `u₀, u₁ : ℝ → α` on the two boundary lines of the strip that share
common limits at `-∞` and at `+∞`, there exists `ψ : ℂ → α` continuous on `sphere 0 1` whose
pullbacks along `t ↦ stripToUnitDisc θ (t * I)` and `t ↦ stripToUnitDisc θ (1 + t * I)` are `u₀`
and `u₁`. -/
theorem exists_continuousOn_sphere_comp_stripToUnitDisc {α : Type*} [TopologicalSpace α]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {cBot cTop : α} {u₀ u₁ : ℝ → α}
    (hu₀ : Continuous u₀) (hu₁ : Continuous u₁)
    (hu₀_bot : Tendsto u₀ atBot (𝓝 cBot)) (hu₁_bot : Tendsto u₁ atBot (𝓝 cBot))
    (hu₀_top : Tendsto u₀ atTop (𝓝 cTop)) (hu₁_top : Tendsto u₁ atTop (𝓝 cTop)) :
    ∃ ψ : ℂ → α, ContinuousOn ψ (sphere 0 1) ∧
      (∀ t : ℝ, ψ (stripToUnitDisc θ (t * I)) = u₀ t) ∧
      ∀ t : ℝ, ψ (stripToUnitDisc θ (1 + t * I)) = u₁ t :=
  ⟨glueBoundary θ cBot cTop u₀ u₁,
    continuousOn_glueBoundary hθ hu₀ hu₁ hu₀_bot hu₁_bot hu₀_top hu₁_top,
    glueBoundary_stripToUnitDisc_mul_I hθ cBot cTop u₀ u₁,
    glueBoundary_stripToUnitDisc_one_add_mul_I hθ cBot cTop u₀ u₁⟩

end TauCeti

end
