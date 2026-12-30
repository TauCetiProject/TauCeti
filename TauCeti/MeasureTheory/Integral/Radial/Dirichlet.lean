/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Zonal
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Integral.Radial.Basic

/-!
# Dirichlet integrals of a radial function times the cosine of the polar angle

Let `E` be a real inner product space of dimension `n`, let `e : E`, and let `g` be a function on
the half-line that is differentiable on `(0, ∞)`. For a unit vector `e` the function
`u x = g ‖x‖ * (⟪e, x⟫ / ‖x‖)` is `g(r) cos θ` in polar coordinates with axis `e`; it is the
simplest function that is not radial. Away from the origin its gradient has the radial part
`g'(r) cos θ` and a tangential part of length `|g(r) sin θ / r|`. The mean of `cos² θ` over a sphere
is `1 / n`, so for every radial weight `w`

`∫ w(‖x‖) ‖∇u‖² = n⁻¹ ∫ w(‖x‖) (g'(‖x‖)² + (n - 1) g(‖x‖)² / ‖x‖²)`.

This turns the integrals in Hardy's inequality and in its ground state form into integrals on the
half-line, for functions on which the angular part of the gradient is not zero.

## Main results

* `DifferentiableOn.integrable_comp_norm_mul_sq_norm_fderiv_comp_norm_mul_inner_div_norm`,
  `MeasureTheory.Measure.integral_comp_norm_mul_sq_norm_fderiv_comp_norm_mul_inner_div_norm`:
  integrability of the weighted Dirichlet integrand and the weighted Dirichlet integral.

The pointwise formula for `‖∇u‖²` is
`DifferentiableAt.sq_norm_fderiv_comp_norm_mul_inner_div_norm`, and the integral of `cos² θ` against
a radial weight is `MeasureTheory.Measure.integral_comp_norm_mul_sq_inner_div_norm`.
-/

public section

open MeasureTheory Module Set TauCeti
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integrability of the weighted Dirichlet integrand of `u x = g ‖x‖ * (⟪e, x⟫ / ‖x‖)`: for every
radial weight `w` and every `g` differentiable on `(0, ∞)`, the function `w(‖x‖) ‖∇u‖²` is
integrable if the radial function `w(‖x‖) (g'(‖x‖)² + (n - 1) (g(‖x‖) / ‖x‖)²)` is. The value of the
integral is
`MeasureTheory.Measure.integral_comp_norm_mul_sq_norm_fderiv_comp_norm_mul_inner_div_norm`. -/
theorem DifferentiableOn.integrable_comp_norm_mul_sq_norm_fderiv_comp_norm_mul_inner_div_norm
    {μ : Measure E} [μ.IsAddHaarMeasure] {w g : ℝ → ℝ} (hg : DifferentiableOn ℝ g (Ioi 0)) (e : E)
    (hw : Integrable (fun x : E ↦
      w ‖x‖ * (deriv g ‖x‖ ^ 2 + (finrank ℝ E - 1) * (g ‖x‖ / ‖x‖) ^ 2)) μ) :
    Integrable (fun x ↦ w ‖x‖ * ‖fderiv ℝ (fun y ↦ g ‖y‖ * (⟪e, y⟫ / ‖y‖)) x‖ ^ 2) μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim e 0]
  -- The integrand is bounded by `‖e‖²` times the radial one.
  set u : E → ℝ := fun y ↦ g ‖y‖ * (⟪e, y⟫ / ‖y‖)
  set P : E → ℝ := fun x ↦ _root_.deriv g ‖x‖ ^ 2 + (finrank ℝ E - 1) * (g ‖x‖ / ‖x‖) ^ 2
  have hP (x : E) : 0 ≤ P x := by
    have : (0 : ℝ) ≤ finrank ℝ E - 1 := sub_nonneg.2 (Nat.one_le_cast.2 finrank_pos)
    positivity
  have hle {x : E} (hx : x ≠ 0) : ‖fderiv ℝ u x‖ ^ 2 ≤ P x * ‖e‖ ^ 2 := by
    rw [(hg.differentiableAt
      (Ioi_mem_nhds (norm_pos_iff.2 hx))).sq_norm_fderiv_comp_norm_mul_inner_div_norm hx]
    have h1 : (⟪e, x⟫ / ‖x‖) ^ 2 ≤ ‖e‖ ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity), ← mul_pow, sq_le_sq, abs_mul, abs_norm, abs_norm]
      exact abs_real_inner_le_norm e x
    linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (_root_.deriv g ‖x‖)),
      mul_le_mul_of_nonneg_left (sq_norm_sub_sq_inner_div_norm_le hx e)
        (sq_nonneg (g ‖x‖ / ‖x‖))]
  have hgm : AEMeasurable (fun x : E ↦ g ‖x‖) μ := by
    rw [← restrict_compl_singleton (μ := μ) (0 : E)]
    exact (hg.continuousOn.comp continuous_norm.continuousOn fun x hx ↦
      norm_pos_iff.2 hx).aemeasurable (measurableSet_singleton _).compl
  have hm : AEMeasurable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2 / P x) μ :=
    ((measurable_fderiv ℝ u).norm.pow_const 2).aemeasurable.div
      ((((measurable_deriv g).comp measurable_norm).pow_const 2).aemeasurable.add
        (((hgm.div measurable_norm.aemeasurable).pow_const 2).const_mul _))
  refine (hw.mul_bdd (c := ‖e‖ ^ 2) hm.aestronglyMeasurable ?_).congr ?_
  · filter_upwards [μ.ae_ne 0] with x hx
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hP x))]
    exact div_le_of_le_mul₀ (hP x) (sq_nonneg _) (by linarith [hle hx])
  · filter_upwards [μ.ae_ne 0] with x hx
    rcases (hP x).eq_or_lt with h0 | h0
    · have h1 := hle hx
      rw [← h0, zero_mul] at h1
      simp [h1.antisymm (sq_nonneg _)]
    · rw [mul_assoc, mul_div_cancel₀ _ h0.ne']

/-- **The weighted Dirichlet integral of `g(r) cos θ`.** On an inner product space of dimension `n`,
for every radial weight `w` and every `g` differentiable on `(0, ∞)`, the function
`u x = g ‖x‖ * (⟪e, x⟫ / ‖x‖)` satisfies
`∫ w(‖x‖) ‖∇u‖² = (‖e‖² / n) ∫ w(‖x‖) (g'(‖x‖)² + (n - 1) (g(‖x‖) / ‖x‖)²)`. -/
theorem MeasureTheory.Measure.integral_comp_norm_mul_sq_norm_fderiv_comp_norm_mul_inner_div_norm
    (μ : Measure E) [μ.IsAddHaarMeasure] (w : ℝ → ℝ) {g : ℝ → ℝ}
    (hg : DifferentiableOn ℝ g (Ioi 0)) (e : E) :
    ∫ x, w ‖x‖ * ‖fderiv ℝ (fun y ↦ g ‖y‖ * (⟪e, y⟫ / ‖y‖)) x‖ ^ 2 ∂μ =
      ‖e‖ ^ 2 / finrank ℝ E *
        ∫ x, w ‖x‖ * (deriv g ‖x‖ ^ 2 + (finrank ℝ E - 1) * (g ‖x‖ / ‖x‖) ^ 2) ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim e 0]
  by_cases hF : Integrable
      (fun x ↦ w ‖x‖ * ‖fderiv ℝ (fun y ↦ g ‖y‖ * (⟪e, y⟫ / ‖y‖)) x‖ ^ 2) μ
  swap
  · rw [integral_undef hF, integral_undef
      (mt (hg.integrable_comp_norm_mul_sq_norm_fderiv_comp_norm_mul_inner_div_norm e) hF), mul_zero]
  rw [← integral_const_mul]
  refine integral_eq_integral_comp_norm_of_integral_uniformSphereMeasure
    (h := fun r ↦ ‖e‖ ^ 2 / finrank ℝ E *
      (w r * (deriv g r ^ 2 + (finrank ℝ E - 1) * (g r / r) ^ 2)))
    (fun r hr ↦ ?_) fun _ ↦ hF
  -- On the sphere of radius `r` the integrand is affine in `cos² θ`, whose mean is `‖e‖² / n`.
  have hpt (ω : Metric.sphere (0 : E) 1) :
      w ‖r • (ω : E)‖ * ‖fderiv ℝ (fun y ↦ g ‖y‖ * (⟪e, y⟫ / ‖y‖)) (r • (ω : E))‖ ^ 2 =
        w r * (g r / r) ^ 2 * ‖e‖ ^ 2 +
          w r * (deriv g r ^ 2 - (g r / r) ^ 2) * (⟪e, (ω : E)⟫ * ⟪e, (ω : E)⟫) := by
    have hω : ‖r • (ω : E)‖ = r := norm_smul_of_mem_sphere hr.le ω
    rw [DifferentiableAt.sq_norm_fderiv_comp_norm_mul_inner_div_norm
        (hω.symm ▸ hg.differentiableAt (Ioi_mem_nhds hr)) (norm_ne_zero_iff.1 (hω.symm ▸ hr.ne')),
      hω, real_inner_smul_right, mul_div_cancel_left₀ _ hr.ne']
    ring
  have hint : Integrable (fun ω : Metric.sphere (0 : E) 1 ↦ ⟪e, (ω : E)⟫ * ⟪e, (ω : E)⟫)
      (Probability.uniformSphereMeasure E) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hn : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  simp only [hpt]
  rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul (w r * (_ - _)),
    Probability.integral_inner_mul_inner_uniformSphereMeasure, real_inner_self_eq_norm_sq]
  simp only [integral_const, probReal_univ, one_smul]
  field_simp
  ring
