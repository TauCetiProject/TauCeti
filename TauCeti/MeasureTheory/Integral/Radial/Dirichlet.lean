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
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Integral.Radial.Basic

/-!
# Dirichlet integrals of a radial function times the cosine of the polar angle

Let `E` be a real inner product space of dimension `n`, let `e : E`, and let `g` be a function on
the half-line. For a unit vector `e` the function `u x = g ‖x‖ * (⟪e, x⟫ / ‖x‖)` is `g(r) cos θ` in
polar coordinates with axis `e`; it is the simplest function that is not radial. Its gradient has
the radial part `g'(r) cos θ` and a tangential part of length `|g(r) sin θ / r|`. The mean of
`cos² θ` over a sphere is `1 / n`, so for every radial weight `w`

`∫ w(‖x‖) ‖∇u‖² = n⁻¹ ∫ w(‖x‖) (g'(‖x‖)² + (n - 1) g(‖x‖)² / ‖x‖²)`.

This turns the integrals in Hardy's inequality and in its ground state form into integrals on the
half-line, for functions on which the angular part of the gradient is not zero.

## Main results

* `TauCeti.sq_norm_fderiv_comp_norm_mul_inner_div_norm`: the square of the length of the gradient.
* `TauCeti.integral_comp_norm_mul_sq_inner_div_norm`: the integral of `cos² θ` against a radial
  weight.
* `TauCeti.integral_comp_norm_mul_sq_norm_fderiv_inner_div_norm`: the weighted Dirichlet integral.
-/

public section

open MeasureTheory Module Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Away from the origin, the square of the length of the gradient of `g(r) cos θ` is
`g'(r)² cos² θ + (g(r) / r)² sin² θ`. Here `cos θ` is `⟪e, x⟫ / ‖x‖`, and the vector `e` need not be
a unit vector. -/
theorem sq_norm_fderiv_comp_norm_mul_inner_div_norm {g : ℝ → ℝ} {x : E}
    (hg : DifferentiableAt ℝ g ‖x‖) (hx : x ≠ 0) (e : E) :
    ‖fderiv ℝ (fun y ↦ g ‖y‖ * (⟪e, y⟫ / ‖y‖)) x‖ ^ 2 =
      deriv g ‖x‖ ^ 2 * (⟪e, x⟫ / ‖x‖) ^ 2 +
        (g ‖x‖ / ‖x‖) ^ 2 * (‖e‖ ^ 2 - (⟪e, x⟫ / ‖x‖) ^ 2) := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hn := hasFDerivAt_norm_of_ne hx
  have hi : HasFDerivAt (fun y : E ↦ ⟪e, y⟫) (innerSL ℝ e) x := (innerSL ℝ e).hasFDerivAt
  have hinv := (hasDerivAt_inv hr).comp_hasFDerivAt x hn
  -- The gradient is a combination of `x` and `e`.
  have h : HasFDerivAt (fun y ↦ g ‖y‖ * (⟪e, y⟫ / ‖y‖))
      (innerSL ℝ ((⟪e, x⟫ / ‖x‖ ^ 2 * (deriv g ‖x‖ - g ‖x‖ / ‖x‖)) • x +
        (g ‖x‖ / ‖x‖) • e)) x := by
    refine ((hg.hasDerivAt.comp_hasFDerivAt x hn).mul (hi.mul hinv)).congr_fderiv ?_
    ext v
    simp only [Function.comp_apply, neg_smul, smul_neg, smul_add, Pi.mul_apply, add_apply,
      neg_apply, smul_apply, coe_innerSL_apply, smul_eq_mul, map_add, map_smul]
    field_simp
    ring
  rw [h.fderiv, innerSL_apply_norm, norm_add_sq_real]
  simp only [norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, Real.norm_eq_abs,
    sq_abs, real_inner_comm x e]
  field_simp
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The square of `cos θ = ⟪e, x⟫ / ‖x‖` has mean `‖e‖² / n` against every radial weight. -/
theorem integral_comp_norm_mul_sq_inner_div_norm (μ : Measure E) [μ.IsAddHaarMeasure]
    (w : ℝ → ℝ) (e : E) :
    ∫ x, w ‖x‖ * (⟪e, x⟫ / ‖x‖) ^ 2 ∂μ = ‖e‖ ^ 2 / finrank ℝ E * ∫ x, w ‖x‖ ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim _ (0 : E)]
  have h := integral_bilinear_self_mul_radial μ (stdOrthonormalBasis ℝ E)
    ((innerSL ℝ e).smulRight (innerSL ℝ e)) fun r ↦ w r / r ^ 2
  have hsum : ∑ i, ⟪e, stdOrthonormalBasis ℝ E i⟫ * ⟪e, stdOrthonormalBasis ℝ E i⟫ = ‖e‖ ^ 2 := by
    simp only [← pow_two]
    exact (stdOrthonormalBasis ℝ E).sum_sq_inner_left e
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_apply, smul_eq_mul,
    hsum] at h
  convert h using 2
  · ext x
    ring
  · refine integral_congr_ae ?_
    filter_upwards [μ.ae_ne 0] with x hx
    field_simp [norm_ne_zero_iff.2 hx]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- In dimension one `cos² θ` is constant, so `sin² θ` is at most `n - 1` in every dimension. -/
private theorem sq_norm_sub_sq_inner_div_norm_le [Module.Finite ℝ E] {x : E} (hx : x ≠ 0) (e : E) :
    ‖e‖ ^ 2 - (⟪e, x⟫ / ‖x‖) ^ 2 ≤ (finrank ℝ E - 1) * ‖e‖ ^ 2 := by
  have : Nontrivial E := ⟨x, 0, hx⟩
  rcases (Nat.succ_le_of_lt (finrank_pos (R := ℝ) (M := E))).eq_or_lt with h1 | h1
  · obtain ⟨t, rfl⟩ := exists_smul_eq_of_finrank_eq_one h1.symm hx e
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, ← h1]
    field_simp [norm_ne_zero_iff.2 hx]
    simp
  · have h2 : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast h1
    nlinarith [sq_nonneg (⟪e, x⟫ / ‖x‖), sq_nonneg ‖e‖]

/-- The integrand on the left of the weighted Dirichlet integral is bounded by `‖e‖²` times the one
on the right, so it is integrable if that one is. -/
private theorem integrable_comp_norm_mul_sq_norm_fderiv {μ : Measure E} [μ.IsAddHaarMeasure]
    [Nontrivial E] {w g : ℝ → ℝ} (hg : DifferentiableOn ℝ g (Ioi 0)) (e : E)
    (hw : Integrable (fun x : E ↦
      w ‖x‖ * (deriv g ‖x‖ ^ 2 + (finrank ℝ E - 1) * (g ‖x‖ / ‖x‖) ^ 2)) μ) :
    Integrable (fun x ↦ w ‖x‖ * ‖fderiv ℝ (fun y ↦ g ‖y‖ * (⟪e, y⟫ / ‖y‖)) x‖ ^ 2) μ := by
  set u : E → ℝ := fun y ↦ g ‖y‖ * (⟪e, y⟫ / ‖y‖)
  set P : E → ℝ := fun x ↦ deriv g ‖x‖ ^ 2 + (finrank ℝ E - 1) * (g ‖x‖ / ‖x‖) ^ 2
  have hP (x : E) : 0 ≤ P x := by
    have : (0 : ℝ) ≤ finrank ℝ E - 1 := sub_nonneg.2 (Nat.one_le_cast.2 finrank_pos)
    positivity
  have hle {x : E} (hx : x ≠ 0) : ‖fderiv ℝ u x‖ ^ 2 ≤ P x * ‖e‖ ^ 2 := by
    rw [sq_norm_fderiv_comp_norm_mul_inner_div_norm
      (hg.differentiableAt (Ioi_mem_nhds (norm_pos_iff.2 hx))) hx]
    have h1 : (⟪e, x⟫ / ‖x‖) ^ 2 ≤ ‖e‖ ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity), ← mul_pow, sq_le_sq, abs_mul, abs_norm, abs_norm]
      exact abs_real_inner_le_norm e x
    linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (deriv g ‖x‖)),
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
theorem integral_comp_norm_mul_sq_norm_fderiv_inner_div_norm (μ : Measure E) [μ.IsAddHaarMeasure]
    (w : ℝ → ℝ) {g : ℝ → ℝ} (hg : DifferentiableOn ℝ g (Ioi 0)) (e : E) :
    ∫ x, w ‖x‖ * ‖fderiv ℝ (fun y ↦ g ‖y‖ * (⟪e, y⟫ / ‖y‖)) x‖ ^ 2 ∂μ =
      ‖e‖ ^ 2 / finrank ℝ E *
        ∫ x, w ‖x‖ * (deriv g ‖x‖ ^ 2 + (finrank ℝ E - 1) * (g ‖x‖ / ‖x‖) ^ 2) ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim e 0]
  by_cases hF : Integrable
      (fun x ↦ w ‖x‖ * ‖fderiv ℝ (fun y ↦ g ‖y‖ * (⟪e, y⟫ / ‖y‖)) x‖ ^ 2) μ
  swap
  · rw [integral_undef hF,
      integral_undef (mt (integrable_comp_norm_mul_sq_norm_fderiv hg e) hF), mul_zero]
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
    rw [sq_norm_fderiv_comp_norm_mul_inner_div_norm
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

end TauCeti
