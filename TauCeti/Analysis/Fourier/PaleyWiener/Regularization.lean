/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.PaleyWiener
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sinc regularization of entire functions

Multiplication by a scaled sinc square gives quadratic horizontal decay at the cost of a
small increase in exponential type. The regularizations converge strongly on the real
`L²` trace.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped FourierTransform Interval Topology ENNReal

namespace TauCeti

private def entireSinc (z : ℂ) : ℂ := (2 : ℂ)⁻¹ * paleyWienerFunction 1 1 z

private theorem differentiable_entireSinc : Differentiable ℂ entireSinc :=
  (differentiable_paleyWienerFunction 1 1).const_mul _

private theorem entireSinc_zero : entireSinc 0 = 1 := by
  norm_num [entireSinc, paleyWienerFunction_def, intervalIntegral.integral_const, Complex.real_smul]

private theorem norm_entireSinc_le (z : ℂ) : ‖entireSinc z‖ ≤ Real.exp |z.im| := by
  have h := norm_paleyWienerFunction_le (t := 1) zero_le_one 1 z
  simp only [Pi.one_apply, norm_one, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    sub_neg_eq_add, one_mul] at h
  rw [entireSinc, norm_mul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num]
  linarith

private theorem norm_entireSinc_mul_abs_re_le (z : ℂ) :
    ‖entireSinc z‖ * |z.re| ≤ Real.exp |z.im| := by
  by_cases hz : z = 0
  · simp [hz]
  have h : entireSinc z = sin z / z := by
    rw [entireSinc, paleyWienerFunction_one _ hz, ofReal_one, one_mul]
    ring
  rw [h, norm_div]
  calc
    _ ≤ ‖sin z‖ / ‖z‖ * ‖z‖ :=
      mul_le_mul_of_nonneg_left (abs_re_le_norm z) (div_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖sin z‖ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)
    _ ≤ _ := norm_sin_le_exp_abs_im z

/-- Multiply a function by the square of the entire sinc at scale `r`. -/
def entireSincRegularization (r : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  entireSinc (r * z) ^ 2 * F z

/-- The sinc multiplier is the transform of the constant function on `[-1,1]`, divided by two. -/
theorem entireSincRegularization_def (r : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    entireSincRegularization r F z =
      ((2 : ℂ)⁻¹ * paleyWienerFunction 1 1 (r * z)) ^ 2 * F z := by
  unfold entireSincRegularization entireSinc
  rfl

@[simp] theorem entireSincRegularization_scale_zero (F : ℂ → ℂ) :
    entireSincRegularization 0 F = F := by
  funext z
  simp [entireSincRegularization, entireSinc_zero]

@[simp] theorem entireSincRegularization_apply_zero (r : ℝ) (F : ℂ → ℂ) :
    entireSincRegularization r F 0 = F 0 := by
  simp [entireSincRegularization, entireSinc_zero]

/-- The regularization remains entire. -/
theorem differentiable_entireSincRegularization {F : ℂ → ℂ} (hF : Differentiable ℂ F) (r : ℝ) :
    Differentiable ℂ (entireSincRegularization r F) :=
  ((differentiable_entireSinc.comp (differentiable_id.const_mul _)).pow 2).mul hF

private theorem norm_sinc_sq_mul_one_add_sq_le {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    ‖entireSinc ((r : ℂ) * (x + y * I))‖ ^ 2 * (1 + x ^ 2) ≤
      (1 + r⁻¹ ^ 2) * Real.exp ((2 * r) * |y|) := by
  let n := ‖entireSinc ((r : ℂ) * (x + y * I))‖
  let e := Real.exp (r * |y|)
  have hre : ((r : ℂ) * (x + y * I)).re = r * x := by simp
  have him : ((r : ℂ) * (x + y * I)).im = r * y := by simp
  have h₁ : n ≤ e := by
    simpa only [n, e, him, abs_mul, abs_of_pos hr] using
      norm_entireSinc_le ((r : ℂ) * (x + y * I))
  have h₂ : n * |x| ≤ e / r := by
    apply (le_div_iff₀ hr).mpr
    have h := norm_entireSinc_mul_abs_re_le ((r : ℂ) * (x + y * I))
    simp only [hre, him, abs_mul, abs_of_pos hr] at h
    calc
      _ = n * (r * |x|) := by ring
      _ ≤ e := h
  have hs : n ^ 2 + (n * |x|) ^ 2 ≤ e ^ 2 + (e / r) ^ 2 := by
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
      (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) h₂ 2)
  calc
    _ = n ^ 2 + (n * |x|) ^ 2 := by rw [mul_pow, sq_abs]; ring
    _ ≤ _ := hs
    _ = _ := by
      rw [show (2 * r) * |y| = r * |y| + r * |y| by ring, Real.exp_add]
      rw [div_eq_mul_inv]
      dsimp only [e]
      ring

/-- Sinc-square regularization gives a quadratic horizontal tail and raises the horizontal
exponential exponent by at most `2r`. -/
theorem norm_entireSincRegularization_le_of_horizontal_bound {F : ℂ → ℂ} {r a C : ℝ}
    (hr : 0 < r) (h : ∀ x y : ℝ, ‖F (x + y * I)‖ ≤ C * Real.exp (a * |y|)) (x y : ℝ) :
    ‖entireSincRegularization r F (x + y * I)‖ ≤
      (C * (1 + r⁻¹ ^ 2)) * Real.exp ((a + 2 * r) * |y|) * (1 + x ^ 2)⁻¹ := by
  rw [entireSincRegularization, norm_mul, norm_pow, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < 1 + x ^ 2)).mpr
  rw [mul_right_comm]
  refine (mul_le_mul (norm_sinc_sq_mul_one_add_sq_le hr x y) (h x y)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show (a + 2 * r) * |y| = a * |y| + (2 * r) * |y| by ring, Real.exp_add]
  ring

/-- On the real line, sinc-square regularization is bounded by the original norm. -/
theorem norm_entireSincRegularization_ofReal_le (r : ℝ) (F : ℂ → ℂ) (x : ℝ) :
    ‖entireSincRegularization r F x‖ ≤ ‖F x‖ := by
  have h : ‖entireSinc ((r : ℂ) * x)‖ ≤ 1 := by
    simpa using norm_entireSinc_le ((r : ℂ) * x)
  rw [entireSincRegularization, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)

/-- At a real point, the regularization depends continuously on the scale. -/
theorem continuous_entireSincRegularization_ofReal (F : ℂ → ℂ) (x : ℝ) :
    Continuous (fun r : ℝ ↦ entireSincRegularization r F x) := by
  unfold entireSincRegularization
  exact (((differentiable_entireSinc.continuous.comp
    (continuous_ofReal.mul continuous_const)).pow 2).mul continuous_const)

/-- The sinc-square regularizations tend to the original real trace in `L²`. -/
theorem tendsto_toLp_entireSincRegularization {F : ℂ → ℂ}
    (h : MemLp (fun x : ℝ ↦ F x) 2) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) :
    ∃ hm : ∀ i, MemLp (fun x : ℝ ↦ entireSincRegularization (r i) F x) 2,
      Tendsto (fun i ↦ (hm i).toLp _) l (𝓝 (h.toLp _)) := by
  have hm (i : ι) : MemLp (fun x : ℝ ↦ entireSincRegularization (r i) F x) 2 := by
    have hmult : Continuous (fun x : ℝ ↦ entireSinc ((r i : ℂ) * x) ^ 2) :=
      (differentiable_entireSinc.continuous.comp (continuous_const.mul continuous_ofReal)).pow 2
    exact h.of_le (hmult.aestronglyMeasurable.mul h.aestronglyMeasurable)
      (ae_of_all _ (norm_entireSincRegularization_ofReal_le (r i) F))
  refine ⟨hm, tendsto_toLp_of_ae_tendsto_of_norm_le (by simp) hm h.coeFn_toLp
    (fun i ↦ ae_of_all _ (norm_entireSincRegularization_ofReal_le (r i) F)) ?_⟩
  exact ae_of_all _ fun x ↦ by
    simpa [Function.comp_def, entireSincRegularization, entireSinc_zero] using
      ((continuous_entireSincRegularization_ofReal F x).tendsto (0 : ℝ)).comp hr

end TauCeti
