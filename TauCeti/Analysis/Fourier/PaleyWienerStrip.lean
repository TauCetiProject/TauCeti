/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Paley–Wiener theorem on horizontal strips

A function `f : L²(ℝ, ℂ)` satisfies `e^{2π a |ξ|} 𝓕 f(ξ) ∈ L²(ℝ)` iff `f` agrees a.e. on `ℝ` with a
holomorphic function `F` on `{z : ℂ | |z.im| < a}` with uniformly `L²`-bounded horizontal slices
(`TauCeti.memLp_exp_mul_fourier_iff`), and similarly on `{z | b < z.im ∧ z.im < a}` for `b < 0 < a`
(`TauCeti.memLp_exp_neg_mul_fourier_iff`).

## Main declarations

* `TauCeti.integrable_cexp_mul_of_memLp_exp_neg`: absolute convergence for `b < z.im < a`.
* `TauCeti.differentiableOn_integral_cexp_mul`: holomorphy on `{z | b < z.im ∧ z.im < a}`.
* `TauCeti.eLpNorm_integral_cexp_mul_line_eq`: exact horizontal Plancherel identity for `y ∈ (b,a)`.
* `TauCeti.integral_cexp_mul_fourier_ofReal_ae_eq`: recovery of `f` on `ℝ` when `b < 0 < a`.
* `TauCeti.fourier_strip_shift_ae_eq`: horizontal shift law for the `L²` Fourier transform.
* `TauCeti.eLpNorm_exp_neg_mul_fourier_le`: exponential `L²` Fourier bound up to `y = b, a`.
* `TauCeti.eq_integral_cexp_mul_fourier_of_differentiableOn_strip`: pointwise strip inversion.
* `TauCeti.memLp_exp_neg_mul_fourier_iff`: asymmetric horizontal-strip Paley–Wiener equivalence.
* `TauCeti.memLp_exp_mul_fourier_iff`: symmetric horizontal-strip Paley–Wiener equivalence.

## References

* A. I. Zayed, *Handbook of Function and Generalized Function Transformations*, CRC Press, 1996,
  Theorem 12.17, pp. 242–243.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1971, Chapter III.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal FourierTransform Real Topology Interval

namespace TauCeti

private abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

/-! ### Exponential and `L²` auxiliary lemmas -/

private theorem memLp_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    MemLp (fun ξ : ℝ ↦ Real.exp (-(c * |ξ|))) 2 volume := by
  rw [memLp_two_iff_integrable_sq (by fun_prop : Continuous fun ξ : ℝ ↦
    Real.exp (-(c * |ξ|))).aestronglyMeasurable]
  exact (show Integrable (fun ξ : ℝ ↦ Real.exp (-(2 * c * |ξ|))) volume by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact ((integrableOn_exp_mul_Iic (by positivity : 0 < 2 * c) 0).congr_fun
        (fun ξ hξ ↦ by rw [abs_of_nonpos hξ, mul_neg, neg_neg]) measurableSet_Iic).union
      ((integrableOn_exp_mul_Ioi (by linarith : -(2 * c) < 0) 0).congr_fun
        (fun ξ hξ ↦ by dsimp only; rw [abs_of_pos hξ, neg_mul]) measurableSet_Ioi)).congr
    (ae_of_all _ fun ξ ↦ by dsimp only; rw [pow_two (Real.exp _), ← Real.exp_add]; congr 1; ring)

private theorem integrable_mul_of_memLp_two_real {u v : ℝ → ℝ} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) : Integrable (fun ξ : ℝ ↦ u ξ * v ξ) volume :=
  ((hu.integrable_sq).add hv.integrable_sq).mono'
    (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
      nlinarith [sq_nonneg (|u ξ| - |v ξ|), sq_abs (u ξ), sq_abs (v ξ)])

private theorem norm_cexp_two_pi_I_mul (z : ℂ) (ξ : ℝ) :
    ‖cexp (2 * π * I * z * ξ)‖ = Real.exp (-(2 * π * z.im * ξ)) := by
  rw [Complex.norm_exp]; congr 1
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat, I_re, I_im]; ring

private theorem exp_neg_mul_le_exp_neg_delta {b a y₁ y₂ y ξ : ℝ} (hy₁ : y₁ ≤ y) (hy₂ : y ≤ y₂) :
    Real.exp (-(2 * π * y * ξ)) ≤
      Real.exp (-(2 * π * min (y₁ - b) (a - y₂) * |ξ|)) *
        (Real.exp (-(2 * π * b * ξ)) + Real.exp (-(2 * π * a * ξ))) := by
  set δ := min (y₁ - b) (a - y₂)
  rcases le_total 0 ξ with hξ | hξ
  · rw [abs_of_nonneg hξ]
    refine (Real.exp_le_exp.mpr ?_).trans ((Real.exp_add _ _).trans_le (mul_le_mul_of_nonneg_left
      (le_add_of_le_of_nonneg le_rfl (Real.exp_pos _).le) (Real.exp_pos _).le))
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show δ + b ≤ y by linarith [min_le_left (y₁ - b) (a - y₂)]) Real.two_pi_pos.le) hξ]
  · rw [abs_of_nonpos hξ]
    refine (Real.exp_le_exp.mpr ?_).trans ((Real.exp_add _ _).trans_le (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_of_le (Real.exp_pos _).le le_rfl) (Real.exp_pos _).le))
    linarith [mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left
      (show y ≤ a - δ by linarith [min_le_right (y₁ - b) (a - y₂)]) Real.two_pi_pos.le) hξ]

private theorem exp_neg_mul_le_add {b a y ξ : ℝ} (hby : b ≤ y) (hya : y ≤ a) :
    Real.exp (-(2 * π * y * ξ)) ≤ Real.exp (-(2 * π * b * ξ)) + Real.exp (-(2 * π * a * ξ)) := by
  simpa using exp_neg_mul_le_exp_neg_delta (b := b) (a := a) hby hya

private theorem aestronglyMeasurable_of_memLp_exp_neg {g : ℝ → ℂ} {a : ℝ}
    (ha : MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * a * ξ)) • g ξ) 2 volume) :
    AEStronglyMeasurable g volume :=
  ((by fun_prop : Continuous fun ξ : ℝ ↦ Real.exp (2 * π * a * ξ)).aestronglyMeasurable.smul
    ha.aestronglyMeasurable).congr (ae_of_all _ fun ξ ↦ by
      change Real.exp (2 * π * a * ξ) • (Real.exp (-(2 * π * a * ξ)) • g ξ) = g ξ
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul])

private theorem memLp_exp_neg_mul_of_mem_Icc {g : ℝ → ℂ} {b a y : ℝ}
    (hb : MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * b * ξ)) • g ξ) 2 volume)
    (ha : MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * a * ξ)) • g ξ) 2 volume)
    (hby : b ≤ y) (hya : y ≤ a) :
    MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * y * ξ)) • g ξ) 2 volume :=
  (hb.norm.add ha.norm).mono' ((by fun_prop : Continuous fun ξ : ℝ ↦
      Real.exp (-(2 * π * y * ξ))).aestronglyMeasurable.smul
    (aestronglyMeasurable_of_memLp_exp_neg ha)) (ae_of_all _ fun ξ ↦ by
      simp only [Pi.add_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← add_mul]
      exact mul_le_mul_of_nonneg_right (exp_neg_mul_le_add hby hya) (norm_nonneg _))

/-! ### Synthesis: holomorphic strip extension from exponential `L²` Fourier decay -/

section Synthesis

variable {g : ℝ → ℂ} {b a : ℝ}

/-- If `e^{-2π b ξ} g(ξ)` and `e^{-2π a ξ} g(ξ)` lie in `L²(ℝ)`, then `ξ ↦ e^{2π i z ξ} g(ξ)` is
integrable for every `z` in the open strip `b < Im z < a`. -/
theorem integrable_cexp_mul_of_memLp_exp_neg
    (hb : MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * b * ξ)) • g ξ) 2 volume)
    (ha : MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * a * ξ)) • g ξ) 2 volume)
    {z : ℂ} (hzb : b < z.im) (hza : z.im < a) :
    Integrable (fun ξ : ℝ ↦ cexp (2 * π * I * z * ξ) * g ξ) volume :=
  (integrable_mul_of_memLp_two_real
    (memLp_exp_neg_mul_abs (mul_pos Real.two_pi_pos (lt_min (sub_pos.mpr hzb) (sub_pos.mpr hza))))
    (hb.norm.add ha.norm)).mono'
    ((by fun_prop : Continuous fun ξ : ℝ ↦ cexp (2 * π * I * z * ξ)).aestronglyMeasurable.mul
      (aestronglyMeasurable_of_memLp_exp_neg ha)) (ae_of_all _ fun ξ ↦ by
      rw [norm_mul, norm_cexp_two_pi_I_mul]
      simp only [Pi.add_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← add_mul,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (exp_neg_mul_le_exp_neg_delta le_rfl le_rfl) (norm_nonneg _))

private theorem norm_deriv_cexp_mul_le {y₁ y₂ : ℝ} {z : ℂ}
    (hδ : 0 < min (y₁ - b) (a - y₂)) (hlo : y₁ ≤ z.im) (hhi : z.im ≤ y₂) (ξ : ℝ) :
    ‖(2 * π * I * (ξ : ℂ)) * cexp (2 * π * I * z * ξ) * g ξ‖ ≤
      (2 / min (y₁ - b) (a - y₂)) * Real.exp (-(π * min (y₁ - b) (a - y₂) * |ξ|)) *
        (‖Real.exp (-(2 * π * b * ξ)) • g ξ‖ + ‖Real.exp (-(2 * π * a * ξ)) • g ξ‖) := by
  set δ := min (y₁ - b) (a - y₂)
  have hlin : 2 * π * |ξ| * Real.exp (-(2 * π * δ * |ξ|)) ≤ (2 / δ) * Real.exp (-(π * δ * |ξ|)) :=
    calc _ = (2 / δ) * (π * δ * |ξ|) * Real.exp (-(2 * π * δ * |ξ|)) := by field_simp
      _ ≤ (2 / δ) * Real.exp (π * δ * |ξ|) * Real.exp (-(2 * π * δ * |ξ|)) := by
            gcongr; linarith [Real.add_one_le_exp (π * δ * |ξ|)]
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [norm_mul, norm_mul, norm_cexp_two_pi_I_mul]
  simp only [norm_mul, norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    norm_I, mul_one, norm_smul, abs_of_pos (Real.exp_pos _), ← add_mul]
  calc _ ≤ (2 * π * |ξ|) * (Real.exp (-(2 * π * δ * |ξ|)) *
          (Real.exp (-(2 * π * b * ξ)) + Real.exp (-(2 * π * a * ξ)))) * ‖g ξ‖ := by
        gcongr; exact exp_neg_mul_le_exp_neg_delta hlo hhi
    _ = (2 * π * |ξ| * Real.exp (-(2 * π * δ * |ξ|))) *
          ((Real.exp (-(2 * π * b * ξ)) + Real.exp (-(2 * π * a * ξ))) * ‖g ξ‖) := by ring
    _ ≤ _ := by gcongr

private theorem hasDerivAt_integral_cexp_mul
    (hb : MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * b * ξ)) • g ξ) 2 volume)
    (ha : MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * a * ξ)) • g ξ) 2 volume)
    {z₀ : ℂ} (hzb : b < z₀.im) (hza : z₀.im < a) :
    HasDerivAt (fun z : ℂ ↦ ∫ ξ : ℝ, cexp (2 * π * I * z * ξ) * g ξ)
      (∫ ξ : ℝ, (2 * π * I * ξ) * cexp (2 * π * I * z₀ * ξ) * g ξ) z₀ := by
  set r := min (z₀.im - b) (a - z₀.im) / 2
  set δ := min (z₀.im - r - b) (a - (z₀.im + r))
  have hδ : 0 < δ := lt_min (by dsimp only [r]; linarith [min_le_left (z₀.im - b) (a - z₀.im)])
    (by dsimp only [r]; linarith [min_le_right (z₀.im - b) (a - z₀.im)])
  have hg := aestronglyMeasurable_of_memLp_exp_neg ha
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ (half_pos (lt_min (sub_pos.mpr hzb) (sub_pos.mpr hza))))
    (F' := fun z ξ ↦ (2 * π * I * ξ) * cexp (2 * π * I * z * ξ) * g ξ)
    (Eventually.of_forall fun z ↦ (by fun_prop : Continuous fun ξ : ℝ ↦
      cexp (2 * π * I * z * ξ)).aestronglyMeasurable.mul hg)
    (integrable_cexp_mul_of_memLp_exp_neg hb ha hzb hza)
    ((by fun_prop : Continuous fun ξ : ℝ ↦
      (2 * π * I * ξ) * cexp (2 * π * I * z₀ * ξ)).aestronglyMeasurable.mul hg)
    (ae_of_all _ fun ξ z hz ↦ by
      have him : |z.im - z₀.im| < r := (Complex.abs_im_le_norm (z - z₀)).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      exact norm_deriv_cexp_mul_le hδ (by linarith [(abs_lt.mp him).left])
        (by linarith [(abs_lt.mp him).right]) ξ)
    (integrable_mul_of_memLp_two_real
      ((memLp_exp_neg_mul_abs (mul_pos Real.pi_pos hδ)).const_mul (2 / δ)) (hb.norm.add ha.norm))
    (ae_of_all _ fun ξ z _ ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ 2 * π * I * w * ξ) (2 * π * I * ξ) z := by
        simpa using ((hasDerivAt_id z).const_mul (2 * π * I)).mul_const (ξ : ℂ)
      simpa [mul_comm, mul_left_comm, mul_assoc] using (h1.cexp).mul_const (g ξ))).right

/-- The strip Fourier inversion integral `z ↦ ∫ ξ, e^{2π i z ξ} g(ξ)` is holomorphic on
`{z | b < z.im ∧ z.im < a}` whenever `e^{-2π b ξ} g(ξ)` and `e^{-2π a ξ} g(ξ)` lie in `L²(ℝ)`. -/
theorem differentiableOn_integral_cexp_mul
    (hb : MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * b * ξ)) • g ξ) 2 volume)
    (ha : MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * a * ξ)) • g ξ) 2 volume) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ ξ : ℝ, cexp (2 * π * I * z * ξ) * g ξ)
      {z : ℂ | b < z.im ∧ z.im < a} :=
  fun _ hz ↦ (hasDerivAt_integral_cexp_mul hb ha hz.left hz.right).differentiableAt
    |>.differentiableWithinAt

private theorem integral_cexp_mul_line_eq_fourierInv (g : ℝ → ℂ) (y x : ℝ) :
    (∫ ξ : ℝ, cexp (2 * π * I * (x + y * I) * ξ) * g ξ) =
      𝓕⁻ (fun ξ : ℝ ↦ Real.exp (-(2 * π * y * ξ)) • g ξ) x := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
    dsimp only; rw [smul_eq_mul, Complex.real_smul, Complex.ofReal_exp, ← mul_assoc,
      ← Complex.exp_add]; congr 2; push_cast; linear_combination (2 * π * y * ξ : ℂ) * Complex.I_sq)

private theorem integrable_exp_neg_mul_of_mem_Ioo
    (hb : MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * b * ξ)) • g ξ) 2 volume)
    (ha : MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * a * ξ)) • g ξ) 2 volume)
    {y : ℝ} (hby : b < y) (hya : y < a) :
    Integrable (fun ξ : ℝ ↦ Real.exp (-(2 * π * y * ξ)) • g ξ) volume :=
  (integrable_cexp_mul_of_memLp_exp_neg hb ha (z := y * I) (by simpa using hby)
    (by simpa using hya)).congr (ae_of_all _ fun ξ ↦ by
      dsimp only; rw [Complex.real_smul, Complex.ofReal_exp]
      congr 2; push_cast; linear_combination (2 * π * y * ξ : ℂ) * Complex.I_sq)

/-- **Exact horizontal Plancherel identity.** Along every horizontal line `Im z = y` in `(b, a)`,
the `L²` seminorm of `x ↦ ∫ ξ, e^{2π i (x + y i) ξ} g(ξ)` equals the `L²` seminorm of
`ξ ↦ e^{-2π y ξ} g(ξ)`. -/
theorem eLpNorm_integral_cexp_mul_line_eq
    (hb : MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * b * ξ)) • g ξ) 2 volume)
    (ha : MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * a * ξ)) • g ξ) 2 volume)
    {y : ℝ} (hby : b < y) (hya : y < a) :
    eLpNorm (fun x : ℝ ↦ ∫ ξ : ℝ, cexp (2 * π * I * (x + y * I) * ξ) * g ξ) 2 volume =
      eLpNorm (fun ξ : ℝ ↦ Real.exp (-(2 * π * y * ξ)) • g ξ) 2 volume := by
  have heq : (fun x : ℝ ↦ ∫ ξ : ℝ, cexp (2 * π * I * (x + y * I) * ξ) * g ξ) =
      𝓕⁻ (fun ξ : ℝ ↦ Real.exp (-(2 * π * y * ξ)) • g ξ) :=
    funext (integral_cexp_mul_line_eq_fourierInv g y)
  have h1 := integrable_exp_neg_mul_of_mem_Ioo hb ha hby hya
  rw [heq, ← eLpNorm_congr_ae (h1.coeFn_fourierInv_toLp
    (memLp_exp_neg_mul_of_mem_Icc hb ha hby.le hya.le)), ← Lp.eNorm_def,
    ← Lp.fourierTransformₗᵢ_symm_apply, LinearIsometryEquiv.eNorm_map, Lp.eNorm_toLp]

/-- When `b < 0 < a`, the strip Fourier inversion integral of `𝓕 f` recovers `f` almost
everywhere on the real axis. -/
theorem integral_cexp_mul_fourier_ofReal_ae_eq (f : Lp ℂ 2 (volume : Measure ℝ))
    (hb : MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * b * ξ)) •
      ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) 2 volume)
    (ha : MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * a * ξ)) •
      ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) 2 volume)
    (hb0 : b < 0) (ha0 : 0 < a) :
    ∀ᵐ x : ℝ ∂volume,
      (∫ ξ : ℝ, cexp (2 * π * I * (x : ℂ) * ξ) *
        ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) = f x := by
  have h1 : Integrable ((𝓕 f : L2R) : ℝ → ℂ) volume := by
    simpa [zero_mul, Complex.exp_zero, one_mul] using
      integrable_cexp_mul_of_memLp_exp_neg hb ha (z := 0) (by simpa using hb0) (by simpa using ha0)
  have hae := h1.coeFn_fourierInv_toLp (Lp.memLp (𝓕 f))
  rw [Lp.ext (Lp.memLp (𝓕 f)).coeFn_toLp (g := 𝓕 f), FourierTransform.fourierInv_fourier_eq] at hae
  filter_upwards [hae] with x hx
  have hline := integral_cexp_mul_line_eq_fourierInv ((𝓕 f : L2R) : ℝ → ℂ) 0 x
  simp only [ofReal_zero, zero_mul, add_zero, mul_zero, neg_zero, Real.exp_zero, one_smul] at hline
  exact hline.trans hx.symm

end Synthesis

/-! ### Analysis: Gaussian damping, contour shifting, and boundary `L²` bounds -/

section Analysis

variable {F : ℂ → ℂ} {b a : ℝ} {C : ℝ≥0∞}

private abbrev strip (b a : ℝ) : Set ℂ := {z : ℂ | b < z.im ∧ z.im < a}
private abbrev StripBound (F : ℂ → ℂ) (b a : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ t : ℝ, b < t → t < a → eLpNorm (fun x : ℝ ↦ F (x + t * I)) 2 volume ≤ C
private abbrev damp (F : ℂ → ℂ) (ε : ℝ) (z : ℂ) : ℂ := cexp (-(ε : ℂ) * z ^ 2) * F z
private abbrev dampF (F : ℂ → ℂ) (ξ ε : ℝ) (z : ℂ) : ℂ := cexp (-(2 * π * I * ξ) * z) * damp F ε z

private theorem exists_ge_lintegral_lt {φ : ℝ → ℝ≥0∞}
    (hφ : ∫⁻ R in Ioi (0 : ℝ), φ R < ⊤) (n : ℕ) :
    ∃ R : ℝ, (n : ℝ) ≤ R ∧ φ R < ((n : ℝ≥0∞) + 1)⁻¹ := by
  by_contra hnot; push Not at hnot
  have hle : ((n : ℝ≥0∞) + 1)⁻¹ * volume (Ioi (n : ℝ)) ≤ ∫⁻ R in Ioi (0 : ℝ), φ R :=
    (setLIntegral_const _ _).symm.trans_le <|
      (setLIntegral_mono' measurableSet_Ioi fun R hR ↦ hnot R (le_of_lt hR)).trans
        (lintegral_mono_set (Ioi_subset_Ioi (Nat.cast_nonneg n)))
  rw [Real.volume_Ioi, ENNReal.mul_top (ENNReal.inv_pos.mpr
    (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)).ne'] at hle
  exact not_top_lt (hle.trans_lt hφ)

private theorem norm_cexp_neg_eps_sq (ε x t : ℝ) :
    ‖cexp (-(ε : ℂ) * (x + t * I) ^ 2)‖ = Real.exp (ε * t ^ 2) * Real.exp (-(ε * x ^ 2)) := by
  rw [Complex.norm_exp, ← Real.exp_add]; congr 1
  simp only [sq, mul_re, mul_im, add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

private theorem norm_dampF (F : ℂ → ℂ) (ξ ε x t : ℝ) :
    ‖dampF F ξ ε (x + t * I)‖ =
      Real.exp (2 * π * t * ξ + ε * t ^ 2) * (Real.exp (-(ε * x ^ 2)) * ‖F (x + t * I)‖) := by
  have h1 : ‖cexp (-(2 * π * I * ξ) * (x + t * I))‖ = Real.exp (2 * π * t * ξ) := by
    rw [Complex.norm_exp]; congr 1
    simp only [mul_re, mul_im, add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im, re_ofNat,
      im_ofNat, I_re, I_im]; ring
  rw [dampF, damp, norm_mul, norm_mul, h1, norm_cexp_neg_eps_sq, Real.exp_add]; ring

private theorem memLp_exp_neg_mul_sq {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun x : ℝ ↦ Real.exp (-(ε * x ^ 2))) 2 volume := by
  rw [memLp_two_iff_integrable_sq (by fun_prop : Continuous fun x : ℝ ↦
    Real.exp (-(ε * x ^ 2))).aestronglyMeasurable]
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * ε)).congr (ae_of_all _ fun x ↦ by
    dsimp only; rw [pow_two (Real.exp _), ← Real.exp_add]; congr 1; ring)

private theorem lintegral_damped_line_le {y₁ y₂ t ξ ε : ℝ} (hF : DifferentiableOn ℂ F (strip b a))
    (hbound : StripBound F b a C) (hy₁ : y₁ ∈ Ioo b a) (hy₂ : y₂ ∈ Ioo b a)
    (ht : t ∈ Icc (min y₁ y₂) (max y₁ y₂)) (hε : 0 < ε) :
    (∫⁻ R : ℝ, ‖dampF F ξ ε (R + t * I)‖ₑ) ≤
      ENNReal.ofReal (Real.exp (2 * π * max |y₁| |y₂| * |ξ| + ε * max |y₁| |y₂| ^ 2)) *
        (eLpNorm (fun R : ℝ ↦ Real.exp (-(ε * R ^ 2))) 2 volume * C) := by
  set M := max |y₁| |y₂|
  have ht_in : b < t ∧ t < a :=
    ⟨(lt_min hy₁.left hy₂.left).trans_le ht.left, ht.right.trans_lt (max_lt hy₁.right hy₂.right)⟩
  have htabs : |t| ≤ M := abs_le.mpr
    ⟨(le_min (by linarith [neg_abs_le y₁, le_max_left |y₁| |y₂|])
      (by linarith [neg_abs_le y₂, le_max_right |y₁| |y₂|])).trans ht.left,
      ht.right.trans (max_le ((le_abs_self _).trans (le_max_left _ _))
        ((le_abs_self _).trans (le_max_right _ _)))⟩
  have hK : Real.exp (2 * π * t * ξ + ε * t ^ 2) ≤ Real.exp (2 * π * M * |ξ| + ε * M ^ 2) :=
    Real.exp_le_exp.mpr (add_le_add ((le_abs_self _).trans
      (by rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]; gcongr)) (by rw [← sq_abs t]; gcongr))
  have hFt : AEStronglyMeasurable (fun R : ℝ ↦ F (R + t * I)) volume :=
    (hF.continuousOn.comp_continuous (by fun_prop)
      fun _ ↦ by simpa using ht_in).aestronglyMeasurable
  have hG : AEStronglyMeasurable (fun R : ℝ ↦ Real.exp (-(ε * R ^ 2))) volume :=
    (by fun_prop : Continuous fun R : ℝ ↦ Real.exp (-(ε * R ^ 2))).aestronglyMeasurable
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hG.eNorm hFt.eNorm
  simp only [Pi.mul_apply] at hhol
  rw [← ENNReal.toReal_ofNat (n := 2), ← eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
    ENNReal.ofNat_ne_top hG, ← eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
    ENNReal.ofNat_ne_top hFt] at hhol
  refine (lintegral_mono fun R ↦ ?_).trans
    ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le (mul_le_mul_of_nonneg_left
      (hhol.trans (mul_le_mul_of_nonneg_left (hbound t ht_in.left ht_in.right) zero_le)) zero_le))
  rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), norm_dampF,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.eNorm_eq_ofReal (Real.exp_pos (-(ε * R ^ 2))).le,
    ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hK) zero_le

private theorem aemeasurable_damped_strip {y₁ y₂ ξ ε : ℝ} (hF : DifferentiableOn ℂ F (strip b a))
    (hy₁ : y₁ ∈ Ioo b a) (hy₂ : y₂ ∈ Ioo b a) :
    AEMeasurable (Function.uncurry fun R t : ℝ ↦ ‖dampF F ξ ε (R + t * I)‖ₑ)
      (volume.prod (volume.restrict (Icc (min y₁ y₂) (max y₁ y₂)))) := by
  have hH : ContinuousOn (dampF F ξ ε) (strip b a) :=
    ((by fun_prop : Continuous fun z : ℂ ↦ cexp (-(2 * π * I * ξ) * z)).continuousOn).mul
      (((by fun_prop : Continuous fun z : ℂ ↦ cexp (-(ε : ℂ) * z ^ 2)).continuousOn).mul
        hF.continuousOn)
  have hm := (continuous_eNorm.comp_continuousOn (hH.comp
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.fst : ℂ) + p.snd * I).continuousOn
      fun p (hp : p ∈ univ ×ˢ Icc (min y₁ y₂) (max y₁ y₂)) ↦ by
        simpa using And.intro ((lt_min hy₁.left hy₂.left).trans_le hp.right.left)
          (hp.right.right.trans_lt (max_lt hy₁.right hy₂.right)))).aemeasurable
    (μ := volume.prod volume) (MeasurableSet.prod MeasurableSet.univ measurableSet_Icc)
  rwa [← Measure.prod_restrict, Measure.restrict_univ] at hm

private theorem lintegral_vertical_strip_lt_top {y₁ y₂ ξ ε : ℝ}
    (hF : DifferentiableOn ℂ F (strip b a)) (hC : C < ⊤) (hbound : StripBound F b a C)
    (hy₁ : y₁ ∈ Ioo b a) (hy₂ : y₂ ∈ Ioo b a) (hε : 0 < ε) :
    (∫⁻ R : ℝ, ∫⁻ t in Icc (min y₁ y₂) (max y₁ y₂), ‖dampF F ξ ε (R + t * I)‖ₑ) < ⊤ := by
  rw [lintegral_lintegral_swap (aemeasurable_damped_strip hF hy₁ hy₂)]
  refine (setLIntegral_mono' measurableSet_Icc fun t ht ↦
      lintegral_damped_line_le hF hbound hy₁ hy₂ ht hε).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (memLp_exp_neg_mul_sq hε).eLpNorm_lt_top hC)) isCompact_Icc.measure_lt_top

private theorem integrable_damped_line {y ξ ε : ℝ} (hC : C < ⊤) (hbound : StripBound F b a C)
    (hy : y ∈ Ioo b a) (hε : 0 < ε) : Integrable (fun x : ℝ ↦ dampF F ξ ε (x + y * I)) volume := by
  have hFy : MemLp (fun x : ℝ ↦ F (x + y * I)) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ((hbound y hy.left hy.right).trans_lt hC)
  have h1 : Continuous fun x : ℝ ↦ cexp (-(2 * π * I * ξ) * (x + y * I)) := by fun_prop
  have h2 : Continuous fun x : ℝ ↦ cexp (-(ε : ℂ) * (x + y * I) ^ 2) := by fun_prop
  exact ((integrable_mul_of_memLp_two_real (memLp_exp_neg_mul_sq hε) hFy.norm).const_mul _).mono'
    (h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.mul hFy.aestronglyMeasurable))
    (ae_of_all _ fun x ↦ by rw [norm_dampF])

private theorem norm_vertical_sides_le {H : ℂ → ℂ} {y₁ y₂ R : ℝ} {n : ℕ}
    (hH : DifferentiableOn ℂ H (strip b a)) (hy₁ : y₁ ∈ Ioo b a) (hy₂ : y₂ ∈ Ioo b a)
    (hlt : (∫⁻ t in Icc (min y₁ y₂) (max y₁ y₂), ‖H (R + t * I)‖ₑ) +
        (∫⁻ t in Icc (min y₁ y₂) (max y₁ y₂), ‖H ((-R : ℝ) + t * I)‖ₑ) < ((n : ℝ≥0∞) + 1)⁻¹) :
    ‖I • (∫ t in y₁..y₂, H ((-R : ℝ) + t * I)) - I • (∫ t in y₁..y₂, H (R + t * I))‖ ≤
      1 / ((n : ℝ) + 1) := by
  set J := Icc (min y₁ y₂) (max y₁ y₂)
  have hside (r : ℝ) : ‖∫ t in y₁..y₂, H (r + t * I)‖ ≤ (∫⁻ t in J, ‖H (r + t * I)‖ₑ).toReal := by
    have hcont : ContinuousOn (fun t : ℝ ↦ H (r + t * I)) J :=
      hH.continuousOn.comp (by fun_prop : Continuous fun t : ℝ ↦ (r : ℂ) + t * I).continuousOn
        fun t (ht : t ∈ J) ↦ by
          simpa using And.intro ((lt_min hy₁.left hy₂.left).trans_le ht.left)
            (ht.right.trans_lt (max_lt hy₁.right hy₂.right))
    exact ((show ‖∫ t in y₁..y₂, H (r + t * I)‖ ≤ ∫ t in uIoc y₁ y₂, ‖H (r + t * I)‖ by
      rcases le_total y₁ y₂ with h | h
      · rw [intervalIntegral.integral_of_le h, uIoc_of_le h]; exact norm_integral_le_integral_norm _
      · rw [intervalIntegral.integral_symm, norm_neg, intervalIntegral.integral_of_le h,
          uIoc_of_ge h]; exact norm_integral_le_integral_norm _).trans
      (setIntegral_mono_set hcont.norm.integrableOn_Icc (ae_of_all _ fun _ ↦ norm_nonneg _)
        (Eventually.of_forall Ioc_subset_Icc_self))).trans_eq
      (integral_norm_eq_lintegral_eNorm (hcont.aestronglyMeasurable measurableSet_Icc))
  calc _ ≤ ‖∫ t in y₁..y₂, H ((-R : ℝ) + t * I)‖ + ‖∫ t in y₁..y₂, H (R + t * I)‖ := by
        simpa using norm_sub_le (I • ∫ t in y₁..y₂, H ((-R : ℝ) + t * I))
          (I • ∫ t in y₁..y₂, H (R + t * I))
    _ ≤ ((∫⁻ t in J, ‖H (R + t * I)‖ₑ) + (∫⁻ t in J, ‖H ((-R : ℝ) + t * I)‖ₑ)).toReal := by
        rw [ENNReal.toReal_add ((le_self_add.trans_lt hlt).trans_le le_top).ne
          ((le_add_self.trans_lt hlt).trans_le le_top).ne, add_comm]
        exact add_le_add (hside R) (hside (-R))
    _ ≤ 1 / ((n : ℝ) + 1) := (ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (by positivity))
        hlt.le).trans_eq (by rw [ENNReal.toReal_inv, ENNReal.toReal_add
          (ENNReal.natCast_ne_top n) ENNReal.one_ne_top, ENNReal.toReal_natCast,
          ENNReal.toReal_one, one_div])

private theorem sub_intervalIntegral_eq_vertical {H : ℂ → ℂ} {y₁ y₂ R : ℝ}
    (hH : DifferentiableOn ℂ H (strip b a)) (hy₁ : y₁ ∈ Ioo b a) (hy₂ : y₂ ∈ Ioo b a) :
    (∫ x in (-R)..R, H (x + y₁ * I)) - (∫ x in (-R)..R, H (x + y₂ * I)) =
      I • (∫ t in y₁..y₂, H ((-R : ℝ) + t * I)) - I • (∫ t in y₁..y₂, H (R + t * I)) := by
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
    ((-R : ℝ) + y₁ * I) (R + y₂ * I) (hH.mono fun z hz ↦ by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, add_im, mul_im, zero_add] at hz
      exact ⟨(lt_min hy₁.left hy₂.left).trans_le hz.right.left,
        hz.right.right.trans_lt (max_lt hy₁.right hy₂.right)⟩)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    add_zero, add_im, mul_im, zero_add] at hc; linear_combination hc

private theorem integral_damped_shift_eq {y₁ y₂ ξ ε : ℝ} (hF : DifferentiableOn ℂ F (strip b a))
    (hC : C < ⊤) (hbound : StripBound F b a C) (hy₁ : y₁ ∈ Ioo b a) (hy₂ : y₂ ∈ Ioo b a)
    (hε : 0 < ε) : (∫ x : ℝ, dampF F ξ ε (x + y₁ * I)) = ∫ x : ℝ, dampF F ξ ε (x + y₂ * I) := by
  set ψ : ℝ → ℝ≥0∞ := fun R ↦ ∫⁻ t in Icc (min y₁ y₂) (max y₁ y₂), ‖dampF F ξ ε (R + t * I)‖ₑ
  have hψm : AEMeasurable ψ volume := (aemeasurable_damped_strip hF hy₁ hy₂).lintegral_prod_right'
  have hψ : ∫⁻ R : ℝ, ψ R < ⊤ := lintegral_vertical_strip_lt_top (ξ := ξ) hF hC hbound hy₁ hy₂ hε
  have hφ : ∫⁻ R in Ioi (0 : ℝ), (ψ R + ψ (-R)) < ⊤ := (setLIntegral_le_lintegral _ _).trans_lt <|
    by
      rw [lintegral_add_left' hψm]
      exact ENNReal.add_lt_top.mpr ⟨hψ, ((Measure.measurePreserving_neg
        (volume : Measure ℝ)).lintegral_comp_emb measurableEmbedding_neg ψ).trans_lt hψ⟩
  choose R hRn hRφ using fun n : ℕ ↦ exists_ge_lintegral_lt hφ n
  have hHdiff : DifferentiableOn ℂ (dampF F ξ ε) (strip b a) :=
    (differentiable_id.const_mul _).cexp.differentiableOn.mul
      (((differentiable_id.pow 2).const_mul _).cexp.differentiableOn.mul hF)
  have hRtop : Tendsto R atTop atTop := tendsto_atTop_mono hRn tendsto_natCast_atTop_atTop
  have hlhs := (intervalIntegral_tendsto_integral (integrable_damped_line (ξ := ξ) hC hbound hy₁ hε)
      (tendsto_neg_atTop_atBot.comp hRtop) hRtop).sub
    (intervalIntegral_tendsto_integral (integrable_damped_line (ξ := ξ) hC hbound hy₂ hε)
      (tendsto_neg_atTop_atBot.comp hRtop) hRtop)
  have hrhs : Tendsto (fun n ↦ I • (∫ t in y₁..y₂, dampF F ξ ε ((-R n : ℝ) + t * I)) -
      I • (∫ t in y₁..y₂, dampF F ξ ε (R n + t * I))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ norm_vertical_sides_le hHdiff hy₁ hy₂ (hRφ n))
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact sub_eq_zero.mp (tendsto_nhds_unique hlhs (hrhs.congr fun n ↦
    (sub_intervalIntegral_eq_vertical hHdiff hy₁ hy₂).symm))

private theorem fourier_damped_shift_eq {y₁ y₂ ε : ℝ} (hF : DifferentiableOn ℂ F (strip b a))
    (hC : C < ⊤) (hbound : StripBound F b a C) (hy₁ : y₁ ∈ Ioo b a) (hy₂ : y₂ ∈ Ioo b a)
    (hε : 0 < ε) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ damp F ε (x + y₂ * I)) ξ =
      Real.exp (-(2 * π * (y₂ - y₁) * ξ)) • 𝓕 (fun x : ℝ ↦ damp F ε (x + y₁ * I)) ξ := by
  have hshift := integral_damped_shift_eq (ξ := ξ) hF hC hbound hy₁ hy₂ hε
  have hrewrite (y : ℝ) : (∫ x : ℝ, dampF F ξ ε (x + y * I)) =
      (Real.exp (2 * π * y * ξ) : ℂ) * 𝓕 (fun x : ℝ ↦ damp F ε (x + y * I)) ξ := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have he : cexp (-(2 * π * I * ξ) * (x + y * I)) =
        (Real.exp (2 * π * y * ξ) : ℂ) * cexp (↑(-2 * π * x * ξ) * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; linear_combination -(2 * π * y * ξ : ℂ) * Complex.I_sq
    dsimp only [dampF]; rw [smul_eq_mul, he, mul_assoc]
  rw [hrewrite y₁, hrewrite y₂] at hshift
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos (2 * π * y₂ * ξ)).ne')
  rw [← hshift, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring

private theorem memLp_damped_line {y ε : ℝ} (hC : C < ⊤) (hbound : StripBound F b a C)
    (hy : y ∈ Ioo b a) (hε : 0 < ε) : MemLp (fun x : ℝ ↦ damp F ε (x + y * I)) 2 volume := by
  have hFy : MemLp (fun x : ℝ ↦ F (x + y * I)) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ((hbound y hy.left hy.right).trans_lt hC)
  exact (hFy.norm.const_mul (Real.exp (ε * y ^ 2))).mono'
    ((by fun_prop : Continuous fun x : ℝ ↦
      cexp (-(ε : ℂ) * (x + y * I) ^ 2)).aestronglyMeasurable.mul hFy.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [damp, norm_mul, norm_cexp_neg_eps_sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (Real.exp_pos _).le)

private theorem eNorm_damped_sub_rpow_le {ε x y : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : ℂ) :
    ‖cexp (-(ε : ℂ) * (x + y * I) ^ 2) * w - w‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (Real.exp (y ^ 2) + 1) ^ (2 : ℝ) * ‖w‖ₑ ^ (2 : ℝ) := by
  have h1 : ‖cexp (-(ε : ℂ) * (x + y * I) ^ 2) * w - w‖ ≤ (Real.exp (y ^ 2) + 1) * ‖w‖ := by
    calc _ ≤ ‖cexp (-(ε : ℂ) * (x + y * I) ^ 2)‖ * ‖w‖ + ‖w‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ Real.exp (y ^ 2) * ‖w‖ + ‖w‖ := by
          rw [norm_cexp_neg_eps_sq]; gcongr
          exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (by positivity)))).trans (Real.exp_le_exp.mpr
              (mul_le_of_le_one_left (sq_nonneg y) hε1))
      _ = _ := by ring
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [← eNorm_norm, ← eNorm_norm w, Real.eNorm_eq_ofReal (norm_nonneg _),
    Real.eNorm_eq_ofReal (norm_nonneg w), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h1

private theorem tendsto_damped_toLp {y : ℝ} (hC : C < ⊤) (hbound : StripBound F b a C)
    (hy : y ∈ Ioo b a) (hFy : MemLp (fun x : ℝ ↦ F (x + y * I)) 2 volume) :
    Tendsto (fun n : ℕ ↦
      (memLp_damped_line hC hbound hy (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)).toLp _)
      atTop (𝓝 (hFy.toLp _)) := by
  set ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  set d : ℕ → ℝ → ℂ := fun n x ↦ damp F (ε n) (x + y * I) - F (x + y * I)
  set K := ENNReal.ofReal (Real.exp (y ^ 2) + 1) ^ (2 : ℝ)
  have hKtop : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hfin : (∫⁻ x : ℝ, K * ‖F (x + y * I)‖ₑ ^ (2 : ℝ)) ≠ ∞ := by
    rw [lintegral_const_mul' _ _ hKtop]
    refine ENNReal.mul_ne_top hKtop fun htop ↦ hFy.eLpNorm_lt_top.ne ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hFy.aestronglyMeasurable, ENNReal.toReal_ofNat, htop, ENNReal.top_rpow_of_pos (by norm_num)]
  have hlin : Tendsto (fun n : ℕ ↦ ∫⁻ x : ℝ, ‖d n x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_lintegral_of_dominated_convergence' (F := fun n x ↦ ‖d n x‖ₑ ^ (2 : ℝ))
      (f := fun _ : ℝ ↦ (0 : ℝ≥0∞)) (bound := fun x ↦ K * ‖F (x + y * I)‖ₑ ^ (2 : ℝ))
      (fun n ↦ ((memLp_damped_line hC hbound hy (by positivity : 0 < ε n)).sub
        hFy).aestronglyMeasurable.eNorm.pow_const _)
      (fun n ↦ ae_of_all _ fun x ↦ eNorm_damped_sub_rpow_le (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) (F (x + y * I)))
      hfin (ae_of_all _ fun x ↦ by
        have hc : Continuous fun e : ℝ ↦ ‖damp F e (x + y * I) - F (x + y * I)‖ₑ ^ (2 : ℝ) :=
          (ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp (continuous_eNorm.comp (by fun_prop))
        simpa [d, damp, ε, one_div, Function.comp_def] using
          (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))).trans_eq
      (by rw [lintegral_zero])
  refine Lp.tendsto_Lp_of_tendsto_eLpNorm _ hFy
    ((show Tendsto (fun n : ℕ ↦ (∫⁻ x : ℝ, ‖d n x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) atTop (𝓝 0) by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp hlin).congr fun n ↦ by
      have hmem := memLp_damped_line hC hbound hy (by positivity : 0 < ε n)
      rw [eLpNorm_congr_ae (hmem.coeFn_toLp.sub .rfl), eLpNorm_eq_lintegral_rpow_eNorm_toReal
        two_ne_zero ENNReal.ofNat_ne_top (hmem.sub hFy).aestronglyMeasurable,
        ENNReal.toReal_ofNat]; rfl)

private theorem exists_subseq_ae_tendsto_of_tendsto_Lp {u : ℕ → L2R} {v : L2R}
    (hu : Tendsto u atTop (𝓝 v)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ξ : ℝ ∂volume, Tendsto (fun n ↦ u (φ n) ξ) atTop (𝓝 (v ξ)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero ((show Tendsto (fun n ↦ ‖u n - v‖ₑ) atTop (𝓝 0)
    by simpa only [Function.comp_def, eNorm_zero] using ((continuous_eNorm (E := L2R)).tendsto
      0).comp (by simpa only [sub_self] using hu.sub_const v)).congr fun n ↦ by
    rw [Lp.eNorm_def]; exact eLpNorm_congr_ae (Lp.coeFn_sub (u n) v))).exists_seq_tendsto_ae

/-- **Horizontal Fourier shift law.** If `F` is holomorphic on `{z | b < z.im ∧ z.im < a}` with
a uniform horizontal `L²` bound `C < ⊤`, then for any two lines `y₁, y₂ ∈ (b, a)`, the `L²`
Fourier transform of `x ↦ F (x + y₂ * I)` is `e^{-2π (y₂ - y₁) ξ}` times that of
`x ↦ F (x + y₁ * I)`. -/
theorem fourier_strip_shift_ae_eq {y₁ y₂ : ℝ}
    (hF : DifferentiableOn ℂ F {z : ℂ | b < z.im ∧ z.im < a}) (hC : C < ⊤)
    (hbound : ∀ t : ℝ, b < t → t < a → eLpNorm (fun x : ℝ ↦ F (x + t * I)) 2 volume ≤ C)
    (hy₁b : b < y₁) (hy₁a : y₁ < a) (hy₂b : b < y₂) (hy₂a : y₂ < a)
    (h₁ : MemLp (fun x : ℝ ↦ F (x + y₁ * I)) 2 volume)
    (h₂ : MemLp (fun x : ℝ ↦ F (x + y₂ * I)) 2 volume) :
    (𝓕 (h₂.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ Real.exp (-(2 * π * (y₂ - y₁) * ξ)) •
        ((𝓕 (h₁.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := by
  set ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hy₁ : y₁ ∈ Ioo b a := ⟨hy₁b, hy₁a⟩; have hy₂ : y₂ ∈ Ioo b a := ⟨hy₂b, hy₂a⟩
  set u₁ : ℕ → L2R := fun n ↦ 𝓕 ((memLp_damped_line hC hbound hy₁ (by positivity : 0 < ε n)).toLp _)
  set u₂ : ℕ → L2R := fun n ↦ 𝓕 ((memLp_damped_line hC hbound hy₂ (by positivity : 0 < ε n)).toLp _)
  obtain ⟨φ₁, hφ₁, hae₁⟩ := exists_subseq_ae_tendsto_of_tendsto_Lp
    ((FourierTransform.continuous_fourier.tendsto _).comp (tendsto_damped_toLp hC hbound hy₁ h₁))
  obtain ⟨φ₂, hφ₂, hae₂⟩ := exists_subseq_ae_tendsto_of_tendsto_Lp
    (((FourierTransform.continuous_fourier.tendsto _).comp
      (tendsto_damped_toLp hC hbound hy₂ h₂)).comp hφ₁.tendsto_atTop)
  have hae_eq (n : ℕ) : (u₂ n : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ Real.exp (-(2 * π * (y₂ - y₁) * ξ)) • (u₁ n : ℝ → ℂ) ξ := by
    have hi (y : ℝ) (hy : y ∈ Ioo b a) :
        Integrable (fun x : ℝ ↦ damp F (ε n) (x + y * I)) volume := by
      simpa [dampF] using integrable_damped_line (ξ := 0) hC hbound hy (by positivity)
    filter_upwards
      [(hi y₁ hy₁).coeFn_fourier_toLp (memLp_damped_line hC hbound hy₁ (by positivity)),
        (hi y₂ hy₂).coeFn_fourier_toLp (memLp_damped_line hC hbound hy₂ (by positivity))]
      with ξ h₁' h₂'
    rw [h₂', h₁']; exact fourier_damped_shift_eq hF hC hbound hy₁ hy₂ (by positivity : 0 < ε n) ξ
  filter_upwards [hae₁, hae₂, ae_all_iff.mpr hae_eq] with ξ hξ₁ hξ₂ hξeq
  exact tendsto_nhds_unique (hξ₂.congr fun m ↦ hξeq (φ₁ (φ₂ m)))
    ((hξ₁.comp hφ₂.tendsto_atTop).const_smul _)

private theorem convex_comb_mem_Ioo {y₀ y : ℝ} (hy₀b : b < y₀) (hy₀a : y₀ < a)
    (hby : b ≤ y) (hya : y ≤ a) (n : ℕ) :
    b < y + (y₀ - y) / ((n : ℝ) + 2) ∧ y + (y₀ - y) / ((n : ℝ) + 2) < a := by
  have hd : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  exact ⟨by rw [← sub_lt_iff_lt_add', lt_div_iff₀ hd]; nlinarith,
    by rw [← lt_sub_iff_add_lt', div_lt_iff₀ hd]; nlinarith⟩

/-- **Boundary exponential `L²` Fourier bound.** Under the hypotheses of
`TauCeti.fourier_strip_shift_ae_eq`, for any base height `y₀ ∈ (b, a)` and every `y ∈ [b, a]`
(including both strip boundary lines `y = b` and `y = a`), the weighted Fourier transform
`ξ ↦ e^{-2π (y - y₀) ξ} 𝓕 (F (· + y₀ * I)) ξ` has `L²` seminorm at most `C`. -/
theorem eLpNorm_exp_neg_mul_fourier_le {y₀ y : ℝ}
    (hF : DifferentiableOn ℂ F {z : ℂ | b < z.im ∧ z.im < a})
    (hbound : ∀ t : ℝ, b < t → t < a → eLpNorm (fun x : ℝ ↦ F (x + t * I)) 2 volume ≤ C)
    (hy₀b : b < y₀) (hy₀a : y₀ < a) (hby : b ≤ y) (hya : y ≤ a)
    (h₀ : MemLp (fun x : ℝ ↦ F (x + y₀ * I)) 2 volume) :
    eLpNorm (fun ξ : ℝ ↦ Real.exp (-(2 * π * (y - y₀) * ξ)) •
      ((𝓕 (h₀.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) 2 volume ≤ C := by
  rcases eq_or_lt_of_le (le_top : C ≤ ⊤) with rfl | hC
  · exact le_top
  set t : ℕ → ℝ := fun n ↦ y + (y₀ - y) / ((n : ℝ) + 2)
  set w : ℝ → ℝ → ℂ := fun s ξ ↦
    Real.exp (-(2 * π * (s - y₀) * ξ)) • ((𝓕 (h₀.toLp _) : L2R) : ℝ → ℂ) ξ
  have ht_lim : Tendsto t atTop (𝓝 y) := by
    simpa [t, div_eq_mul_inv, one_div, Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two] using tendsto_const_nhds.add (((tendsto_one_div_add_atTop_nhds_zero_nat
      (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul (y₀ - y))
  have hmeas (s : ℝ) : AEStronglyMeasurable (w s) volume := (by fun_prop : Continuous fun ξ : ℝ ↦
    Real.exp (-(2 * π * (s - y₀) * ξ))).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have hstep (n : ℕ) : (∫⁻ ξ : ℝ, ‖w (t n) ξ‖ₑ ^ (2 : ℝ)) ≤ C ^ (2 : ℝ) := by
    have ⟨htb, hta⟩ := convex_comb_mem_Ioo hy₀b hy₀a hby hya n
    have htn : MemLp (fun x : ℝ ↦ F (x + t n * I)) 2 volume :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ((hbound (t n) htb hta).trans_lt hC)
    have he : eLpNorm (w (t n)) 2 volume ≤ C := by
      rw [← eLpNorm_congr_ae (fourier_strip_shift_ae_eq hF hC hbound hy₀b hy₀a htb hta h₀ htn),
        Lp.eLpNorm_fourier_eq, Lp.eNorm_toLp]; exact hbound (t n) htb hta
    have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hmeas (t n))
    rw [ENNReal.toReal_ofNat] at heq
    calc _ = ((∫⁻ ξ : ℝ, ‖w (t n) ξ‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ C ^ (2 : ℝ) := by rw [← heq]; exact ENNReal.rpow_le_rpow he (by norm_num)
  have hfatou : (∫⁻ ξ : ℝ, ‖w y ξ‖ₑ ^ (2 : ℝ)) ≤ C ^ (2 : ℝ) :=
    calc _ = ∫⁻ ξ : ℝ, liminf (fun n ↦ ‖w (t n) ξ‖ₑ ^ (2 : ℝ)) atTop := lintegral_congr fun ξ ↦
          (((ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp (continuous_eNorm.comp
            ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(2 * π * (s - y₀) * ξ))).smul
              continuous_const))).tendsto y |>.comp ht_lim).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ ξ : ℝ, ‖w (t n) ξ‖ₑ ^ (2 : ℝ)) atTop :=
          lintegral_liminf_le' fun n ↦ (hmeas (t n)).eNorm.pow_const _
      _ ≤ C ^ (2 : ℝ) :=
          liminf_le_of_frequently_le (Eventually.of_forall hstep).frequently (by isBoundedDefault)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hmeas y),
    ENNReal.toReal_ofNat]
  exact (ENNReal.rpow_le_rpow hfatou (by norm_num)).trans_eq (by rw [← ENNReal.rpow_mul]; norm_num)

private theorem memLp_exp_neg_of_strip {f : L2R} {y : ℝ} (hb0 : b < 0) (ha0 : 0 < a)
    (hby : b ≤ y) (hya : y ≤ a) (hF : DifferentiableOn ℂ F (strip b a)) (hC : C < ⊤)
    (hbound : StripBound F b a C) (hf : ∀ᵐ x : ℝ ∂volume, F x = f x) :
    MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * y * ξ)) • ((𝓕 f : L2R) : ℝ → ℂ) ξ) 2 volume := by
  have h₀ : MemLp (fun x : ℝ ↦ F (x + (0 : ℝ) * I)) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ((hbound 0 hb0 ha0).trans_lt hC)
  have hf0 : (fun x : ℝ ↦ F (x + (0 : ℝ) * I)) =ᵐ[volume] f := by
    filter_upwards [hf] with x hx; simpa using hx
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, ← Lp.ext (h₀.coeFn_toLp.trans hf0)]
  simpa [sub_zero] using (eLpNorm_exp_neg_mul_fourier_le hF hbound hb0 ha0 hby hya h₀).trans_lt hC

/-- **Pointwise Fourier inversion on the strip.** If `F` is holomorphic on
`{z | b < z.im ∧ z.im < a}` with `b < 0 < a`, uniform horizontal `L²` bound `C < ⊤`, and
`F x = f x` for almost every real `x`, then `F` agrees everywhere on the strip with the Fourier
inversion integral of `𝓕 f`. -/
theorem eq_integral_cexp_mul_fourier_of_differentiableOn_strip (f : Lp ℂ 2 (volume : Measure ℝ))
    (hb0 : b < 0) (ha0 : 0 < a)
    (hF : DifferentiableOn ℂ F {z : ℂ | b < z.im ∧ z.im < a}) (hC : C < ⊤)
    (hbound : ∀ y : ℝ, b < y → y < a → eLpNorm (fun x : ℝ ↦ F (x + y * I)) 2 volume ≤ C)
    (hf : ∀ᵐ x : ℝ ∂volume, F x = f x) {z : ℂ} (hzb : b < z.im) (hza : z.im < a) :
    F z = ∫ ξ : ℝ, cexp (2 * π * I * z * ξ) *
      ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := by
  set h := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ((hbound 0 hb0 ha0).trans_lt hC)
  have hfb := memLp_exp_neg_of_strip hb0 ha0 le_rfl (hb0.trans ha0).le hF hC hbound hf
  have hfa := memLp_exp_neg_of_strip hb0 ha0 (hb0.trans ha0).le le_rfl hF hC hbound hf
  set y := z.im
  have hy_mem : MemLp (fun x : ℝ ↦ F (x + y * I)) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ((hbound y hzb hza).trans_lt hC)
  have hshift := fourier_strip_shift_ae_eq hF hC hbound hb0 ha0 hzb hza h hy_mem
  rw [Lp.ext (h.coeFn_toLp.trans (by filter_upwards [hf] with x hx; simpa using hx))] at hshift
  simp only [sub_zero] at hshift
  have h_y2 := memLp_exp_neg_mul_of_mem_Icc hfb hfa hzb.le hza.le
  have hLp_eq : hy_mem.toLp _ = 𝓕⁻ (h_y2.toLp _) := (Lp.fourierTransformₗᵢ ℝ ℂ).injective <| by
    rw [Lp.fourierTransformₗᵢ_apply, Lp.fourierTransformₗᵢ_apply,
      FourierTransform.fourier_fourierInv_eq]; exact Lp.ext (hshift.trans h_y2.coeFn_toLp.symm)
  have hae_line : (fun x : ℝ ↦ F (x + y * I)) =ᵐ[volume]
      fun x : ℝ ↦ ∫ ξ : ℝ, cexp (2 * π * I * (x + y * I) * ξ) * ((𝓕 f : L2R) : ℝ → ℂ) ξ := by
    filter_upwards [hy_mem.coeFn_toLp,
      (integrable_exp_neg_mul_of_mem_Ioo hfb hfa hzb hza).coeFn_fourierInv_toLp h_y2] with x h₁ h₂
    rw [← h₁, hLp_eq, h₂, integral_cexp_mul_line_eq_fourierInv]
  simpa only [y, Complex.re_add_im] using congrFun (Measure.eq_of_ae_eq hae_line
    (hF.continuousOn.comp_continuous (by fun_prop) fun _ ↦ by simpa using And.intro hzb hza)
    ((differentiableOn_integral_cexp_mul hfb hfa).continuousOn.comp_continuous (by fun_prop)
      fun _ ↦ by simpa using And.intro hzb hza)) z.re

end Analysis

/-! ### Paley–Wiener theorems on horizontal strips -/

/-- **Asymmetric Paley–Wiener theorem on a horizontal strip.** For `f ∈ L²(ℝ)` and `b < 0 < a`,
both `e^{-2π a ξ} 𝓕 f(ξ)` and `e^{-2π b ξ} 𝓕 f(ξ)` lie in `L²(ℝ)` if and only if `f` agrees
almost everywhere on `ℝ` with a function `F` holomorphic on `{z | b < z.im ∧ z.im < a}` whose
horizontal translates `x ↦ F (x + y * I)` are uniformly bounded in `L²(ℝ)` for `b < y < a`. -/
theorem memLp_exp_neg_mul_fourier_iff (f : Lp ℂ 2 (volume : Measure ℝ)) {b a : ℝ}
    (hb0 : b < 0) (ha0 : 0 < a) :
    (MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * a * ξ)) •
        ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) 2 volume ∧
      MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * b * ξ)) •
        ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) 2 volume) ↔
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | b < z.im ∧ z.im < a} ∧
        (∀ᵐ x : ℝ ∂volume, F x = f x) ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ y : ℝ, b < y → y < a →
          eLpNorm (fun x : ℝ ↦ F (x + y * I)) 2 volume ≤ C := by
  constructor
  · rintro ⟨ha, hb⟩
    set w : ℝ → ℝ → ℂ := fun s ξ ↦ Real.exp (-(2 * π * s * ξ)) • ((𝓕 f : L2R) : ℝ → ℂ) ξ
    refine ⟨fun z : ℂ ↦ ∫ ξ : ℝ, cexp (2 * π * I * z * ξ) * ((𝓕 f : L2R) : ℝ → ℂ) ξ,
      differentiableOn_integral_cexp_mul hb ha,
      integral_cexp_mul_fourier_ofReal_ae_eq f hb ha hb0 ha0,
      eLpNorm (w b) 2 volume + eLpNorm (w a) 2 volume,
      ENNReal.add_lt_top.mpr ⟨hb.eLpNorm_lt_top, ha.eLpNorm_lt_top⟩, fun y hby hya ↦ ?_⟩
    rw [eLpNorm_integral_cexp_mul_line_eq hb ha hby hya]
    have hle : eLpNorm (w y) 2 volume ≤
        eLpNorm ((fun ξ : ℝ ↦ ‖w b ξ‖) + (fun ξ : ℝ ↦ ‖w a ξ‖)) 2 volume :=
      eLpNorm_mono_real ((by fun_prop : Continuous fun ξ : ℝ ↦
        Real.exp (-(2 * π * y * ξ))).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
        fun ξ ↦ by
          simp only [w, Pi.add_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            ← add_mul]
          exact mul_le_mul_of_nonneg_right (exp_neg_mul_le_add hby.le hya.le) (norm_nonneg _)
    exact hle.trans ((eLpNorm_add_le one_le_two).trans_eq
      (by rw [eLpNorm_norm _ hb.aestronglyMeasurable, eLpNorm_norm _ ha.aestronglyMeasurable]))
  · rintro ⟨F, hF, hf, C, hC, hbound⟩
    exact ⟨memLp_exp_neg_of_strip hb0 ha0 (hb0.trans ha0).le le_rfl hF hC hbound hf,
      memLp_exp_neg_of_strip hb0 ha0 le_rfl (hb0.trans ha0).le hF hC hbound hf⟩

private theorem memLp_exp_abs_iff_neg_and_pos {g : ℝ → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hg : AEStronglyMeasurable g volume) :
    MemLp (fun ξ : ℝ ↦ Real.exp (2 * π * a * |ξ|) • g ξ) 2 volume ↔
      MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * a * ξ)) • g ξ) 2 volume ∧
        MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * (-a) * ξ)) • g ξ) 2 volume := by
  have h2a : 0 ≤ 2 * π * a := by positivity
  refine ⟨fun h ↦ ⟨h.norm.mono' ((by fun_prop : Continuous fun ξ : ℝ ↦
        Real.exp (-(2 * π * a * ξ))).aestronglyMeasurable.smul hg) (ae_of_all _ fun ξ ↦ by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      gcongr; linarith [mul_le_mul_of_nonneg_left (neg_le_abs ξ) h2a]),
    h.norm.mono' ((by fun_prop : Continuous fun ξ : ℝ ↦
        Real.exp (-(2 * π * (-a) * ξ))).aestronglyMeasurable.smul hg) (ae_of_all _ fun ξ ↦ by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      gcongr; linarith [mul_le_mul_of_nonneg_left (le_abs_self ξ) h2a])⟩,
    fun ⟨h₁, h₂⟩ ↦ (h₁.norm.add h₂.norm).mono' ((by fun_prop : Continuous fun ξ : ℝ ↦
        Real.exp (2 * π * a * |ξ|)).aestronglyMeasurable.smul hg) (ae_of_all _ fun ξ ↦ by
      simp only [Pi.add_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rcases le_total 0 ξ with hξ | hξ
      · rw [abs_of_nonneg hξ]
        exact le_add_of_nonneg_of_le (Real.exp_pos _).le (le_of_eq (by congr 1; ring))
      · rw [abs_of_nonpos hξ]
        exact le_add_of_le_of_nonneg (le_of_eq (by congr 1; ring)) (Real.exp_pos _).le)⟩

/-- **Paley–Wiener theorem on a symmetric horizontal strip.** For `f ∈ L²(ℝ)` and any `a : ℝ`,
`e^{2π a |ξ|} 𝓕 f(ξ)` is square integrable if and only if `f` agrees almost everywhere on `ℝ`
with a function `F` holomorphic on `{z : ℂ | |z.im| < a}` with a uniform `L²` bound on
horizontal lines `Im z = y` (`|y| < a`). -/
theorem memLp_exp_mul_fourier_iff (f : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ) :
    MemLp (fun ξ : ℝ ↦ Real.exp (2 * π * a * |ξ|) •
        ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) 2 volume ↔
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | |z.im| < a} ∧
        (∀ᵐ x : ℝ ∂volume, F x = f x) ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ y : ℝ, |y| < a →
          eLpNorm (fun x : ℝ ↦ F (x + y * I)) 2 volume ≤ C := by
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨fun _ ↦ ⟨fun z : ℂ ↦ (f : ℝ → ℂ) z.re,
        fun _ hz ↦ (hz.not_ge (ha.trans (abs_nonneg _))).elim, ae_of_all _ fun _ ↦ rfl,
        0, ENNReal.zero_lt_top, fun _ hy ↦ (hy.not_ge (ha.trans (abs_nonneg _))).elim⟩,
      fun _ ↦ (Lp.memLp (𝓕 f : L2R)).norm.mono' ((by fun_prop : Continuous fun ξ : ℝ ↦
        Real.exp (2 * π * a * |ξ|)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
        (ae_of_all _ fun ξ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le ha)
              (abs_nonneg ξ))))⟩
  · rw [memLp_exp_abs_iff_neg_and_pos ha.le (Lp.aestronglyMeasurable _),
      memLp_exp_neg_mul_fourier_iff f (neg_lt_zero.mpr ha) ha]
    simp only [show {z : ℂ | -a < z.im ∧ z.im < a} = {z : ℂ | |z.im| < a} by ext; exact abs_lt.symm,
      abs_lt, and_imp]

/-! ### Sharpness and boundary examples -/

private abbrev expIic : ℝ → ℂ := (Iic (0 : ℝ)).indicator fun ξ : ℝ ↦ (Real.exp (2 * π * ξ) : ℂ)

private theorem memLp_exp_neg_expIic {c : ℝ} (hc : c < 1) :
    MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * c * ξ)) • expIic ξ) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ Real.exp (-(2 * π * c * ξ)) • expIic ξ) volume :=
    (by fun_prop : Continuous fun ξ : ℝ ↦ Real.exp (-(2 * π * c * ξ))).aestronglyMeasurable.smul
      ((by fun_prop : Continuous fun ξ : ℝ ↦
        (Real.exp (2 * π * ξ) : ℂ)).aestronglyMeasurable.indicator measurableSet_Iic)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  exact ((integrable_indicator_iff measurableSet_Iic).mpr
    (integrableOn_exp_mul_Iic (by nlinarith [Real.pi_pos] : 0 < 4 * π * (1 - c)) 0)).congr
    (ae_of_all _ fun ξ ↦ by
      by_cases hξ : ξ ∈ Iic (0 : ℝ)
      · simp only [expIic, indicator_of_mem hξ, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), Complex.norm_real, sq, ← Real.exp_add]; congr 1; ring
      · simp [expIic, indicator_of_notMem hξ])

private theorem memLp_expIic : MemLp expIic 2 volume := by
  simpa using memLp_exp_neg_expIic zero_lt_one

private theorem integral_cexp_mul_expIic {z : ℂ} (hz : z.im < 1) :
    (∫ ξ : ℝ, cexp (2 * π * I * z * ξ) * expIic ξ) = (2 * π * I * (z - I))⁻¹ := by
  have heq : (fun ξ : ℝ ↦ cexp (2 * π * I * z * ξ) * expIic ξ) =
      (Iic (0 : ℝ)).indicator (fun ξ : ℝ ↦ cexp ((2 * π * (1 + I * z)) * ξ)) := funext fun ξ ↦ by
    by_cases hξ : ξ ∈ Iic (0 : ℝ)
    · rw [expIic, indicator_of_mem hξ, indicator_of_mem hξ, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    · simp [expIic, indicator_of_notMem hξ]
  have hre : (0 : ℝ) < (2 * π * (1 + I * z)).re := by
    rw [show (2 * π * (1 + I * z)).re = 2 * π * (1 - z.im) by simp; ring]; nlinarith [Real.pi_pos]
  rw [heq, integral_indicator measurableSet_Iic, integral_exp_mul_complex_Iic hre, ofReal_zero,
    mul_zero, Complex.exp_zero, one_div]; congr 1; linear_combination (2 * π : ℂ) * Complex.I_sq

private theorem fourier_fourierInv_expIic :
    ((𝓕 (𝓕⁻ (memLp_expIic.toLp _)) : L2R) : ℝ → ℂ) =ᵐ[volume] expIic := by
  simpa only [FourierTransform.fourier_fourierInv_eq] using memLp_expIic.coeFn_toLp

private theorem inv_two_pi_I_sub_I_ae_eq_fourierInv :
    ∀ᵐ x : ℝ ∂volume, (2 * π * I * ((x : ℂ) - I))⁻¹ = (𝓕⁻ (memLp_expIic.toLp _) : L2R) x := by
  have hmem (c : ℝ) (hc : c < 1) : MemLp (fun ξ ↦ Real.exp (-(2 * π * c * ξ)) •
      ((𝓕 (𝓕⁻ (memLp_expIic.toLp _)) : L2R) : ℝ → ℂ) ξ) 2 volume :=
    (memLp_exp_neg_expIic hc).ae_eq (by filter_upwards [fourier_fourierInv_expIic] with ξ h; rw [h])
  filter_upwards [integral_cexp_mul_fourier_ofReal_ae_eq (𝓕⁻ (memLp_expIic.toLp _))
    (hmem (-1) (by norm_num)) (hmem (1 / 2) (by norm_num)) (by norm_num) (by norm_num)] with x hx
  rw [← hx, ← integral_cexp_mul_expIic (z := (x : ℂ)) (by simp)]
  exact integral_congr_ae (by filter_upwards [fourier_fourierInv_expIic] with ξ h; rw [h])

private theorem not_memLp_exp_neg_fourier_expIic :
    ¬ MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * 1 * ξ)) •
      ((𝓕 (𝓕⁻ (memLp_expIic.toLp _)) : L2R) : ℝ → ℂ) ξ) 2 volume := fun hmem ↦
  ((integrableOn_const_iff (C := (1 : ℝ)) (s := Iic (0 : ℝ))).mp
    (((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem).integrableOn.mono'
      aestronglyMeasurable_const (by
        filter_upwards [ae_restrict_mem measurableSet_Iic,
          ae_restrict_of_ae fourier_fourierInv_expIic] with ξ hξ hval
        simp only [hval, expIic, indicator_of_mem hξ, Real.norm_of_nonneg zero_le_one, norm_smul,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_real, mul_one, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, one_pow, le_rfl]))).elim
    (by simp) (by simp [Real.volume_Iic])

/-- Sharpness of `hb0 : b < 0` in `TauCeti.memLp_exp_neg_mul_fourier_iff`: at `b = 0, a = 1`,
`f = 𝓕⁻ (1_{(-∞, 0]} e^{2π ξ})` has a holomorphic extension on `{0 < Im z < 1}` with uniform `L²`
bound and real trace `f`, yet `e^{-2π ξ} 𝓕 f ∉ L²(ℝ)`. -/
example : ∃ f : Lp ℂ 2 (volume : Measure ℝ),
    (∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | 0 < z.im ∧ z.im < 1} ∧
      (∀ᵐ x : ℝ ∂volume, F x = f x) ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ y : ℝ, 0 < y → y < 1 →
        eLpNorm (fun x : ℝ ↦ F (x + y * I)) 2 volume ≤ C) ∧
      ¬ MemLp (fun ξ : ℝ ↦ Real.exp (-(2 * π * 1 * ξ)) •
        ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) 2 volume :=
  ⟨𝓕⁻ (memLp_expIic.toLp _), ⟨fun z : ℂ ↦ if z.im = 0 then ((𝓕⁻ (memLp_expIic.toLp _) : L2R) :
      ℝ → ℂ) z.re else 0, (differentiableOn_const (0 : ℂ)).congr fun z hz ↦ by simp [hz.left.ne'],
    ae_of_all _ fun x ↦ by simp, 0, ENNReal.zero_lt_top, fun y hy _ ↦ by simp [hy.ne']⟩,
    not_memLp_exp_neg_fourier_expIic⟩

/-- Sharpness of the uniform horizontal `L²` bound and boundary threshold in
`TauCeti.memLp_exp_mul_fourier_iff`: `F(z) = (2π i (z - i))⁻¹` is holomorphic on `{|Im z| < 1}` and
lies in `L²(ℝ)` on every line `|y| < 1`, satisfies `TauCeti.memLp_exp_mul_fourier_iff` for every
`a < 1`, yet has no finite uniform `L²` bound on `{|y| < 1}` and fails exponential decay at
`a = 1`. -/
example : ∃ (f : Lp ℂ 2 (volume : Measure ℝ)) (F : ℂ → ℂ),
    DifferentiableOn ℂ F {z : ℂ | |z.im| < 1} ∧ (∀ᵐ x : ℝ ∂volume, F x = f x) ∧
    (∀ y : ℝ, |y| < 1 → MemLp (fun x : ℝ ↦ F (x + y * I)) 2 volume) ∧
    (∀ a : ℝ, a < 1 → MemLp (fun ξ : ℝ ↦ Real.exp (2 * π * a * |ξ|) •
        ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) 2 volume) ∧
    ¬ (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ y : ℝ, |y| < 1 →
        eLpNorm (fun x : ℝ ↦ F (x + y * I)) 2 volume ≤ C) ∧
    ¬ MemLp (fun ξ : ℝ ↦ Real.exp (2 * π * 1 * |ξ|) •
        ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) 2 volume := by
  set f : L2R := 𝓕⁻ (memLp_expIic.toLp _)
  set F : ℂ → ℂ := fun z ↦ (2 * π * I * (z - I))⁻¹
  have hF : DifferentiableOn ℂ F {z : ℂ | |z.im| < 1} :=
    ((differentiable_id.sub_const I).const_mul (2 * π * I)).differentiableOn.inv fun z hz ↦
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) fun h ↦ by
        linarith [(abs_lt.mp (show |z.im| < 1 from hz)).right,
          show z.im = 1 by simpa [sub_eq_zero] using congrArg Complex.im h]
  have hline : ∀ y : ℝ, |y| < 1 → MemLp (fun x : ℝ ↦ F (x + y * I)) 2 volume := fun y hy ↦ by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, show (fun x : ℝ ↦ F (x + y * I)) = fun x : ℝ ↦
        ∫ ξ : ℝ, cexp (2 * π * I * (x + y * I) * ξ) * expIic ξ from funext fun x ↦
        (integral_cexp_mul_expIic (by simpa using (abs_lt.mp hy).right)).symm,
      eLpNorm_integral_cexp_mul_line_eq (memLp_exp_neg_expIic (by norm_num : (-1 : ℝ) < 1))
        (memLp_exp_neg_expIic (by linarith [(abs_lt.mp hy).right] : (y + 1) / 2 < 1))
        (abs_lt.mp hy).left (by linarith [(abs_lt.mp hy).right])]
    exact (memLp_exp_neg_expIic (abs_lt.mp hy).right).eLpNorm_lt_top
  have hpos : ∀ a : ℝ, a < 1 → MemLp (fun ξ : ℝ ↦ Real.exp (2 * π * a * |ξ|) •
      ((𝓕 f : L2R) : ℝ → ℂ) ξ) 2 volume := fun a ha ↦ (memLp_exp_neg_expIic ha).ae_eq (by
    filter_upwards [fourier_fourierInv_expIic] with ξ hval
    rw [hval]; by_cases hξ : ξ ∈ Iic (0 : ℝ)
    · rw [abs_of_nonpos hξ, mul_neg]
    · simp [expIic, indicator_of_notMem hξ])
  have hnot : ¬ MemLp (fun ξ : ℝ ↦ Real.exp (2 * π * 1 * |ξ|) • ((𝓕 f : L2R) : ℝ → ℂ) ξ)
      2 volume := fun h ↦ not_memLp_exp_neg_fourier_expIic
    ((memLp_exp_abs_iff_neg_and_pos zero_le_one (Lp.aestronglyMeasurable _)).mp h).left
  exact ⟨f, F, hF, inv_two_pi_I_sub_I_ae_eq_fourierInv, hline, hpos,
    fun hC ↦ hnot ((memLp_exp_mul_fourier_iff f 1).mpr
      ⟨F, hF, inv_two_pi_I_sub_I_ae_eq_fourierInv, hC⟩), hnot⟩

end TauCeti
