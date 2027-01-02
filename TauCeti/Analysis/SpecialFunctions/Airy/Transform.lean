/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.SpecialFunctions.Airy.Kernel
public import TauCeti.Analysis.SpecialFunctions.Airy.Real
public import TauCeti.MeasureTheory.Function.L2Space.HalfLineTranslate
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.Positive.Compact
import TauCeti.Analysis.InnerProductSpace.Positive.Integral
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.SpecialFunctions.Airy.RealIntegral
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.RankOne

/-!
# The Airy transform on `L²(0, ∞)`

The Airy transform of `f` in `L²(0, ∞)` is the function `t ↦ ∫₀^∞ Ai(x + t) f(x) dx`, that is
`t ↦ ⟪a_t, f⟫` for the translates `a_t = Ai(· + t)` (`TauCeti.tailTranslate Real.airyAi t`). This
file proves that it is a contraction from `L²(0, ∞)` to `L²(s, ∞)` for every real `s`, and that the
operator `airyGram s = ∫ₛ^∞ a_t ⊗ a_t dt` on `L²(0, ∞)`, whose quadratic form is the squared norm of
the transform on `(s, ∞)`, has norm strictly less than `1`. The integral kernel of `airyGram s` is
`∫ₛ^∞ Ai(x + t) Ai(y + t) dt = K_Ai(x + s, y + s)`, so this is the invertibility of `1 - K_Ai` on
`L²(s, ∞)`, on which the resolvent of the Airy kernel and the Tracy–Widom distribution rest.

## Proof

By the contour integral `Ai(y) = (2π)⁻¹ ∫ exp(i (w³ / 3 + y w)) dw` over the line `Im w = κ > 0`,
the function `e^{κt} ⟪a_t, f⟫` is the Fourier transform of `ξ ↦ e^{i w³ / 3} 𝓕(f e^{-κ ·})(ξ)`,
`w = -2πξ + κi`. Since `|e^{i w³ / 3}| ≤ e^{κ³ / 3}` on this line, Plancherel's theorem bounds its
`L²` norm by `e^{κ³ / 3} ‖f‖`, and letting `κ → 0` gives the contraction. The factor `e^{i w³ / 3}`
also has Gaussian decay in `ξ`, so the transform of `f` extends to an entire function. If
`‖airyGram s‖ = 1`, then by compactness some `f ≠ 0` has transform of norm `‖f‖` on `(s, ∞)`. By the
contraction property its transform vanishes on `(-∞, s)`, hence everywhere, which is absurd.

## Main definitions

* `TauCeti.airyGram s`: the operator `∫ₛ^∞ a_t ⊗ a_t dt` on `L²(0, ∞)`.

## Main results

* `TauCeti.airyKernel_eq_inner_tailTranslate`: `K_Ai(x, y) = ⟪a_x, a_y⟫`, so the Airy kernel is the
  Gram kernel of the translates.
* `TauCeti.hasDerivAt_airyKernel_right`, `TauCeti.integral_Ioi_airyKernel_left`: the derivative of
  the Airy kernel in the second variable and its tail integral in the first one.
* `TauCeti.integral_inner_tailTranslate_airyAi_sq_le`: the Airy transform is a contraction.
* `TauCeti.inner_tailTranslate_airyAi_eq_zero_of_forall_lt`: an Airy transform that vanishes on a
  half-line `(-∞, s)` vanishes everywhere.
* `TauCeti.inner_airyGram`: `⟪g, airyGram s f⟫ = ∫ₛ^∞ ⟪a_t, f⟫ ⟪a_t, g⟫ dt`.
* `TauCeti.norm_airyGram_lt_one`, `TauCeti.isUnit_one_sub_airyGram`: `‖airyGram s‖ < 1` for every
  real `s`, so `1 - airyGram s` is invertible.

## References

* C. A. Tracy and H. Widom, *Level-spacing distributions and the Airy kernel*, Comm. Math. Phys.
  159 (1994), 151–174.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §3.8.
-/

public noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace Topology

namespace TauCeti

section Fourier

open Complex Real

variable {κ : ℝ} (f : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))))

/-- The point `-2πξ + κi` of the horizontal line `Im w = κ`. -/
private def linePoint (κ ξ : ℝ) : ℂ := ((-(2 * π) * ξ : ℝ) : ℂ) + κ * I

/-- The Airy integral over the line `Im w = κ`, parametrized by `w = -2πξ + κi`. -/
private theorem integral_cexp_linePoint (hκ : 0 < κ) (y : ℝ) :
    ∫ ξ : ℝ, cexp (I * (linePoint κ ξ ^ 3 / 3 + y * linePoint κ ξ)) = Real.airyAi y := by
  have h := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ cexp (I * (((t : ℂ) + κ * I) ^ 3 / 3 + y * ((t : ℂ) + κ * I)))) (-(2 * π))
  rw [integral_cexp_I_mul_cube_div_three_add_mul_add_mul_I hκ] at h
  simp only [linePoint]
  rw [h, abs_inv, abs_neg, abs_of_pos two_pi_pos, real_smul]
  push_cast
  field_simp

/-- The Gaussian factor `exp(i w³ / 3)` on the line `Im w = κ`. -/
private def lineFactor (κ ξ : ℝ) : ℂ := cexp (I * (linePoint κ ξ ^ 3 / 3))

private theorem norm_lineFactor (κ ξ : ℝ) :
    ‖lineFactor κ ξ‖ = Real.exp (κ ^ 3 / 3) * Real.exp (-(κ * (2 * π) ^ 2) * ξ ^ 2) := by
  have h := norm_cexp_I_mul_cube_div_three_add_mul_add_mul_I 0 (-(2 * π) * ξ) κ
  rw [ofReal_zero, zero_mul, add_zero, mul_zero, sub_zero] at h
  rw [lineFactor, linePoint, h, ← Real.exp_add]
  ring_nf

private theorem continuous_lineFactor (κ : ℝ) : Continuous (lineFactor κ) := by
  unfold lineFactor linePoint
  fun_prop

/-- The damped extension by zero `x ↦ 1_{x > 0} f(x) e^{-κx}`. -/
private def damped (κ : ℝ) : ℝ → ℂ :=
  (Ioi 0).indicator fun x ↦ ((f x * Real.exp (-(κ * x)) : ℝ) : ℂ)

private theorem integrable_mul_exp (hκ : 0 < κ) :
    Integrable (fun x ↦ f x * Real.exp (-(κ * x))) (volume.restrict (Ioi 0)) :=
  (Lp.memLp f).integrable_mul (by simpa using memLp_exp_neg_mul_Ioi hκ 0 2 two_ne_zero)

private theorem integrable_damped (hκ : 0 < κ) : Integrable (damped f κ) :=
  (integrable_indicator_iff measurableSet_Ioi).2 (integrable_mul_exp f hκ).ofReal

/-- The function whose Fourier transform is the damped Airy transform of `f`. -/
private def symbol (κ : ℝ) : ℝ → ℂ := fun ξ ↦ lineFactor κ ξ * 𝓕 (damped f κ) ξ

/-- **The Airy transform as a composition of Fourier transforms.** -/
private theorem fourier_symbol (hκ : 0 < κ) (t : ℝ) :
    𝓕 (symbol f κ) t =
      ((Real.exp (κ * t) * ∫ x in Ioi 0, Real.airyAi (x + t) * f x : ℝ) : ℂ) := by
  let Φ (ξ x : ℝ) : ℂ :=
    cexp (κ * t) * (f x * cexp (I * (linePoint κ ξ ^ 3 / 3 + (x + t : ℝ) * linePoint κ ξ)))
  have hΦ (ξ x : ℝ) : Φ ξ x = cexp ((-2 * π * (ξ * t) : ℝ) * I) * (lineFactor κ ξ *
      (cexp ((-2 * π * (x * ξ) : ℝ) * I) * ((f x * Real.exp (-(κ * x)) : ℝ) : ℂ))) := by
    have h1 : cexp ((-2 * π * (ξ * t) : ℝ) * I) * (cexp (I * (linePoint κ ξ ^ 3 / 3)) *
        (cexp ((-2 * π * (x * ξ) : ℝ) * I) * cexp ((-(κ * x) : ℝ) : ℂ))) =
        cexp (κ * t) * cexp (I * (linePoint κ ξ ^ 3 / 3 + (x + t : ℝ) * linePoint κ ξ)) := by
      simp only [← Complex.exp_add]
      congr 1
      simp only [linePoint]
      push_cast
      linear_combination (-κ * (x + t) : ℂ) * I_sq
    simp only [Φ, lineFactor]
    rw [ofReal_mul (f x), ofReal_exp]
    linear_combination (-f x : ℂ) * h1
  have hint : Integrable (Function.uncurry Φ) (volume.prod (volume.restrict (Ioi 0))) := by
    have h1 : Integrable (fun ξ : ℝ ↦ Real.exp (κ ^ 3 / 3) *
        Real.exp (-(κ * (2 * π) ^ 2) * ξ ^ 2)) :=
      (integrable_exp_neg_mul_sq (by positivity)).const_mul _
    refine (h1.mul_prod (integrable_mul_exp f hκ)).mono ?_ (.of_forall fun p ↦ ?_)
    · refine AEStronglyMeasurable.const_mul (.mul ?_ ?_) _
      · exact continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).comp_snd
      · exact Continuous.aestronglyMeasurable (by unfold linePoint; fun_prop)
    · obtain ⟨ξ, x⟩ := p
      simp only [Function.uncurry_apply_pair, hΦ, norm_mul, norm_exp_ofReal_mul_I, one_mul,
        norm_lineFactor, norm_real, Real.norm_eq_abs, Real.abs_exp]
      exact le_rfl
  have h1 : 𝓕 (symbol f κ) t = ∫ ξ : ℝ, ∫ x in Ioi 0, Φ ξ x := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [hΦ, symbol, Real.fourier_eq', damped]
    rw [integral_const_mul, integral_const_mul, ← integral_indicator measurableSet_Ioi]
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, Set.indicator_mul_right]
    simp only [mul_comm ξ]
  rw [h1, integral_integral_swap hint, ← integral_const_mul, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Φ]
  rw [integral_const_mul, integral_const_mul, integral_cexp_linePoint hκ]
  push_cast
  ring

private theorem memLp_damped (hκ : 0 < κ) : MemLp (damped f κ) 2 := by
  have h : MemLp (fun x ↦ f x * Real.exp (-(κ * x))) 2 (volume.restrict (Ioi 0)) := by
    refine (Lp.memLp f).mono (integrable_mul_exp f hκ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), Real.abs_exp]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.2 (by nlinarith [mem_Ioi.1 hx]))
  have h' : MemLp (fun x ↦ ((f x * Real.exp (-(κ * x)) : ℝ) : ℂ)) 2 (volume.restrict (Ioi 0)) :=
    h.ofReal
  unfold damped
  rwa [memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet]

private theorem integral_norm_damped_sq_le (hκ : 0 < κ) : ∫ x, ‖damped f κ x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have h : (fun x ↦ ‖damped f κ x‖ ^ 2) =
      (Ioi 0).indicator fun x ↦ (‖f x‖ * Real.exp (-(κ * x))) ^ 2 := by
    ext x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp only [damped, indicator_of_mem hx, norm_real, norm_mul, Real.norm_of_nonneg,
        (Real.exp_pos _).le]
    · simp [damped, hx]
  rw [h, integral_indicator measurableSet_Ioi, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _)
    ((Lp.memLp f).integrable_norm_pow two_ne_zero) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by nlinarith [mem_Ioi.1 hx])))

/-- The symbol has Gaussian decay. -/
private theorem norm_symbol_le (κ ξ : ℝ) :
    ‖symbol f κ ξ‖ ≤ (Real.exp (κ ^ 3 / 3) * ∫ x, ‖damped f κ x‖) *
      Real.exp (-(κ * (2 * π) ^ 2) * ξ ^ 2) := by
  rw [symbol, norm_mul, norm_lineFactor, mul_right_comm]
  gcongr
  exact norm_fourier_le_integral_norm _ _

private theorem continuous_symbol (hκ : 0 < κ) : Continuous (symbol f κ) :=
  (continuous_lineFactor κ).mul (integrable_damped f hκ).continuous_fourier

private theorem integrable_symbol (hκ : 0 < κ) : Integrable (symbol f κ) :=
  ((integrable_exp_neg_mul_sq (by positivity)).const_mul _).mono'
    (continuous_symbol f hκ).aestronglyMeasurable (.of_forall (norm_symbol_le f κ))

private theorem norm_symbol_le_mul_norm_fourier (hκ : 0 < κ) (ξ : ℝ) :
    ‖symbol f κ ξ‖ ≤ Real.exp (κ ^ 3 / 3) * ‖𝓕 (damped f κ) ξ‖ := by
  rw [symbol, norm_mul, norm_lineFactor]
  gcongr
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ξ, mul_pos hκ (sq_pos_of_pos two_pi_pos)]))

private theorem memLp_symbol (hκ : 0 < κ) : MemLp (symbol f κ) 2 :=
  ((integrable_damped f hκ).memLp_fourier_two (memLp_damped f hκ)).of_le_mul
    (continuous_symbol f hκ).aestronglyMeasurable
    (.of_forall (norm_symbol_le_mul_norm_fourier f hκ))

/-- Plancherel's theorem for the damped Airy transform. -/
private theorem integral_exp_mul_airy_sq_le (hκ : 0 < κ) :
    ∫ t, ‖𝓕 (symbol f κ) t‖ ^ 2 ≤ Real.exp (κ ^ 3 / 3) ^ 2 * ‖f‖ ^ 2 := by
  rw [(integrable_symbol f hκ).integral_norm_fourier_sq_eq (memLp_symbol f hκ)]
  have h1 := (integrable_damped f hκ).memLp_fourier_two (memLp_damped f hκ)
  calc ∫ ξ, ‖symbol f κ ξ‖ ^ 2
      ≤ ∫ ξ, Real.exp (κ ^ 3 / 3) ^ 2 * ‖𝓕 (damped f κ) ξ‖ ^ 2 := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
          ((h1.integrable_norm_pow two_ne_zero).const_mul _) (.of_forall fun ξ ↦ ?_)
        simp only [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_symbol_le_mul_norm_fourier f hκ ξ) 2
    _ = Real.exp (κ ^ 3 / 3) ^ 2 * ∫ x, ‖damped f κ x‖ ^ 2 := by
        rw [integral_const_mul,
          (integrable_damped f hκ).integral_norm_fourier_sq_eq (memLp_damped f hκ)]
    _ ≤ _ := by gcongr; exact integral_norm_damped_sq_le f hκ

/-- Every `f` in `L²(0, ∞)` has an entire function that extends its Airy transform, up to the
factor `e^{-t}`. -/
private theorem exists_analytic_eq (f : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∃ V : ℂ → ℂ, AnalyticOnNhd ℂ V univ ∧ ∀ t : ℝ, V t = 𝓕 (symbol f 1) t := by
  refine ⟨fun z ↦ ∫ ξ : ℝ, cexp (-2 * π * (z * ξ) * I) * symbol f 1 ξ,
    analyticOnNhd_integral_of_dominated isOpen_univ (fun z _ ↦ ?_) (fun z _ ↦ ?_)
      (.of_forall fun ξ ↦ ?_), fun t ↦ ?_⟩
  · exact (Continuous.mul (by fun_prop) (continuous_symbol f one_pos)).aestronglyMeasurable
  · set R := |z.im| + 1
    set M := Real.exp (1 ^ 3 / 3) * ∫ x, ‖damped f 1 x‖
    refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos,
      fun ξ ↦ M * Real.exp (R ^ 2 / 2) * Real.exp (-((2 * π) ^ 2 / 2) * ξ ^ 2),
      (integrable_exp_neg_mul_sq (by positivity)).const_mul _, .of_forall fun ξ y hy ↦ ?_⟩
    have hy1 : |y.im| ≤ R := by
      have h1 := (abs_im_le_norm (y - z)).trans (mem_ball_iff_norm.1 hy).le
      rw [sub_im] at h1
      linarith [abs_sub_abs_le_abs_sub y.im z.im]
    have hre : (-2 * π * (y * ξ) * I : ℂ).re = 2 * π * ξ * y.im := by
      simp
      ring
    rw [norm_mul, Complex.norm_exp, hre, mul_comm]
    have hM : 0 ≤ M := by positivity
    have hle : 2 * π * ξ * y.im ≤ (2 * π * ξ) ^ 2 / 2 + R ^ 2 / 2 := by
      have h1 : y.im ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [neg_abs_le y.im])
        ((le_abs_self _).trans hy1)
      nlinarith [sq_nonneg (2 * π * ξ - y.im)]
    calc _ ≤ M * Real.exp (-(1 * (2 * π) ^ 2) * ξ ^ 2) * Real.exp (2 * π * ξ * y.im) := by
          gcongr
          exact norm_symbol_le f 1 ξ
      _ = M * Real.exp (-(1 * (2 * π) ^ 2) * ξ ^ 2 + 2 * π * ξ * y.im) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ M * Real.exp (R ^ 2 / 2 + -((2 * π) ^ 2 / 2) * ξ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hM
      _ = _ := by rw [Real.exp_add, ← mul_assoc]
  · exact Differentiable.differentiableOn (by fun_prop)
  · rw [Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp [mul_comm, mul_assoc]

end Fourier

/-- The curve `t ↦ Ai(· + t)` in `L²(0, ∞)` has derivative `t ↦ Ai'(· + t)`. -/
theorem hasDerivAt_tailTranslate_airyAi (t : ℝ) :
    HasDerivAt (tailTranslate Real.airyAi) (tailTranslate (deriv Real.airyAi) t) t :=
  superexponentialDecay_airyAi.hasDerivAt_tailTranslate superexponentialDecay_deriv_airyAi
    (fun x ↦ (Real.differentiable_airyAi x).hasDerivAt) t

/-- The curve `t ↦ Ai(· + t)` in `L²(0, ∞)` is continuous. -/
theorem continuous_tailTranslate_airyAi : Continuous (tailTranslate Real.airyAi) :=
  superexponentialDecay_airyAi.continuous_tailTranslate

/-- The Airy kernel is the Gram kernel of the translates of `Ai`:
`K_Ai(x, y) = ⟪Ai(· + x), Ai(· + y)⟫` in `L²(0, ∞)`. -/
theorem airyKernel_eq_inner_tailTranslate (x y : ℝ) :
    airyKernel x y = ⟪tailTranslate Real.airyAi x, tailTranslate Real.airyAi y⟫ := by
  rw [superexponentialDecay_airyAi.inner_tailTranslate_tailTranslate superexponentialDecay_airyAi,
    airyKernel_def]
  simp only [add_comm]

/-- The derivative of the Airy kernel in the second variable:
`∂_y K_Ai(x, y) = ⟪Ai(· + x), Ai'(· + y)⟫` in `L²(0, ∞)`. -/
theorem hasDerivAt_airyKernel_right (x y : ℝ) : HasDerivAt (airyKernel x)
    ⟪tailTranslate Real.airyAi x, tailTranslate (deriv Real.airyAi) y⟫ y := by
  rw [funext (airyKernel_eq_inner_tailTranslate x)]
  simpa using (hasDerivAt_const y (tailTranslate Real.airyAi x)).inner ℝ
    (hasDerivAt_tailTranslate_airyAi y)

/-- The tail integral of the Airy kernel in the first variable: `∫ₓ^∞ K_Ai(t, y) dt` is the inner
product in `L²(0, ∞)` of the translates by `x` and `y` of `s ↦ ∫ₛ^∞ Ai` and `Ai`. -/
theorem integral_Ioi_airyKernel_left (x y : ℝ) : ∫ t in Ioi x, airyKernel t y =
    ⟪tailTranslate (fun s ↦ ∫ t in Ioi s, Real.airyAi t) x, tailTranslate Real.airyAi y⟫ := by
  rw [← superexponentialDecay_airyAi.integral_Ioi_tailTranslate x, real_inner_comm,
    ← integral_inner (superexponentialDecay_airyAi.tailTranslate.integrableOn_Ioi x)]
  exact integral_congr_ae (.of_forall fun t ↦ by
    simp only [airyKernel_eq_inner_tailTranslate, real_inner_comm])

section Contraction

variable (f : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))))

private theorem fourier_symbol_eq_inner {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    𝓕 (symbol f κ) t = ((Real.exp (κ * t) * ⟪tailTranslate Real.airyAi t, f⟫ : ℝ) : ℂ) := by
  rw [fourier_symbol f hκ, superexponentialDecay_airyAi.inner_tailTranslate]

/-- **The Airy transform is a contraction**: `∫ₛ^∞ ⟪Ai(· + t), f⟫² dt ≤ ‖f‖²` for every `f` in
`L²(0, ∞)` and every `s`. -/
theorem integral_inner_tailTranslate_airyAi_sq_le (s : ℝ) :
    ∫ t in Ioi s, ⟪tailTranslate Real.airyAi t, f⟫ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hbound (κ : ℝ) (hκ : 0 < κ) : ∫ t in Ioi s, ⟪tailTranslate Real.airyAi t, f⟫ ^ 2 ≤
      Real.exp (-(κ * s)) ^ 2 * (Real.exp (κ ^ 3 / 3) ^ 2 * ‖f‖ ^ 2) := by
    have hint : Integrable (fun t ↦ ‖𝓕 (symbol f κ) t‖ ^ 2) :=
      ((integrable_symbol f hκ).memLp_fourier_two (memLp_symbol f hκ)).integrable_norm_pow
        two_ne_zero
    calc ∫ t in Ioi s, ⟪tailTranslate Real.airyAi t, f⟫ ^ 2
        ≤ ∫ t in Ioi s, Real.exp (-(κ * s)) ^ 2 * ‖𝓕 (symbol f κ) t‖ ^ 2 := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
            (hint.integrableOn.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [fourier_symbol_eq_inner f hκ, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_pow,
            ← mul_assoc, ← Real.exp_add, mul_pow]
          refine le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (Real.one_le_exp ?_))
          nlinarith [mem_Ioi.1 ht]
      _ = Real.exp (-(κ * s)) ^ 2 * ∫ t in Ioi s, ‖𝓕 (symbol f κ) t‖ ^ 2 :=
          integral_const_mul _ _
      _ ≤ _ := by
          gcongr
          exact (setIntegral_le_integral hint (.of_forall fun _ ↦ sq_nonneg _)).trans
            (integral_exp_mul_airy_sq_le f hκ)
  have hlim : Tendsto (fun κ : ℝ ↦ Real.exp (-(κ * s)) ^ 2 * (Real.exp (κ ^ 3 / 3) ^ 2 * ‖f‖ ^ 2))
      (𝓝[>] 0) (𝓝 (‖f‖ ^ 2)) := by
    have h : Continuous fun κ : ℝ ↦
      Real.exp (-(κ * s)) ^ 2 * (Real.exp (κ ^ 3 / 3) ^ 2 * ‖f‖ ^ 2) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hbound)

/-- If the Airy transform of `f` vanishes on a half-line `(-∞, s)`, it vanishes everywhere, since it
extends to an entire function. -/
theorem inner_tailTranslate_airyAi_eq_zero_of_forall_lt {s : ℝ}
    (h : ∀ t < s, ⟪tailTranslate Real.airyAi t, f⟫ = 0) (t : ℝ) :
    ⟪tailTranslate Real.airyAi t, f⟫ = 0 := by
  obtain ⟨V, hV, hVt⟩ := exists_analytic_eq f
  have hzero : ∃ᶠ z in 𝓝[≠] ((s - 1 : ℝ) : ℂ), V z = 0 := by
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] (s - 1), V t = 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_one_lt s))] with t ht
      rw [hVt, fourier_symbol_eq_inner f one_pos, h t ht, mul_zero, Complex.ofReal_zero]
    have hmap : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] (s - 1)) (𝓝[≠] ((s - 1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun t ht h ↦
        ht (Complex.ofReal_injective h)
    exact hmap.frequently hev.frequently
  have hV0 := hV.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ _) hzero (mem_univ (t : ℂ))
  rw [hVt, fourier_symbol_eq_inner f one_pos, Pi.zero_apply] at hV0
  exact (mul_eq_zero.1 (Complex.ofReal_eq_zero.1 hV0)).resolve_left (Real.exp_pos _).ne'

end Contraction

/-- The curve `t ↦ Ai(· + t)` in `L²(0, ∞)` is square-integrable on every half-line `(s, ∞)`. -/
theorem memLp_tailTranslate_airyAi (s : ℝ) :
    MemLp (tailTranslate Real.airyAi) 2 (volume.restrict (Ioi s)) :=
  superexponentialDecay_airyAi.tailTranslate.memLp s two_ne_zero

/-- The operator `∫ₛ^∞ a_t ⊗ a_t dt` on `L²(0, ∞)`, where `a_t(x) = Ai(x + t)`. Its integral kernel
is `∫ₛ^∞ Ai(x + t) Ai(y + t) dt = K_Ai(x + s, y + s)`: it is the Airy kernel on `L²(s, ∞)`,
transported to `L²(0, ∞)` by translation. -/
def airyGram (s : ℝ) :
    Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  ∫ t in Ioi s, InnerProductSpace.rankOne ℝ (tailTranslate Real.airyAi t)
    (tailTranslate Real.airyAi t)

/-- The defining formula of `airyGram`. -/
theorem airyGram_def (s : ℝ) :
    airyGram s = ∫ t in Ioi s, InnerProductSpace.rankOne ℝ (tailTranslate Real.airyAi t)
      (tailTranslate Real.airyAi t) := (rfl)

/-- The operator `airyGram s` is positive. -/
theorem isPositive_airyGram (s : ℝ) : (airyGram s).IsPositive :=
  ContinuousLinearMap.isPositive_integral fun _ ↦ InnerProductSpace.isPositive_rankOne_self _

/-- The matrix coefficients of `airyGram s` are the inner products in `L²(s, ∞)` of Airy
transforms. -/
theorem inner_airyGram (s : ℝ) (f g : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ⟪g, airyGram s f⟫ =
      ∫ t in Ioi s, ⟪tailTranslate Real.airyAi t, f⟫ * ⟪tailTranslate Real.airyAi t, g⟫ := by
  have h := memLp_tailTranslate_airyAi s
  rw [airyGram_def, inner_integral_rankOne_apply (h.integrable_rankOne h)]
  simp only [real_inner_comm g]

/-- The quadratic form of `airyGram s` is the squared norm of the Airy transform on `(s, ∞)`. -/
theorem inner_airyGram_self (s : ℝ) (f : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ⟪airyGram s f, f⟫ = ∫ t in Ioi s, ⟪tailTranslate Real.airyAi t, f⟫ ^ 2 := by
  rw [real_inner_comm, inner_airyGram]
  simp only [sq]

/-- **The Airy transform is a strict contraction on every half-line**: the operator
`∫ₛ^∞ a_t ⊗ a_t dt` has norm less than `1` for every real `s`. -/
theorem norm_airyGram_lt_one (s : ℝ) : ‖airyGram s‖ < 1 := by
  refine (isPositive_airyGram s).norm_lt_of_isCompactOperator
    (ContinuousLinearMap.isCompactOperator_integral <| .of_forall fun _ ↦
      InnerProductSpace.isCompactOperator_rankOne _ _) one_pos fun f hf ↦ ?_
  rw [RCLike.re_to_real, inner_airyGram_self, one_mul]
  refine (integral_inner_tailTranslate_airyAi_sq_le f s).lt_of_ne fun heq ↦ hf ?_
  have hcont : Continuous fun t ↦ ⟪tailTranslate Real.airyAi t, f⟫ :=
    continuous_tailTranslate_airyAi.inner continuous_const
  have hint (s' : ℝ) : IntegrableOn (fun t ↦ ⟪tailTranslate Real.airyAi t, f⟫ ^ 2) (Ioi s') :=
    (MemLp.inner_const (𝕜 := ℝ) (memLp_tailTranslate_airyAi s') f).integrable_sq
  -- No mass of the transform is left on `(-∞, s)`, since the transform is a contraction.
  have hzero (t : ℝ) (ht : t < s) : ⟪tailTranslate Real.airyAi t, f⟫ = 0 := by
    have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := t - 1) (b := s))
      measurableSet_Ioi ((hint (t - 1)).mono_set Ioc_subset_Ioi_self) (hint s)
    rw [Ioc_union_Ioi_eq_Ioi (by linarith), heq] at hsplit
    have hle := integral_inner_tailTranslate_airyAi_sq_le f (t - 1)
    by_contra hne
    have hpos : 0 < ∫ u in Ioc (t - 1) s, ⟪tailTranslate Real.airyAi u, f⟫ ^ 2 := by
      rw [← intervalIntegral.integral_of_le (by linarith)]
      exact intervalIntegral.integral_pos (by linarith) (hcont.pow 2).continuousOn
        (fun _ _ ↦ sq_nonneg _) ⟨t, ⟨by linarith, ht.le⟩, by positivity⟩
    linarith
  have hall := inner_tailTranslate_airyAi_eq_zero_of_forall_lt f hzero
  simpa [hall] using heq.symm

/-- The operator `1 - airyGram s` is invertible for every real `s`, so the resolvent
`(1 - airyGram s)⁻¹` exists. -/
theorem isUnit_one_sub_airyGram (s : ℝ) : IsUnit (1 - airyGram s) :=
  isUnit_one_sub_of_norm_lt_one (norm_airyGram_lt_one s)

end TauCeti
