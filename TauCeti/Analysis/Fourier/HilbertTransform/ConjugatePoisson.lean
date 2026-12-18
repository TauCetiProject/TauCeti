/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.Fourier.LpSpace

/-!
# The conjugate Poisson kernel of the upper half-plane

The conjugate Poisson kernel `Q_y (x) = x / (π (x² + y²))`
(`TauCeti.conjugatePoissonKernel`) is the companion of the Poisson kernel `P_y`: the Cauchy
kernel splits as `1 / (t - (x + i y)) = π (-Q_y (x - t) + i P (x + i y, t))`
(`TauCeti.inv_ofReal_sub_eq_conjugatePoissonKernel`). Hence, for a real function `f ∈ Lᵖ`,
`1 ≤ p ≤ ∞`, the imaginary part of the normalized Schwarz integral
`(π i)⁻¹ ∫ f (t) / (t - z) dt` at `z = x + i y` is the conjugate Poisson integral
`(Q_y ∗ f) (x)` (`TauCeti.im_upperHalfPlaneSchwarzIntegralFunNormalized`).

For `y > 0` the kernel is square integrable, and its `L²` Fourier transform is
`-i sign ξ e^{-2π y |ξ|}` (`TauCeti.fourier_conjugatePoissonKernel`). The proof computes the
inverse Fourier integral of this integrable function, which is `Q_y` at every point, and applies
Fourier inversion on `L²`.

## Main definitions

* `TauCeti.conjugatePoissonKernel`: `Q_y (x) = π⁻¹ (x / (x² + y²))`.

## Main results

* `TauCeti.inv_ofReal_sub_eq_conjugatePoissonKernel`: the splitting of the Cauchy kernel.
* `TauCeti.im_upperHalfPlaneSchwarzIntegralFunNormalized`: the imaginary part of the Cauchy
  integral of a real `Lᵖ` function is its conjugate Poisson integral.
* `TauCeti.fourierInv_conjugatePoissonKernel`: `𝓕⁻ (-i sign ξ e^{-2π y |ξ|}) = Q_y`.
* `TauCeti.fourier_conjugatePoissonKernel`: `Q_y ∈ L²` and `𝓕 Q_y = -i sign ξ e^{-2π y |ξ|}`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, (5.1.16)–(5.1.17),
  pp. 317–318, and Exercise 5.1.8, p. 331.
* The inverse Fourier integral of the damped sign function is adapted from B. Braams, `lean-DLMF`,
  `DLMFMathlib/Analysis/Fourier/Sign.lean`.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped Real NNReal ENNReal FourierTransform

namespace TauCeti

/-- **The conjugate Poisson kernel** `Q_y (x) = x / (π (x² + y²))` of the upper half-plane. At
`y = 0` it is the Hilbert kernel `1 / (π x)`, with value `0` at `x = 0`. -/
def conjugatePoissonKernel (y x : ℝ) : ℝ :=
  π⁻¹ * (x / (x ^ 2 + y ^ 2))

/-- The defining formula of `TauCeti.conjugatePoissonKernel`. -/
theorem conjugatePoissonKernel_def (y x : ℝ) :
    conjugatePoissonKernel y x = π⁻¹ * (x / (x ^ 2 + y ^ 2)) :=
  (rfl)

/-- The conjugate Poisson kernel is odd. -/
@[simp]
theorem conjugatePoissonKernel_neg (y x : ℝ) :
    conjugatePoissonKernel y (-x) = -conjugatePoissonKernel y x := by
  simp only [conjugatePoissonKernel_def, neg_sq, neg_div, mul_neg]

/-- The conjugate Poisson kernel vanishes at the origin. -/
@[simp]
theorem conjugatePoissonKernel_zero (y : ℝ) : conjugatePoissonKernel y 0 = 0 := by
  simp [conjugatePoissonKernel_def]

/-- The conjugate Poisson kernel is measurable in `x`. -/
@[fun_prop]
theorem measurable_conjugatePoissonKernel (y : ℝ) : Measurable (conjugatePoissonKernel y) := by
  unfold conjugatePoissonKernel
  fun_prop

/-- **The Cauchy kernel splits into the two Poisson kernels**:
`1 / (t - (x + i y)) = π (-Q_y (x - t) + i P (x + i y, t))` for real `x`, `y`, `t`. -/
theorem inv_ofReal_sub_eq_conjugatePoissonKernel (x y t : ℝ) :
    ((t : ℂ) - (x + y * I))⁻¹ = π * (-(conjugatePoissonKernel y (x - t) : ℂ) +
      I * (upperHalfPlanePoissonKernel (x + y * I) t : ℂ)) := by
  rw [conjugatePoissonKernel_def, upperHalfPlanePoissonKernel_eq]
  have hn : normSq ((t : ℂ) - (x + y * I)) = (x - t) ^ 2 + y ^ 2 := by
    rw [normSq_apply]; simp; ring
  rw [hn]
  rcases eq_or_ne ((x - t) ^ 2 + y ^ 2) 0 with h | h
  · have hy : y = 0 := by nlinarith [sq_nonneg (x - t), sq_nonneg y]
    have ht : t = x := by nlinarith [sq_nonneg (x - t), sq_nonneg y]
    simp [hy, ht]
  refine inv_eq_of_mul_eq_one_right (Complex.ext ?_ ?_) <;>
    simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, neg_re, neg_im, ofReal_re,
      ofReal_im, I_re, I_im, add_im, mul_one, mul_zero, zero_add, add_zero, sub_zero, one_re,
      one_im] <;>
    field_simp <;>
    ring

/-- **The imaginary part of the Cauchy integral**: for a real function `f ∈ Lᵖ`, `1 ≤ p`, the
imaginary part of the normalized Schwarz integral `(π i)⁻¹ ∫ f (t) / (t - z) dt` at
`z = x + i y` is the conjugate Poisson integral `(Q_y ∗ f) (x)`. -/
theorem im_upperHalfPlaneSchwarzIntegralFunNormalized {f : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p) (y : ℝ≥0) (x : ℝ) :
    (upperHalfPlaneSchwarzIntegralFunNormalized (fun t ↦ (f t : ℂ)) (x + y * I)).im =
      ∫ t, conjugatePoissonKernel y (x - t) * f t := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hg (t : ℝ) : (f t : ℂ) / ((t : ℂ) - (x + y * I)) =
      π * (-((conjugatePoissonKernel y (x - t) * f t : ℝ) : ℂ) +
        I * ((upperHalfPlanePoissonKernel (x + y * I) t * f t : ℝ) : ℂ)) := by
    rw [div_eq_mul_inv, inv_ofReal_sub_eq_conjugatePoissonKernel]
    push_cast
    ring
  rw [upperHalfPlaneSchwarzIntegralFunNormalized_def]
  by_cases hQ : Integrable fun t ↦ conjugatePoissonKernel y (x - t) * f t
  · have hP : Integrable fun t ↦ ((upperHalfPlanePoissonKernel (x + y * I) t * f t : ℝ) : ℂ) :=
      ((x + y * I).integrable_upperHalfPlanePoissonKernel_ofReal_mul hp hf.ofReal).congr
        (.of_forall fun t ↦ by simp)
    simp_rw [hg]
    have hQ' : Integrable fun t ↦ -((conjugatePoissonKernel y (x - t) * f t : ℝ) : ℂ) :=
      hQ.ofReal.neg
    rw [integral_const_mul, integral_add hQ' (hP.const_mul I), integral_neg,
      integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
    generalize (∫ t, conjugatePoissonKernel y (x - t) * f t) = A
    generalize (∫ t, upperHalfPlanePoissonKernel (x + y * I) t * f t) = B
    have key : ((π : ℂ) * I)⁻¹ * (π * (-(A : ℂ) + I * B)) = B + I * A := by
      field_simp
      linear_combination (-(A : ℂ)) * I_sq
    rw [key]
    simp
  · have hg' : ¬Integrable fun t ↦ (f t : ℂ) / ((t : ℂ) - (x + y * I)) := by
      intro h
      refine hQ ((h.re.const_mul (-π⁻¹)).congr (.of_forall fun t ↦ ?_))
      simp only [hg, RCLike.re_to_complex, mul_re, ofReal_re, ofReal_im, neg_re, add_re, I_re,
        I_im]
      field_simp
      ring
    rw [integral_undef hg', integral_undef hQ, mul_zero, zero_im]

/-- **The inverse Fourier integral of `-i sign ξ e^{-2π y |ξ|}`** is the conjugate Poisson
kernel `Q_y`, at every point, for `y > 0`. -/
theorem fourierInv_conjugatePoissonKernel {y : ℝ} (hy : 0 < y) (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ ↦ -I * Real.sign ξ * cexp (-(2 * π * y * |ξ|))) x =
      conjugatePoissonKernel y x := by
  have ha : 0 < 2 * π * y := by positivity
  have h := fourierInv_sign_mul_exp_neg_mul_abs ha x
  rw [Real.fourierInv_eq'] at h ⊢
  have he (ξ : ℝ) : cexp (-(2 * π * y * |ξ|)) = (Real.exp (-(2 * π * y * |ξ|)) : ℂ) := by
    push_cast; rfl
  simp_rw [smul_eq_mul] at h
  simp_rw [he, mul_assoc (-I), smul_eq_mul, mul_left_comm _ (-I)]
  rw [integral_const_mul, h, conjugatePoissonKernel_def]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hden : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show 0 < x ^ 2 + y ^ 2 by positivity).ne'
  have h4 : ((2 * π * y : ℝ) : ℂ) ^ 2 + ((2 * π * x : ℝ) : ℂ) ^ 2 =
      4 * π ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
    push_cast; ring
  rw [h4]
  push_cast
  field_simp
  linear_combination (-(4 : ℂ) * x) * I_sq

/-- **The Fourier transform of the conjugate Poisson kernel**: for `y > 0`, `Q_y ∈ L²` and its
`L²` Fourier transform is `-i sign ξ e^{-2π y |ξ|}` almost everywhere. -/
theorem fourier_conjugatePoissonKernel {y : ℝ≥0} (hy : 0 < y) :
    ∃ h : MemLp (fun x ↦ (conjugatePoissonKernel y x : ℂ)) 2,
      ⇑(𝓕 (h.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
        fun ξ ↦ -I * Real.sign ξ * cexp (-(2 * π * y * |ξ|)) := by
  have ha : 0 < 2 * π * (y : ℝ) := by positivity
  set g : ℝ → ℂ := fun ξ ↦ -I * Real.sign ξ * cexp (-(2 * π * y * |ξ|))
  have hge : g = fun ξ ↦ -I * ((Real.sign ξ : ℂ) * (Real.exp (-(2 * π * y * |ξ|)) : ℂ)) := by
    funext ξ
    simp only [g, mul_assoc]
    push_cast
    rfl
  have hg : Integrable g := by
    rw [hge]
    exact (integrable_sign_mul_exp_neg_mul_abs ha).const_mul _
  have hg₂ : MemLp g 2 := by
    refine ((memLp_exp_neg_mul_abs ha 2 two_ne_zero).ofReal (K := ℂ)).of_le
      hg.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    rw [hge]
    rcases Real.sign_apply_eq ξ with hs | hs | hs <;> simp [hs]
  have hinv : ⇑(𝓕⁻ (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun x ↦ (conjugatePoissonKernel y x : ℂ) := by
    filter_upwards [hg.coeFn_fourierInv_toLp hg₂] with x hx
    rw [hx]
    exact fourierInv_conjugatePoissonKernel (by exact_mod_cast hy) x
  have hQ : MemLp (fun x ↦ (conjugatePoissonKernel y x : ℂ)) 2 := (Lp.memLp _).ae_eq hinv
  refine ⟨hQ, ?_⟩
  have hL : hQ.toLp _ = 𝓕⁻ (hg₂.toLp g) := Lp.ext (hQ.coeFn_toLp.trans hinv.symm)
  rw [hL, FourierInvPair.fourier_fourierInv_eq]
  exact hg₂.coeFn_toLp

end TauCeti
