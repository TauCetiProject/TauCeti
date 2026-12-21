/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Basic.Complex.OfRealSub
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.Fourier.LpSpace

/-!
# The conjugate Poisson kernel of the upper half-plane

The conjugate Poisson kernel `Q_y (x) = x / (π (x² + y²))`
(`TauCeti.conjugatePoissonKernel`) is the companion of the Poisson kernel `P_y`: the Cauchy
kernel splits as `1 / (t - (x + i y)) = π (-Q_y (x - t) + i P (x + i y, t))`
(`TauCeti.inv_ofReal_sub_eq_conjugatePoissonKernel`). Hence, for a real function `f ∈ Lᵖ`,
`1 ≤ p < ∞`, the imaginary part of the normalized Schwarz integral
`(π i)⁻¹ ∫ f (t) / (t - z) dt` at `z = x + i y` with `y > 0` is the conjugate Poisson integral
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
  integral equals the integral against `Q_y` under Lean’s integral convention.
* `TauCeti.fourierInv_neg_I_mul_sign_mul_exp_eq_conjugatePoissonKernel`:
  `𝓕⁻ (-i sign ξ e^{-2π y |ξ|}) = Q_y`.
* `TauCeti.fourier_conjugatePoissonKernel`: `Q_y ∈ L²` and `𝓕 Q_y = -i sign ξ e^{-2π y |ξ|}`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, (5.1.16)–(5.1.17),
  pp. 317–318, and Exercise 5.1.8, p. 331.
* The inverse transform formula follows B. Braams, `lean-DLMF`,
  `DLMFMathlib/Analysis/Fourier/Sign.lean`.
* The definition and Cauchy kernel splitting follow B. Braams, `lean-SFIT`,
  `SFIT/Hilbert/Basic/Kernels.lean` and `SFIT/Hilbert/Poisson.lean` (`cauchyIntegral_eq`).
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

/-- At height zero the conjugate Poisson kernel is the Hilbert kernel. -/
theorem conjugatePoissonKernel_zero_left (x : ℝ) :
    conjugatePoissonKernel 0 x = 1 / (π * x) := by
  by_cases hx : x = 0
  · simp [hx]
  simp [conjugatePoissonKernel_def]
  field_simp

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
  rw [sub_add_eq_sub_sub, ← ofReal_sub, inv_ofReal_sub_ofReal_mul_I,
    conjugatePoissonKernel_def, upperHalfPlanePoissonKernel_eq, normSq_ofReal_sub]
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add, add_re, mul_re, sub_self]
  push_cast
  rw [← neg_sub (t : ℂ) x, neg_sq]
  field_simp

/-- **The imaginary part of the Cauchy integral**: for a real function `f ∈ Lᵖ`, `1 ≤ p`, the
imaginary part of the normalized Schwarz integral `(π i)⁻¹ ∫ f (t) / (t - z) dt` at
`z = x + i y` equals the integral against `Q_y`. This identity includes `p = ∞` and
`y = 0`, where both integrals may be undefined and hence zero by convention. -/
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
theorem fourierInv_neg_I_mul_sign_mul_exp_eq_conjugatePoissonKernel {y : ℝ} (hy : 0 < y) (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ ↦ -I * Real.sign ξ * cexp (-(2 * π * y * |ξ|))) x =
      conjugatePoissonKernel y x := by
  have ha : 0 < 2 * π * y := by positivity
  rw [Real.fourierInv_eq']
  have hphase (ξ : ℝ) : ((2 * π * inner ℝ ξ x : ℝ) : ℂ) = ((2 * π * x : ℝ) : ℂ) * ξ := by
    rw [Real.inner_apply, ← ofReal_mul, mul_comm ξ x, ← mul_assoc]
  have he (ξ : ℝ) : cexp (-(2 * π * y * |ξ|)) = (Real.exp (-(2 * π * y * |ξ|)) : ℂ) := by
    simp [ofReal_exp]
  simp_rw [he, mul_assoc (-I), ← ofReal_mul, hphase, smul_eq_mul, mul_left_comm _ (-I)]
  rw [integral_const_mul, integral_exp_mul_I_mul_sign_mul_exp_neg_mul_abs ha,
    conjugatePoissonKernel_def]
  have cancel (z : ℂ) : -I * (z * I) = z := by linear_combination -z * I_sq
  rw [cancel]
  congr 1
  field_simp
  ring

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
    simp [ofReal_exp]
  have hg : Integrable g := by
    rw [hge]
    simp_rw [← ofReal_mul]
    exact (integrable_sign_mul_exp_neg_mul_abs ha).ofReal.const_mul _
  have hg₂ : MemLp g 2 := by
    refine ((memLp_exp_neg_mul_abs ha 2 two_ne_zero).ofReal (K := ℂ)).of_le
      hg.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    rw [hge]
    rcases Real.sign_apply_eq ξ with hs | hs | hs <;> simp [hs]
  have hinv : ⇑(𝓕⁻ (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun x ↦ (conjugatePoissonKernel y x : ℂ) := by
    filter_upwards [hg.coeFn_fourierInv_toLp hg₂] with x hx
    rw [hx]
    exact fourierInv_neg_I_mul_sign_mul_exp_eq_conjugatePoissonKernel (by exact_mod_cast hy) x
  have hQ : MemLp (fun x ↦ (conjugatePoissonKernel y x : ℂ)) 2 := (Lp.memLp _).ae_eq hinv
  refine ⟨hQ, ?_⟩
  have hL : hQ.toLp _ = 𝓕⁻ (hg₂.toLp g) := Lp.ext (hQ.coeFn_toLp.trans hinv.symm)
  rw [hL, FourierInvPair.fourier_fourierInv_eq]
  exact hg₂.coeFn_toLp

/-- At positive height the complex-valued conjugate Poisson kernel belongs to `L²`. -/
theorem memLp_conjugatePoissonKernel {y : ℝ≥0} (hy : 0 < y) :
    MemLp (fun x ↦ (conjugatePoissonKernel y x : ℂ)) 2 :=
  (fourier_conjugatePoissonKernel hy).elim fun h _ ↦ h

end TauCeti
