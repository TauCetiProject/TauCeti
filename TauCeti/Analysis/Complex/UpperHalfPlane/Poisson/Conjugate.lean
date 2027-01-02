/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Fourier
import TauCeti.Analysis.Fourier.Exp.NegAbs
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.LpSpace.Convolution
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# The conjugate Poisson kernel of the upper half-plane

The conjugate Poisson kernel `Q_y (x) = x / (π (x² + y²))`
(`TauCeti.conjugatePoissonKernel`) is the companion of the Poisson kernel `P_y`: the Cauchy
kernel splits as `1 / (t - (x + i y)) = π (-Q_y (x - t) + i P (x + i y, t))`.
For a real function integrable against the Poisson measure, the imaginary part of
`(π i)⁻¹ ∫ f (t) / (t - z) dt` at `z = x + i y` is the conjugate Poisson integral
`(Q_y ∗ f) (x)` (`TauCeti.im_upperHalfPlaneSchwarzIntegralFunNormalized`).

For `y ≠ 0` the kernel lies in `Lᵖ` for every `1 < p ≤ ∞`
(`TauCeti.memLp_conjugatePoissonKernel_ofReal`). For `y > 0` its `L²` Fourier transform is
`-i sign ξ e^{-2π y |ξ|}` (`TauCeti.fourier_conjugatePoissonKernel`). The proof computes the
inverse Fourier integral of this integrable function, which is `Q_y` at every point, and applies
Fourier inversion on `L²`.

The semigroup law `P_y ∗ P_s = P_{y + s}` of the Poisson kernels `P_y = cauchyPDFReal 0 y`
extends to two convolution identities involving the conjugate kernels:
`Q_y ∗ P_s = Q_{y + s}` and `Q_y ∗ Q_s = -P_{y + s}` at every point, for `y, s > 0`
(`TauCeti.conjugatePoissonKernel_convolution_cauchyPDFReal`,
`TauCeti.conjugatePoissonKernel_convolution_conjugatePoissonKernel`). The second identity leaves the
family of conjugate kernels, so the `Q_y` alone are not closed under convolution. On the Fourier
side these are the products `e^{-2π y |ξ|} e^{-2π s |ξ|}` multiplied by `-i sign ξ` and by
`(-i sign ξ)²`, which equals `-1` for `ξ ≠ 0`, hence almost everywhere;
since `Q_y` is square integrable but not integrable, the convolution is computed by the convolution
theorem for `L²` functions (`MeasureTheory.MemLp.convolution_eq_integral_fourier_mul_fourier`).

## Main definitions

* `TauCeti.conjugatePoissonKernel`: `Q_y (x) = π⁻¹ (x / (x² + y²))`.

## Main results

* `TauCeti.memLp_conjugatePoissonKernel_ofReal`: `Q_y ∈ Lᵖ` for `y ≠ 0` and `1 < p ≤ ∞`.
* `inv_ofReal_sub_eq_pi_mul_neg_conjugatePoissonKernel_add_I_mul_upperHalfPlanePoissonKernel`:
  the splitting of the Cauchy kernel.
* `TauCeti.im_upperHalfPlaneSchwarzIntegralFunNormalized`: the imaginary part of the Cauchy
  integral equals the integral against `Q_y` under Lean’s integral convention.
* `TauCeti.fourierInv_neg_I_mul_sign_mul_exp_eq_conjugatePoissonKernel`:
  `𝓕⁻ (-i sign ξ e^{-2π y |ξ|}) = Q_y`.
* `TauCeti.fourier_conjugatePoissonKernel`: `Q_y ∈ L²` and `𝓕 Q_y = -i sign ξ e^{-2π y |ξ|}`.
* `TauCeti.conjugatePoissonKernel_convolution_cauchyPDFReal`: `Q_y ∗ P_s = Q_{y + s}`.
* `TauCeti.conjugatePoissonKernel_convolution_conjugatePoissonKernel`: `Q_y ∗ Q_s = -P_{y + s}`.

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

open MeasureTheory Complex ProbabilityTheory
open scoped Real NNReal ENNReal FourierTransform Convolution RealInnerProductSpace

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

/-- At nonzero height the complex-valued conjugate Poisson kernel belongs to `Lᵖ` for every
exponent `1 < p ≤ ∞`, since it is bounded by a multiple of `(1 + x ^ 2) ^ (-1 / 2)`. -/
theorem memLp_conjugatePoissonKernel_ofReal {y : ℝ} (hy : y ≠ 0) {p : ℝ≥0∞} (hp : 1 < p) :
    MemLp (fun x ↦ (conjugatePoissonKernel y x : ℂ)) p := by
  have hm : AEStronglyMeasurable (fun x ↦ (conjugatePoissonKernel y x : ℂ)) :=
    (measurable_conjugatePoissonKernel y).complex_ofReal.aestronglyMeasurable
  have hy' : 0 < |y| := abs_pos.2 hy
  have hle (x : ℝ) : ‖(conjugatePoissonKernel y x : ℂ)‖ ≤
      π⁻¹ * (|y|⁻¹ + 1) * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) := by
    have hd : 0 < |x| ^ 2 + |y| ^ 2 := by positivity
    have h₁ : |x| / (|x| ^ 2 + |y| ^ 2) ≤ |y|⁻¹ := by
      rw [div_le_iff₀ hd, inv_mul_eq_div, le_div_iff₀ hy']
      nlinarith [sq_nonneg (|x| - |y|), sq_nonneg |x|, sq_nonneg |y|]
    have h₂ : |x| / (|x| ^ 2 + |y| ^ 2) * |x| ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hd]
      nlinarith [sq_nonneg |y|]
    have h₃ : √(1 + |x| ^ 2) ≤ 1 + |x| := by
      simpa only [Real.norm_eq_abs] using sqrt_one_add_norm_sq_le x
    have hnorm : ‖(conjugatePoissonKernel y x : ℂ)‖ =
        π⁻¹ * (|x| / (|x| ^ 2 + |y| ^ 2)) := by
      simp only [norm_real, Real.norm_eq_abs, conjugatePoissonKernel_def, abs_mul,
        abs_of_pos (inv_pos.2 Real.pi_pos), abs_div, ← sq_abs x, ← sq_abs y, abs_of_pos hd]
    have hweight : (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ) = (√(1 + |x| ^ 2))⁻¹ := by
      rw [Real.norm_eq_abs, neg_div, Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
    rw [hnorm, hweight, mul_assoc, ← div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).2 ?_) (by positivity)
    calc |x| / (|x| ^ 2 + |y| ^ 2) * √(1 + |x| ^ 2)
        ≤ |x| / (|x| ^ 2 + |y| ^ 2) * (1 + |x|) := by gcongr
      _ ≤ |y|⁻¹ + 1 := by linarith
  rcases eq_or_ne p ∞ with rfl | hp'
  · refine memLp_top_of_bound hm (π⁻¹ * (|y|⁻¹ + 1)) (.of_forall fun x ↦ (hle x).trans ?_)
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by norm_num))
  · refine memLp_of_norm_le_mul_rpow_neg_one_add_norm_sq (s := 1) ?_ hm hle
    simpa using ENNReal.toReal_strict_mono hp' hp

/-- **The Cauchy kernel splits into the two Poisson kernels**:
`1 / (t - (x + i y)) = π (-Q_y (x - t) + i P (x + i y, t))` for real `x`, `y`, `t`. -/
theorem inv_ofReal_sub_eq_pi_mul_neg_conjugatePoissonKernel_add_I_mul_upperHalfPlanePoissonKernel
    (x y t : ℝ) :
    ((t : ℂ) - (x + y * I))⁻¹ = π * (-(conjugatePoissonKernel y (x - t) : ℂ) +
      I * (upperHalfPlanePoissonKernel (x + y * I) t : ℂ)) := by
  rw [sub_add_eq_sub_sub, ← ofReal_sub, inv_ofReal_sub_ofReal_mul_I,
    conjugatePoissonKernel_def, upperHalfPlanePoissonKernel_add_mul_I_eq]
  push_cast
  rw [← neg_sub (t : ℂ) x, neg_sq]
  field_simp

/-- **The imaginary part of the Cauchy integral** for real data integrable against the
Poisson measure equals the integral against `Q_y` at any real height. This includes
`f ∈ Lᵖ` for `1 ≤ p ≤ ∞` by `integrable_upperHalfPlanePoissonMeasure_of_memLp`.
When the integrals are undefined, both sides vanish by convention. -/
theorem im_upperHalfPlaneSchwarzIntegralFunNormalized {f : ℝ → ℝ}
    (hf : Integrable f upperHalfPlanePoissonMeasure) (y x : ℝ) :
    (upperHalfPlaneSchwarzIntegralFunNormalized (fun t ↦ (f t : ℂ)) (x + y * I)).im =
      ∫ t, conjugatePoissonKernel y (x - t) * f t := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hg (t : ℝ) : (f t : ℂ) / ((t : ℂ) - (x + y * I)) =
      π * (-((conjugatePoissonKernel y (x - t) * f t : ℝ) : ℂ) +
        I * ((upperHalfPlanePoissonKernel (x + y * I) t * f t : ℝ) : ℂ)) := by
    rw [div_eq_mul_inv,
      inv_ofReal_sub_eq_pi_mul_neg_conjugatePoissonKernel_add_I_mul_upperHalfPlanePoissonKernel]
    push_cast
    ring
  rw [upperHalfPlaneSchwarzIntegralFunNormalized_def]
  by_cases hQ : Integrable fun t ↦ conjugatePoissonKernel y (x - t) * f t
  · have hP : Integrable fun t ↦ ((upperHalfPlanePoissonKernel (x + y * I) t * f t : ℝ) : ℂ) :=
      (integrable_upperHalfPlanePoissonKernel_smul hf (x + y * I)).ofReal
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
  have hsym : (fun ξ : ℝ ↦ -I * Real.sign ξ * cexp (-(2 * π * y * |ξ|))) =
      -I • fun ξ : ℝ ↦ ((Real.sign ξ * Real.exp (-(2 * π * y * |ξ|)) : ℝ) : ℂ) := by
    ext1 ξ
    simp [ofReal_exp, mul_assoc]
  rw [hsym, Real.fourierInv_const_smul, Pi.smul_apply, Real.fourierInv_eq_fourier_neg,
    fourier_sign_mul_exp_neg_mul_abs ha, smul_eq_mul, conjugatePoissonKernel_def]
  have cancel (z : ℂ) : -I * (z * I) = z := by linear_combination -z * I_sq
  rw [cancel, ← ofReal_neg]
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
  have hQ : MemLp (fun x ↦ (conjugatePoissonKernel y x : ℂ)) 2 :=
    memLp_conjugatePoissonKernel_ofReal (NNReal.coe_ne_zero.2 hy.ne') ENNReal.one_lt_two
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
    rw [hge]
    exact ((memLp_top_ofReal_sign volume).mul (r := 2)
      ((memLp_exp_neg_mul_abs ha 2 two_ne_zero).ofReal (K := ℂ))).const_mul (-I)
  have hinv : ⇑(𝓕⁻ (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun x ↦ (conjugatePoissonKernel y x : ℂ) := by
    filter_upwards [hg.coeFn_fourierInv_toLp hg₂] with x hx
    rw [hx]
    exact fourierInv_neg_I_mul_sign_mul_exp_eq_conjugatePoissonKernel (by exact_mod_cast hy) x
  refine ⟨hQ, ?_⟩
  have hL : hQ.toLp _ = 𝓕⁻ (hg₂.toLp g) := Lp.ext (hQ.coeFn_toLp.trans hinv.symm)
  rw [hL, FourierInvPair.fourier_fourierInv_eq]
  exact hg₂.coeFn_toLp

/-! ### Convolution identities extending the Poisson semigroup law -/

/-- **Convolution of a conjugate and a plain Poisson kernel**: `Q_y ∗ P_s = Q_{y + s}` at every
point, for `y, s > 0`, where `P_s = cauchyPDFReal 0 s` is the Poisson kernel of the upper
half-plane at height `s`. -/
theorem conjugatePoissonKernel_convolution_cauchyPDFReal {y s : ℝ≥0} (hy : 0 < y) (hs : 0 < s) :
    conjugatePoissonKernel y ⋆ cauchyPDFReal 0 s = conjugatePoissonKernel (y + s) := by
  obtain ⟨hQ, hQF⟩ := fourier_conjugatePoissonKernel hy
  -- `P_s` is the Poisson kernel of the point `i s`, so it lies in `L²`, and its `L²` Fourier
  -- transform is `e^{-2π s |ξ|}`.
  have hk : (fun x ↦ (cauchyPDFReal 0 s x : ℂ)) =
      fun x ↦ (upperHalfPlanePoissonKernel ((s : ℂ) * I) x : ℂ) := funext fun x ↦ by
    simpa using congrArg ((↑) : ℝ → ℂ)
      (upperHalfPlanePoissonKernel_add_mul_I_eq_cauchyPDFReal s.coe_nonneg 0 x).symm
  have hP : MemLp (fun x ↦ (cauchyPDFReal 0 s x : ℂ)) 2 :=
    hk ▸ Complex.memLp_upperHalfPlanePoissonKernel_ofReal_of_one_le _
  have hPF : ⇑(𝓕 (hP.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ ↦ (Real.exp (-(2 * π * s * |ξ|)) : ℂ) := by
    filter_upwards [(integrable_cauchyPDFReal 0).ofReal.coeFn_fourier_toLp hP] with ξ hξ
    rw [hξ, hk]
    exact fourier_upperHalfPlanePoissonKernel_mul_I (NNReal.coe_pos.2 hs) ξ
  funext x
  apply ofReal_injective
  rw [convolution_lsmul, ← integral_complex_ofReal, ← NNReal.coe_add,
    ← fourierInv_neg_I_mul_sign_mul_exp_eq_conjugatePoissonKernel (by positivity),
    Real.fourierInv_eq]
  simp_rw [smul_eq_mul, ofReal_mul]
  rw [MemLp.convolution_eq_integral_fourier_mul_fourier hQ hP x]
  refine integral_congr_ae ?_
  filter_upwards [hQF, hPF] with ξ h₁ h₂
  rw [h₁, h₂, Circle.smul_def, ofReal_exp, smul_eq_mul]
  have hexp : cexp (-(2 * π * y * |ξ|)) * cexp (-(2 * π * s * |ξ|)) =
      cexp (-(2 * π * (y + s) * |ξ|)) := by
    rw [← Complex.exp_add]
    ring_nf
  push_cast
  linear_combination (-I * Real.sign ξ * (𝐞 ⟪ξ, x⟫ : ℂ)) * hexp

/-- **Convolution of two conjugate Poisson kernels**: `Q_y ∗ Q_s = -P_{y + s}` at every point,
for `y, s > 0`, where `P_{y + s} = cauchyPDFReal 0 (y + s)` is the Poisson kernel of the upper
half-plane at height `y + s`. The sign is that of the Fourier multiplier `(-i sign ξ)²`, which
equals `-1` for `ξ ≠ 0`, hence almost everywhere. -/
theorem conjugatePoissonKernel_convolution_conjugatePoissonKernel {y s : ℝ≥0} (hy : 0 < y)
    (hs : 0 < s) :
    conjugatePoissonKernel y ⋆ conjugatePoissonKernel s = -cauchyPDFReal 0 (y + s) := by
  obtain ⟨hQy, hQyF⟩ := fourier_conjugatePoissonKernel hy
  obtain ⟨hQs, hQsF⟩ := fourier_conjugatePoissonKernel hs
  have hys : y + s ≠ 0 := (add_pos hy hs).ne'
  funext x
  apply ofReal_injective
  -- `P_{y + s}` is the inverse Fourier integral of `e^{-2π (y + s) |ξ|}`.
  have hP : (cauchyPDFReal 0 (y + s) x : ℂ) =
      𝓕⁻ (fun ξ : ℝ ↦ (Real.exp (-(2 * π * ↑(y + s) * |ξ|)) : ℂ)) x := by
    rw [Real.fourierInv_eq_fourier_neg,
      Probability.fourier_exp_neg_mul_abs_eq_cauchyPDFReal_zero_loc hys, ofReal_inj]
    simp [cauchyPDFReal_def]
  rw [convolution_lsmul, Pi.neg_apply, ofReal_neg, hP, Real.fourierInv_eq, ← integral_neg,
    ← integral_complex_ofReal]
  simp_rw [smul_eq_mul, ofReal_mul]
  rw [MemLp.convolution_eq_integral_fourier_mul_fourier hQy hQs x]
  refine integral_congr_ae ?_
  filter_upwards [hQyF, hQsF, compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with ξ h₁ h₂ h₀
  rw [h₁, h₂, Circle.smul_def, ofReal_exp, smul_eq_mul]
  have hsign : (Real.sign ξ : ℂ) ^ 2 = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero ξ h₀ with h | h <;> simp [h]
  have hexp : cexp (-(2 * π * y * |ξ|)) * cexp (-(2 * π * s * |ξ|)) =
      cexp (-(2 * π * (y + s) * |ξ|)) := by
    rw [← Complex.exp_add]
    ring_nf
  push_cast
  set A := cexp (-(2 * π * y * |ξ|))
  set B := cexp (-(2 * π * s * |ξ|))
  set e : ℂ := (𝐞 ⟪ξ, x⟫ : ℂ)
  linear_combination ((Real.sign ξ : ℂ) ^ 2 * A * B * e) * I_sq - (A * B * e) * hsign - e * hexp

end TauCeti
