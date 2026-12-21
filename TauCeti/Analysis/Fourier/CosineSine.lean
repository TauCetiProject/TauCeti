/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.HalfLine
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The Fourier cosine and sine transforms

For `f : ℝ → ℂ`, of which only the values on `(0, ∞)` matter, this file defines the Fourier cosine
and sine transforms

`fourierCos f ξ = 2 ∫₀^∞ cos (2πxξ) f x dx` and `fourierSin f ξ = 2 ∫₀^∞ sin (2πxξ) f x dx`.

With this normalization, for `f` integrable on `(0, ∞)`, they are the Fourier transform `𝓕` of the
even extension of `f` and `i` times the Fourier transform of its odd extension. Both are Bochner
integrals, hence `0` at every frequency where the integrand is not integrable.

## Main definitions

* `TauCeti.fourierCos`, `TauCeti.fourierSin`: the Fourier cosine and sine transforms.

## Main results

* `Function.Even.fourierCos_eq_fourier`, `Function.Odd.fourierSin_eq_fourier`: on an even (odd)
  integrable function of the real line, the cosine (sine) transform is the Fourier transform (`i`
  times the Fourier transform).
* `TauCeti.fourierCos_eq_fourier`, `TauCeti.fourierSin_eq_fourier`: for `f` integrable on `(0, ∞)`,
  the transforms are the Fourier transforms of `x ↦ f |x|` and of `x ↦ sign x * f |x|`, the latter
  times `i`.
* `TauCeti.norm_fourierCos_le`, `TauCeti.continuous_fourierCos`,
  `TauCeti.tendsto_fourierCos_cocompact` and their sine forms: for `f` integrable on `(0, ∞)` the
  transforms are bounded by `2 ∫₀^∞ ‖f‖`, continuous, and tend to `0` at infinity.
* `TauCeti.fourierCos_comp_mul_left`, `TauCeti.fourierSin_comp_mul_left`: dilations.
* `TauCeti.integrableOn_ofReal_cos_mul`, `TauCeti.integrableOn_ofReal_sin_mul`: for `f`
  integrable on `(0, ∞)` the integrands of the transforms are integrable there.
* `TauCeti.fourierCos_apply_zero`, `TauCeti.fourierCos_apply_neg` and their sine forms: the value at
  frequency `0` and the parity in the frequency.
* `TauCeti.fourierCos_zero`, `TauCeti.fourierCos_fun_zero`, `TauCeti.fourierCos_add`,
  `TauCeti.fourierCos_sub`, `TauCeti.fourierCos_neg`, `TauCeti.fourierCos_smul`,
  `TauCeti.fourierCos_const_mul` and their sine forms: linearity.
* `TauCeti.fourierCos_cosineConvolution`: **the cosine convolution theorem**, and
  `TauCeti.fourierCos_sineConvolution`, its form for a product of two sine transforms.
* `TauCeti.fourierCos_exp_neg`, `TauCeti.fourierSin_exp_neg`: the transforms of `e^{-2πax}` for
  complex `a` with `0 < re a`.

## References

* L. Debnath and D. Bhatta, *Integral Transforms and Their Applications*, (2.13.1)-(2.13.6),
  p. 98, Theorem 2.14.1, p. 101, Theorem 2.14.2, p. 101, and (2.14.10)-(2.14.11), p. 103. Their
  transforms carry the factor `(2 / π) ^ (1 / 2)` and the kernels `cos (k x)`, `sin (k x)`; the
  value of theirs at `k` is `(2π) ^ (-1 / 2)` times the value of ours at `k / (2π)`.

The definitions, their evaluations at frequency `0` and parity in the frequency, the dilation
lemmas, the bridge to the Fourier transform, the bounds, continuity and decay, and the cosine
convolution theorem are adapted from B. Braams, `lean-SFIT`
(<https://github.com/bjbraams/lean-SFIT>), files `SFIT/Fourier/Basic/CosineSine.lean` and
`SFIT/Fourier/CosineSine.lean`.
-/

public section

open MeasureTheory Set Filter Topology Complex
open scoped Real FourierTransform Convolution

namespace TauCeti

/-- The **Fourier cosine transform** `fourierCos f ξ = 2 ∫₀^∞ cos (2πxξ) f x dx`. It is `0` at
every `ξ` for which the integrand is not integrable on `(0, ∞)`. -/
noncomputable def fourierCos (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  2 * ∫ x in Ioi (0 : ℝ), (Real.cos (2 * π * x * ξ) : ℂ) * f x

/-- The **Fourier sine transform** `fourierSin f ξ = 2 ∫₀^∞ sin (2πxξ) f x dx`. It is `0` at
every `ξ` for which the integrand is not integrable on `(0, ∞)`. -/
noncomputable def fourierSin (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  2 * ∫ x in Ioi (0 : ℝ), (Real.sin (2 * π * x * ξ) : ℂ) * f x

variable {f g : ℝ → ℂ}

/-! ### Basic properties -/

/-- The defining integral of the Fourier cosine transform. -/
theorem fourierCos_def (f : ℝ → ℂ) (ξ : ℝ) :
    fourierCos f ξ = 2 * ∫ x in Ioi (0 : ℝ), (Real.cos (2 * π * x * ξ) : ℂ) * f x := by
  rw [fourierCos]

/-- The defining integral of the Fourier sine transform. -/
theorem fourierSin_def (f : ℝ → ℂ) (ξ : ℝ) :
    fourierSin f ξ = 2 * ∫ x in Ioi (0 : ℝ), (Real.sin (2 * π * x * ξ) : ℂ) * f x := by
  rw [fourierSin]

/-- At frequency `0` the cosine transform is twice the integral over `(0, ∞)`. -/
@[simp]
theorem fourierCos_apply_zero (f : ℝ → ℂ) : fourierCos f 0 = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  simp [fourierCos_def]

/-- The sine transform vanishes at frequency `0`. -/
@[simp]
theorem fourierSin_apply_zero (f : ℝ → ℂ) : fourierSin f 0 = 0 := by
  simp [fourierSin_def]

/-- The cosine transform is an even function of the frequency. -/
@[simp]
theorem fourierCos_apply_neg (f : ℝ → ℂ) (ξ : ℝ) : fourierCos f (-ξ) = fourierCos f ξ := by
  simp [fourierCos_def]

/-- The sine transform is an odd function of the frequency. -/
@[simp]
theorem fourierSin_apply_neg (f : ℝ → ℂ) (ξ : ℝ) : fourierSin f (-ξ) = -fourierSin f ξ := by
  simp [fourierSin_def, integral_neg]

/-- The cosine transform of the zero function vanishes. -/
@[simp]
theorem fourierCos_zero : fourierCos 0 = 0 := by
  ext ξ
  simp [fourierCos_def]

/-- The cosine transform of the zero function, written as `fun _ ↦ 0`, vanishes. -/
@[simp]
theorem fourierCos_fun_zero : fourierCos (fun _ ↦ 0) = 0 :=
  fourierCos_zero

/-- The sine transform of the zero function vanishes. -/
@[simp]
theorem fourierSin_zero : fourierSin 0 = 0 := by
  ext ξ
  simp [fourierSin_def]

/-- The sine transform of the zero function, written as `fun _ ↦ 0`, vanishes. -/
@[simp]
theorem fourierSin_fun_zero : fourierSin (fun _ ↦ 0) = 0 :=
  fourierSin_zero

/-- The cosine transform depends only on the values of the function almost everywhere on
`(0, ∞)`. -/
theorem fourierCos_congr_ae (h : f =ᵐ[volume.restrict (Ioi 0)] g) :
    fourierCos f = fourierCos g := by
  ext ξ
  rw [fourierCos_def, fourierCos_def]
  congr 1
  exact integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])

/-- The sine transform depends only on the values of the function almost everywhere on
`(0, ∞)`. -/
theorem fourierSin_congr_ae (h : f =ᵐ[volume.restrict (Ioi 0)] g) :
    fourierSin f = fourierSin g := by
  ext ξ
  rw [fourierSin_def, fourierSin_def]
  congr 1
  exact integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])

/-- The cosine transform of a dilation: `fourierCos (f (c ·)) ξ = c⁻¹ fourierCos f (ξ / c)`. -/
theorem fourierCos_comp_mul_left {c : ℝ} (hc : 0 < c) (f : ℝ → ℂ) (ξ : ℝ) :
    fourierCos (fun x ↦ f (c * x)) ξ = (c : ℂ)⁻¹ * fourierCos f (ξ / c) := by
  have h := integral_comp_mul_left_Ioi
    (fun x ↦ (Real.cos (2 * π * x * (ξ / c)) : ℂ) * f x) 0 hc
  have hphase (x : ℝ) : 2 * π * (c * x) * (ξ / c) = 2 * π * x * ξ := by
    field_simp
  simp only [hphase, mul_zero, real_smul, ofReal_inv] at h
  rw [fourierCos_def, fourierCos_def, h, mul_left_comm]

/-- The sine transform of a dilation: `fourierSin (f (c ·)) ξ = c⁻¹ fourierSin f (ξ / c)`. -/
theorem fourierSin_comp_mul_left {c : ℝ} (hc : 0 < c) (f : ℝ → ℂ) (ξ : ℝ) :
    fourierSin (fun x ↦ f (c * x)) ξ = (c : ℂ)⁻¹ * fourierSin f (ξ / c) := by
  have h := integral_comp_mul_left_Ioi
    (fun x ↦ (Real.sin (2 * π * x * (ξ / c)) : ℂ) * f x) 0 hc
  have hphase (x : ℝ) : 2 * π * (c * x) * (ξ / c) = 2 * π * x * ξ := by
    field_simp
  simp only [hphase, mul_zero, real_smul, ofReal_inv] at h
  rw [fourierSin_def, fourierSin_def, h, mul_left_comm]

/-! ### Linearity -/

/-- The integrand of the cosine transform at `ξ` is integrable on `(0, ∞)` when `f` is. -/
theorem integrableOn_ofReal_cos_mul (hf : IntegrableOn f (Ioi 0)) (ξ : ℝ) :
    IntegrableOn (fun x ↦ (Real.cos (2 * π * x * ξ) : ℂ) * f x) (Ioi 0) :=
  Integrable.bdd_mul (c := 1) hf (by fun_prop) (.of_forall fun x ↦ by
    rw [norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _)

/-- The integrand of the sine transform at `ξ` is integrable on `(0, ∞)` when `f` is. -/
theorem integrableOn_ofReal_sin_mul (hf : IntegrableOn f (Ioi 0)) (ξ : ℝ) :
    IntegrableOn (fun x ↦ (Real.sin (2 * π * x * ξ) : ℂ) * f x) (Ioi 0) :=
  Integrable.bdd_mul (c := 1) hf (by fun_prop) (.of_forall fun x ↦ by
    rw [norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _)

/-- The cosine transform is additive on functions integrable on `(0, ∞)`. -/
theorem fourierCos_add (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) (ξ : ℝ) :
    fourierCos (f + g) ξ = fourierCos f ξ + fourierCos g ξ := by
  rw [fourierCos_def, fourierCos_def, fourierCos_def, ← mul_add,
    ← integral_add (integrableOn_ofReal_cos_mul hf ξ) (integrableOn_ofReal_cos_mul hg ξ)]
  simp only [Pi.add_apply, mul_add]

/-- The sine transform is additive on functions integrable on `(0, ∞)`. -/
theorem fourierSin_add (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) (ξ : ℝ) :
    fourierSin (f + g) ξ = fourierSin f ξ + fourierSin g ξ := by
  rw [fourierSin_def, fourierSin_def, fourierSin_def, ← mul_add,
    ← integral_add (integrableOn_ofReal_sin_mul hf ξ) (integrableOn_ofReal_sin_mul hg ξ)]
  simp only [Pi.add_apply, mul_add]

/-- The cosine transform of `-f` is `-fourierCos f`. -/
@[simp]
theorem fourierCos_neg (f : ℝ → ℂ) : fourierCos (-f) = -fourierCos f := by
  ext ξ
  simp only [fourierCos_def, Pi.neg_apply, mul_neg, integral_neg]

/-- The sine transform of `-f` is `-fourierSin f`. -/
@[simp]
theorem fourierSin_neg (f : ℝ → ℂ) : fourierSin (-f) = -fourierSin f := by
  ext ξ
  simp only [fourierSin_def, Pi.neg_apply, mul_neg, integral_neg]

/-- The cosine transform is subtractive on functions integrable on `(0, ∞)`. -/
theorem fourierCos_sub (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) (ξ : ℝ) :
    fourierCos (f - g) ξ = fourierCos f ξ - fourierCos g ξ := by
  rw [sub_eq_add_neg, fourierCos_add hf hg.neg, fourierCos_neg, Pi.neg_apply, sub_eq_add_neg]

/-- The sine transform is subtractive on functions integrable on `(0, ∞)`. -/
theorem fourierSin_sub (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) (ξ : ℝ) :
    fourierSin (f - g) ξ = fourierSin f ξ - fourierSin g ξ := by
  rw [sub_eq_add_neg, fourierSin_add hf hg.neg, fourierSin_neg, Pi.neg_apply, sub_eq_add_neg]

/-- The cosine transform commutes with scalar multiplication. -/
@[simp]
theorem fourierCos_smul (c : ℂ) (f : ℝ → ℂ) : fourierCos (c • f) = c • fourierCos f := by
  ext ξ
  simp only [fourierCos_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

/-- The cosine transform commutes with multiplication by a constant, written as a
pointwise product. -/
@[simp]
theorem fourierCos_const_mul (c : ℂ) (f : ℝ → ℂ) (ξ : ℝ) :
    fourierCos (fun x ↦ c * f x) ξ = c * fourierCos f ξ := by
  simp only [fourierCos_def, mul_left_comm _ c, integral_const_mul]

/-- The sine transform commutes with scalar multiplication. -/
@[simp]
theorem fourierSin_smul (c : ℂ) (f : ℝ → ℂ) : fourierSin (c • f) = c • fourierSin f := by
  ext ξ
  simp only [fourierSin_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

/-- The sine transform commutes with multiplication by a constant, written as a
pointwise product. -/
@[simp]
theorem fourierSin_const_mul (c : ℂ) (f : ℝ → ℂ) (ξ : ℝ) :
    fourierSin (fun x ↦ c * f x) ξ = c * fourierSin f ξ := by
  simp only [fourierSin_def, mul_left_comm _ c, integral_const_mul]

end TauCeti

open TauCeti in
/-- The cosine transform of an even integrable function on the real line is its Fourier
transform. -/
theorem Function.Even.fourierCos_eq_fourier {F : ℝ → ℂ} (h : F.Even) (hF : Integrable F) (ξ : ℝ) :
    fourierCos F ξ = 𝓕 F ξ := by
  rw [hF.fourier_eq_setIntegral_Ioi, fourierCos_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [h x]
  rw [← mul_assoc, ofReal_cos, two_cos, ← add_mul, add_comm]

open TauCeti in
/-- The sine transform of an odd integrable function on the real line is `i` times its Fourier
transform. -/
theorem Function.Odd.fourierSin_eq_fourier {F : ℝ → ℂ} (h : F.Odd) (hF : Integrable F) (ξ : ℝ) :
    fourierSin F ξ = I * 𝓕 F ξ := by
  rw [hF.fourier_eq_setIntegral_Ioi, fourierSin_def, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [h x]
  rw [← mul_assoc, ofReal_sin, two_sin]
  ring

namespace TauCeti

/-- The odd extension of a function integrable on `(0, ∞)` is integrable on `ℝ`. -/
private theorem integrable_sign_mul_comp_abs (hf : IntegrableOn f (Ioi 0)) :
    Integrable fun x : ℝ ↦ (Real.sign x : ℂ) * f |x| := by
  simpa only [real_smul] using hf.integrable_sign_smul_comp_abs

/-- The cosine transform of a function integrable on `(0, ∞)` is the Fourier transform of its even
extension. -/
theorem fourierCos_eq_fourier (hf : IntegrableOn f (Ioi 0)) (ξ : ℝ) :
    fourierCos f ξ = 𝓕 (fun x : ℝ ↦ f |x|) ξ := by
  have heven : Function.Even fun x : ℝ ↦ f |x| := fun x ↦ by simp only [abs_neg]
  rw [← heven.fourierCos_eq_fourier (MeasureTheory.integrable_comp_abs hf)]
  refine congrFun (fourierCos_congr_ae ?_) ξ
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [abs_of_pos hx]

/-- The sine transform of a function integrable on `(0, ∞)` is `i` times the Fourier transform of
its odd extension. -/
theorem fourierSin_eq_fourier (hf : IntegrableOn f (Ioi 0)) (ξ : ℝ) :
    fourierSin f ξ = I * 𝓕 (fun x : ℝ ↦ (Real.sign x : ℂ) * f |x|) ξ := by
  have hodd : Function.Odd fun x : ℝ ↦ (Real.sign x : ℂ) * f |x| := by
    simpa only [real_smul] using odd_sign_smul_comp_abs f
  rw [← hodd.fourierSin_eq_fourier (integrable_sign_mul_comp_abs hf)]
  refine congrFun (fourierSin_congr_ae ?_) ξ
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [abs_of_pos hx, Real.sign_of_pos hx, ofReal_one, one_mul]

/-! ### Bounds, continuity and decay -/

/-- The common bound: twice the integral over `(0, ∞)` of a kernel of modulus at most `1` times
`f`. -/
private theorem norm_two_mul_setIntegral_le (hf : IntegrableOn f (Ioi 0)) {k : ℝ → ℝ}
    (hk : ∀ x, |k x| ≤ 1) :
    ‖2 * ∫ x in Ioi (0 : ℝ), (k x : ℂ) * f x‖ ≤ 2 * ∫ x in Ioi (0 : ℝ), ‖f x‖ := by
  rw [norm_mul, norm_ofNat]
  gcongr
  refine norm_integral_le_of_norm_le hf.norm (.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hk x)

/-- The cosine transform is bounded by twice the `L¹` norm on `(0, ∞)`. -/
theorem norm_fourierCos_le (hf : IntegrableOn f (Ioi 0)) (ξ : ℝ) :
    ‖fourierCos f ξ‖ ≤ 2 * ∫ x in Ioi (0 : ℝ), ‖f x‖ :=
  fourierCos_def f ξ ▸ norm_two_mul_setIntegral_le hf fun _ ↦ Real.abs_cos_le_one _

/-- The sine transform is bounded by twice the `L¹` norm on `(0, ∞)`. -/
theorem norm_fourierSin_le (hf : IntegrableOn f (Ioi 0)) (ξ : ℝ) :
    ‖fourierSin f ξ‖ ≤ 2 * ∫ x in Ioi (0 : ℝ), ‖f x‖ :=
  fourierSin_def f ξ ▸ norm_two_mul_setIntegral_le hf fun _ ↦ Real.abs_sin_le_one _

/-- The cosine transform of a function integrable on `(0, ∞)` is continuous. -/
theorem continuous_fourierCos (hf : IntegrableOn f (Ioi 0)) : Continuous (fourierCos f) := by
  rw [funext (fourierCos_eq_fourier hf)]
  exact (MeasureTheory.integrable_comp_abs hf).continuous_fourier

/-- The sine transform of a function integrable on `(0, ∞)` is continuous. -/
theorem continuous_fourierSin (hf : IntegrableOn f (Ioi 0)) : Continuous (fourierSin f) := by
  rw [funext (fourierSin_eq_fourier hf)]
  exact continuous_const.mul (integrable_sign_mul_comp_abs hf).continuous_fourier

/-- **The Riemann-Lebesgue lemma for the cosine transform**: the cosine transform of a function
integrable on `(0, ∞)` tends to `0` at infinity. -/
theorem tendsto_fourierCos_cocompact (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fourierCos f) (cocompact ℝ) (𝓝 0) := by
  rw [funext (fourierCos_eq_fourier hf)]
  exact Real.zero_at_infty_fourier _

/-- **The Riemann-Lebesgue lemma for the sine transform**: the sine transform of a function
integrable on `(0, ∞)` tends to `0` at infinity. -/
theorem tendsto_fourierSin_cocompact (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fourierSin f) (cocompact ℝ) (𝓝 0) := by
  rw [funext (fourierSin_eq_fourier hf)]
  simpa only [mul_zero] using (Real.zero_at_infty_fourier _).const_mul I

/-! ### Convolution -/

/-- If `h` agrees almost everywhere on `(0, ∞)` with the folded convolution integral
`∫₀^∞ (F y G(x - y) + F (-y) G(x + y)) dy` of two integrable functions whose convolution is even,
then its cosine transform is the product of their Fourier transforms. -/
private theorem fourierCos_eq_fourier_mul_fourier {F G h : ℝ → ℂ} (hF : Integrable F)
    (hG : Integrable G) (heven : Function.Even (F ⋆[ContinuousLinearMap.mul ℂ ℂ] G))
    (hh : ∀ x > 0, h x = ∫ y in Ioi (0 : ℝ), (F y * G (x - y) + F (-y) * G (x + y))) (ξ : ℝ) :
    fourierCos h ξ = 𝓕 F ξ * 𝓕 G ξ := by
  rw [← Real.fourier_mul_convolution_eq hF hG,
    ← heven.fourierCos_eq_fourier (hF.integrable_convolution _ hG)]
  refine congrFun (fourierCos_congr_ae ?_) ξ
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (hF.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hG)] with x hx hconv
  rw [hh x hx, convolution_def, integral_eq_setIntegral_Ioi_add_comp_neg hconv.integrable]
  simp only [ContinuousLinearMap.mul_apply', sub_neg_eq_add]

/-- **The cosine convolution theorem**: for `f`, `g` integrable on `(0, ∞)`, the cosine transform
of `x ↦ ∫₀^∞ f y (g (x + y) + g |x - y|) dy` is the product of the cosine transforms of `f` and
`g`. -/
theorem fourierCos_cosineConvolution (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (ξ : ℝ) :
    fourierCos (fun x ↦ ∫ y in Ioi (0 : ℝ), f y * (g (x + y) + g |x - y|)) ξ =
      fourierCos f ξ * fourierCos g ξ := by
  rw [fourierCos_eq_fourier hf, fourierCos_eq_fourier hg]
  refine fourierCos_eq_fourier_mul_fourier (MeasureTheory.integrable_comp_abs hf)
    (MeasureTheory.integrable_comp_abs hg) (fun x ↦ ?_) (fun x hx ↦ ?_) ξ
  · exact convolution_neg_of_neg_eq _ (.of_forall fun x ↦ by simp only [abs_neg])
      (.of_forall fun x ↦ by simp only [abs_neg])
  · refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    simp only [abs_neg, abs_of_pos hy, abs_of_pos (add_pos hx hy)]
    ring

/-- **The sine-sine convolution theorem**: for `f`, `g` integrable on `(0, ∞)`, the cosine
transform of `x ↦ ∫₀^∞ f y (g (x + y) + sign (y - x) g |x - y|) dy` is the product of the sine
transforms of `f` and `g`. -/
theorem fourierCos_sineConvolution (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (ξ : ℝ) :
    fourierCos (fun x ↦ ∫ y in Ioi (0 : ℝ),
        f y * (g (x + y) + (Real.sign (y - x) : ℂ) * g |x - y|)) ξ =
      fourierSin f ξ * fourierSin g ξ := by
  have hf' := integrable_sign_mul_comp_abs hf
  have hprod : fourierSin f ξ * fourierSin g ξ =
      𝓕 (-fun x : ℝ ↦ (Real.sign x : ℂ) * f |x|) ξ *
        𝓕 (fun x : ℝ ↦ (Real.sign x : ℂ) * g |x|) ξ := by
    rw [fourierSin_eq_fourier hf, fourierSin_eq_fourier hg, Real.fourier_neg, Pi.neg_apply,
      mul_mul_mul_comm, I_mul_I, neg_one_mul, neg_mul]
  rw [hprod]
  refine fourierCos_eq_fourier_mul_fourier hf'.neg (integrable_sign_mul_comp_abs hg)
    (fun x ↦ ?_) (fun x hx ↦ ?_) ξ
  · rw [convolution_def, convolution_def, ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hx : -x - -y = -(x - y) := by ring
    simp only [ContinuousLinearMap.mul_apply', Pi.neg_apply, hx, Real.sign_neg, abs_neg,
      ofReal_neg, neg_mul, mul_neg, neg_neg]
  · refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hxy : y - x = -(x - y) := by ring
    simp only [Pi.neg_apply, hxy, Real.sign_neg, abs_neg, abs_of_pos hy, abs_of_pos (add_pos hx hy),
      Real.sign_of_pos hy, Real.sign_of_pos (add_pos hx hy), ofReal_neg, ofReal_one]
    ring

/-! ### Exponentials -/

/-- `∫₀^∞ e^{±2πixξ} e^{-2πax} dx = 1 / (2π(a ∓ iξ))` for `0 < re a`, with the integrability of
the integrand; the sign is carried by `ξ`. -/
private theorem integral_exp_mul_I_mul_exp_neg {a : ℂ} (ha : 0 < a.re) (ξ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ exp ((2 * π * x * ξ : ℝ) * I) * exp (-(2 * π * a * x))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), exp ((2 * π * x * ξ : ℝ) * I) * exp (-(2 * π * a * x)) =
        (2 * π * (a - ξ * I))⁻¹ := by
  have hre : (-(2 * π * (a - ξ * I))).re < 0 := by
    have : 0 < 2 * π * a.re := by positivity
    simpa [mul_assoc] using this
  have heq (x : ℝ) : exp ((2 * π * x * ξ : ℝ) * I) * exp (-(2 * π * a * x)) =
      exp (-(2 * π * (a - ξ * I)) * x) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  simp only [heq]
  refine ⟨integrableOn_exp_mul_complex_Ioi hre 0, ?_⟩
  rw [integral_exp_mul_complex_Ioi hre, ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq, one_div]

/-- For `0 < re a` and real `ξ`, the factorization `a² + ξ² = (a - iξ) (a + iξ)`, in which neither
factor vanishes. -/
private theorem sq_add_ofReal_sq_factor {a : ℂ} (ha : 0 < a.re) (ξ : ℝ) :
    a - ξ * I ≠ 0 ∧ a + ξ * I ≠ 0 ∧ a ^ 2 + (ξ : ℂ) ^ 2 = (a - ξ * I) * (a + ξ * I) := by
  refine ⟨fun h ↦ ha.ne' ?_, fun h ↦ ha.ne' ?_, ?_⟩
  · simpa using congrArg re h
  · simpa using congrArg re h
  · linear_combination (ξ : ℂ) ^ 2 * I_sq

/-- The cosine transform of `e^{-2πax}` is `a / (π (a² + ξ²))`, for complex `a` with `0 < re a`. -/
theorem fourierCos_exp_neg {a : ℂ} (ha : 0 < a.re) (ξ : ℝ) :
    fourierCos (fun x : ℝ ↦ exp (-(2 * π * a * x))) ξ = a / (π * (a ^ 2 + ξ ^ 2)) := by
  obtain ⟨hi₁, h₁⟩ := integral_exp_mul_I_mul_exp_neg ha ξ
  obtain ⟨hi₂, h₂⟩ := integral_exp_mul_I_mul_exp_neg ha (-ξ)
  rw [ofReal_neg, neg_mul, sub_neg_eq_add] at h₂
  obtain ⟨hne₁, hne₂, hfac⟩ := sq_add_ofReal_sq_factor ha ξ
  rw [fourierCos_def, ← integral_const_mul]
  calc _ = ∫ x in Ioi (0 : ℝ), (exp ((2 * π * x * ξ : ℝ) * I) * exp (-(2 * π * a * x)) +
        exp ((2 * π * x * (-ξ) : ℝ) * I) * exp (-(2 * π * a * x))) := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [mul_neg, ofReal_neg]
        rw [← mul_assoc, ofReal_cos, two_cos, add_mul]
    _ = a / (π * (a ^ 2 + ξ ^ 2)) := by
        rw [integral_add hi₁ hi₂, h₁, h₂, hfac]
        field_simp
        ring

/-- The sine transform of `e^{-2πax}` is `ξ / (π (a² + ξ²))`, for complex `a` with `0 < re a`. -/
theorem fourierSin_exp_neg {a : ℂ} (ha : 0 < a.re) (ξ : ℝ) :
    fourierSin (fun x : ℝ ↦ exp (-(2 * π * a * x))) ξ = ξ / (π * (a ^ 2 + ξ ^ 2)) := by
  obtain ⟨hi₁, h₁⟩ := integral_exp_mul_I_mul_exp_neg ha ξ
  obtain ⟨hi₂, h₂⟩ := integral_exp_mul_I_mul_exp_neg ha (-ξ)
  rw [ofReal_neg, neg_mul, sub_neg_eq_add] at h₂
  obtain ⟨hne₁, hne₂, hfac⟩ := sq_add_ofReal_sq_factor ha ξ
  rw [fourierSin_def, ← integral_const_mul]
  calc _ = ∫ x in Ioi (0 : ℝ), (exp ((2 * π * x * (-ξ) : ℝ) * I) * exp (-(2 * π * a * x)) -
        exp ((2 * π * x * ξ : ℝ) * I) * exp (-(2 * π * a * x))) * I := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [mul_neg, ofReal_neg]
        rw [← mul_assoc, ofReal_sin, two_sin]
        ring
    _ = ξ / (π * (a ^ 2 + ξ ^ 2)) := by
        rw [integral_mul_const, integral_sub hi₂ hi₁, h₁, h₂, hfac]
        field_simp
        linear_combination -2 * (ξ : ℂ) * I_sq

end TauCeti
