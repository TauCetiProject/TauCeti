/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Probability.Determinantal.KernelMatrix
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Bochner.CharFun.PosDef
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.SpecialFunctions.Integrals.SincSq
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The sine kernel

The **sine kernel** is `K(x, y) = sin (π (x - y)) / (π (x - y))`, with the value `1` on the
diagonal, that is `K(x, y) = sinc (π (x - y))` for Mathlib's `Real.sinc`. It is the correlation
kernel, relative to Lebesgue measure on `ℝ`, of the sine process: the limit of the eigenvalues of
unitary-invariant random matrices in the bulk of the spectrum, scaled to unit mean spacing
(Anderson–Guionnet–Zeitouni, §3.1 and Theorem 3.1.1).

This file proves the basic properties of the kernel that this use relies on.

* Its diagonal is `1`, so the scaled process has unit density, and `∫_a^b K(x, x) dx = b - a`.
  Each row has unit `L²` norm: `∫ K(x, y)² dy = 1`.
* It is symmetric, translation invariant and continuous, with `|K| ≤ 1`, and it vanishes exactly
  at the pairs whose difference is a nonzero integer.
* It is the Fourier transform of the normalized indicator of `[-π, π]`:
  `K(x, y) = (2π)⁻¹ ∫_{-π}^{π} e^{i(x - y)t} dt`, the characteristic function of the restriction
  of Lebesgue measure to `(-π, π]`, divided by `2π`. Hence every finite matrix `[K(xᵢ, xⱼ)]` is
  positive semidefinite.
* Its quadratic form is that of the Fourier projection onto the band `|ξ| ≤ 1/2`: for integrable
  `f`, `∫∫ conj (f x) K(x, y) f y dy dx = ∫_{-1/2}^{1/2} |𝓕 f ξ|² dξ`. With Plancherel's theorem
  this lies between `0` and `∫ |f|²` when `f` is also square integrable, so the integral operator
  of `K` is a positive contraction on `L¹ ∩ L²`.
* Its pair correlation function is `1 - K(x, y)²`, which tends to `0` as `y → x`: the points of
  the sine process repel each other.

## Main definitions

* `TauCeti.sineKernel`: the sine kernel `sinc (π (x - y))`.

## Main results

* `TauCeti.sineKernel_self`, `TauCeti.sineKernel_of_ne`: the diagonal value and the explicit
  formula off the diagonal.
* `TauCeti.sineKernel_eq_zero_iff`: the zeros of the sine kernel.
* `TauCeti.integral_sineKernel_sq`: `∫ K(x, y)² dy = 1`.
* `TauCeti.ofReal_sineKernel_eq_integral`, `TauCeti.ofReal_sineKernel_eq_charFun`: the Fourier
  representation.
* `TauCeti.posSemidef_sineKernel`: the finite kernel matrices are positive semidefinite.
* `TauCeti.integral_sineKernel_mul`: the integral operator of the sine kernel is the Fourier
  projection onto the band `|ξ| ≤ 1/2`.
* `TauCeti.integral_conj_mul_integral_sineKernel_mul`: the quadratic form in Fourier terms, with
  the bounds `TauCeti.integral_conj_mul_integral_sineKernel_mul_nonneg` and
  `TauCeti.integral_conj_mul_integral_sineKernel_mul_le`.
* `TauCeti.pairCorrelation_sineKernel`, `TauCeti.tendsto_pairCorrelation_sineKernel`: the pair
  correlation function and its vanishing on the diagonal.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.1 (the sine kernel, (3.1.3)) and §4.2 (determinantal
  point processes).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ComplexOrder ComplexConjugate FourierTransform

namespace TauCeti

/-- The **sine kernel** `K(x, y) = sin (π (x - y)) / (π (x - y))`, equal to `1` on the diagonal;
in terms of Mathlib's `Real.sinc`, `K(x, y) = sinc (π (x - y))`. -/
def sineKernel (x y : ℝ) : ℝ :=
  Real.sinc (Real.pi * (x - y))

/-- Defining formula for `TauCeti.sineKernel`. -/
theorem sineKernel_def (x y : ℝ) : sineKernel x y = Real.sinc (Real.pi * (x - y)) :=
  (rfl)

/-- The diagonal of the sine kernel is `1`. -/
@[simp]
theorem sineKernel_self (x : ℝ) : sineKernel x x = 1 := by
  simp [sineKernel_def]

/-- Off the diagonal, `K(x, y) = sin (π (x - y)) / (π (x - y))`. -/
theorem sineKernel_of_ne {x y : ℝ} (h : x ≠ y) :
    sineKernel x y = Real.sin (Real.pi * (x - y)) / (Real.pi * (x - y)) :=
  Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.2 h))

/-- The sine kernel is symmetric. -/
theorem sineKernel_comm (x y : ℝ) : sineKernel x y = sineKernel y x := by
  rw [sineKernel_def, sineKernel_def, ← Real.sinc_neg, ← mul_neg, neg_sub]

/-- The sine kernel depends only on the difference of its arguments. -/
theorem sineKernel_eq_sineKernel_sub_zero (x y : ℝ) : sineKernel x y = sineKernel (x - y) 0 := by
  simp [sineKernel_def]

/-- The sine kernel is bounded by `1`. -/
theorem abs_sineKernel_le_one (x y : ℝ) : |sineKernel x y| ≤ 1 :=
  Real.abs_sinc_le_one _

/-- The sine kernel is jointly continuous. -/
theorem continuous_sineKernel : Continuous (Function.uncurry sineKernel) :=
  Real.continuous_sinc.comp (continuous_const.mul (continuous_fst.sub continuous_snd))

/-- **The zeros of the sine kernel**: `K(x, y) = 0` exactly when `x - y` is a nonzero integer. -/
theorem sineKernel_eq_zero_iff {x y : ℝ} : sineKernel x y = 0 ↔ ∃ k : ℤ, k ≠ 0 ∧ x - y = k := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk, h⟩ ↦ by rw [sineKernel_def, h, Real.sinc_pi_mul_intCast hk]⟩
  have hxy : x ≠ y := by
    rintro rfl
    simp at h
  rw [sineKernel_of_ne hxy, div_eq_zero_iff,
    or_iff_left (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.2 hxy)), Real.sin_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hk' : x - y = k := mul_left_cancel₀ Real.pi_ne_zero (by rw [← hk, mul_comm])
  exact ⟨k, fun h0 ↦ sub_ne_zero.2 hxy (by rw [hk', h0, Int.cast_zero]), hk'⟩

/-- The diagonal of the sine kernel integrates to the length of the interval:
`∫_a^b K(x, x) dx = b - a`. So the sine process has unit density. -/
theorem integral_sineKernel_self (a b : ℝ) : ∫ x in a..b, sineKernel x x = b - a := by
  simp

/-- **Each row of the sine kernel is a unit vector of `L²(ℝ)`**: `∫ K(x, y)² dy = 1 = K(x, x)`. -/
theorem integral_sineKernel_sq (x : ℝ) : ∫ y, sineKernel x y ^ 2 = 1 := by
  simp_rw [sineKernel_def]
  rw [integral_sub_left_eq_self (fun u ↦ Real.sinc (Real.pi * u) ^ 2) volume x,
    Measure.integral_comp_mul_left (fun u ↦ Real.sinc u ^ 2), integral_sinc_sq, abs_inv,
    abs_of_pos Real.pi_pos, smul_eq_mul, inv_mul_cancel₀ Real.pi_ne_zero]

/-! ### The Fourier representation -/

/-- **The sine kernel as a Fourier integral**: `K(x, y) = (2π)⁻¹ ∫_{-π}^{π} e^{i(x - y)t} dt`, the
Fourier transform of the indicator of the frequency band `[-π, π]`, divided by `2π`. -/
theorem ofReal_sineKernel_eq_integral (x y : ℝ) :
    (sineKernel x y : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t in -Real.pi..Real.pi, exp ((x - y : ℝ) * t * I) := by
  rcases eq_or_ne x y with rfl | h
  · have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [sineKernel_self, ofReal_one, sub_self, ofReal_zero, zero_mul, exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, real_smul, ofReal_add, mul_one]
    field_simp
    ring
  have hu : x - y ≠ 0 := sub_ne_zero.2 h
  have hc := intervalIntegral.integral_comp_mul_left (fun s : ℝ ↦ exp (s * I)) hu
    (a := -Real.pi) (b := Real.pi)
  simp only [mul_neg, ofReal_mul] at hc
  rw [hc, integral_exp_mul_I_eq_sinc, sineKernel_def, mul_comm Real.pi]
  have hu' : (x : ℂ) - y ≠ 0 := by exact_mod_cast hu
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [real_smul, ofReal_inv]
  push_cast
  field_simp

/-- **The sine kernel as a characteristic function**: `K(x, y)` is `(2π)⁻¹` times the
characteristic function at `x - y` of Lebesgue measure restricted to `(-π, π]`. -/
theorem ofReal_sineKernel_eq_charFun (x y : ℝ) :
    (sineKernel x y : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * charFun (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) (x - y) := by
  rw [ofReal_sineKernel_eq_integral, charFun_apply_real,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

/-- **Positive semidefiniteness of the sine kernel**: the kernel `K`, read as a matrix indexed
by `ℝ`, is positive semidefinite, so for every family of points `xᵢ` the matrix `[K(xᵢ, xⱼ)]` is
positive semidefinite (`Matrix.PosSemidef.submatrix`). -/
theorem posSemidef_sineKernel : Matrix.PosSemidef fun x y : ℝ ↦ (sineKernel x y : ℂ) := by
  have heq : (fun x y : ℝ ↦ (sineKernel x y : ℂ)) = (2 * Real.pi : ℂ)⁻¹ •
      fun x y : ℝ ↦ charFun (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) (x - y) := by
    funext x y
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ofReal_sineKernel_eq_charFun]
  rw [heq]
  refine posSemidef_charFun.smul ?_
  have : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  exact_mod_cast this

/-! ### The sine kernel as a Fourier projection -/

/-- The sine kernel in the normalization of Mathlib's Fourier transform `𝓕`:
`K(x, y) = ∫_{-1/2}^{1/2} e^{2πixξ} e^{-2πiyξ} dξ`. -/
theorem ofReal_sineKernel_eq_setIntegral_exp_mul_exp (x y : ℝ) :
    (sineKernel x y : ℂ) = ∫ ξ in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2),
      exp ((2 * Real.pi * x * ξ : ℝ) * I) * exp ((-2 * Real.pi * y * ξ : ℝ) * I) := by
  have h2π : 2 * Real.pi ≠ 0 := by positivity
  have hc := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ exp ((x - y : ℝ) * t * I)) h2π (a := -(1 / 2)) (b := 1 / 2)
  have hlo : 2 * Real.pi * -(1 / 2) = -Real.pi := by ring
  have hhi : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  rw [hlo, hhi] at hc
  rw [ofReal_sineKernel_eq_integral, ← intervalIntegral.integral_of_le (by norm_num)]
  have hfe (ξ : ℝ) : exp ((x - y : ℝ) * (2 * Real.pi * ξ : ℝ) * I) =
      exp ((2 * Real.pi * x * ξ : ℝ) * I) * exp ((-2 * Real.pi * y * ξ : ℝ) * I) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hfe] at hc
  rw [hc, real_smul]
  push_cast
  ring

/-- **The sine kernel is the Fourier projection onto the band `|ξ| ≤ 1/2`**: for integrable `f`,
`∫ K(x, y) f y dy = ∫_{-1/2}^{1/2} e^{2πixξ} 𝓕 f ξ dξ`, where `𝓕 f ξ = ∫ e^{-2πiyξ} f y dy` is
Mathlib's Fourier transform. That is, the integral operator of `K` multiplies the Fourier transform
by the indicator of `[-1/2, 1/2]` and inverts it. -/
theorem integral_sineKernel_mul {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    ∫ y, (sineKernel x y : ℂ) * f y =
      ∫ ξ in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), exp ((2 * Real.pi * x * ξ : ℝ) * I) * 𝓕 f ξ := by
  set B := Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)
  have hint : Integrable (Function.uncurry fun (y ξ : ℝ) ↦
      exp ((2 * Real.pi * x * ξ : ℝ) * I) * (exp ((-2 * Real.pi * y * ξ : ℝ) * I) * f y))
      (volume.prod (volume.restrict B)) := by
    refine (hf.norm.comp_fst _).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · refine (Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable.comp_fst)
    · simp only [Function.uncurry, norm_mul, norm_exp_ofReal_mul_I, one_mul, le_refl]
  have hK (y : ℝ) : (sineKernel x y : ℂ) * f y = ∫ ξ in B,
      exp ((2 * Real.pi * x * ξ : ℝ) * I) * (exp ((-2 * Real.pi * y * ξ : ℝ) * I) * f y) := by
    rw [ofReal_sineKernel_eq_setIntegral_exp_mul_exp, ← integral_mul_const]
    exact congrArg _ (funext fun ξ ↦ mul_assoc _ _ _)
  simp_rw [hK]
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
  rw [integral_const_mul, Real.fourier_real_eq_integral_exp_smul]
  simp_rw [smul_eq_mul]

/-- **The quadratic form of the sine kernel** in Fourier terms: for integrable `f`,
`∫∫ conj (f x) K(x, y) f y dy dx = ∫_{-1/2}^{1/2} |𝓕 f ξ|² dξ`, where
`𝓕 f ξ = ∫ e^{-2πixξ} f x dx` is Mathlib's Fourier transform. This is the quadratic form of the
Fourier projection onto the frequencies `|ξ| ≤ 1/2`, that is `|t| ≤ π` for `t = 2πξ`. -/
theorem integral_conj_mul_integral_sineKernel_mul {f : ℝ → ℂ} (hf : Integrable f) :
    ∫ x, conj (f x) * ∫ y, (sineKernel x y : ℂ) * f y =
      ∫ ξ in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) := by
  set B := Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)
  -- the outer integral pairs `conj (𝓕 f)` with `𝓕 f` on `B`
  have hbound (ξ : ℝ) : ‖𝓕 f ξ‖ ≤ ∫ v, ‖f v‖ := Real.norm_fourier_le_integral_norm f ξ
  have hint : Integrable (Function.uncurry fun (x ξ : ℝ) ↦
      conj (f x) * (exp ((2 * Real.pi * x * ξ : ℝ) * I) * 𝓕 f ξ))
      (volume.prod (volume.restrict B)) := by
    refine ((hf.norm.comp_fst _).mul_const (∫ v, ‖f v‖)).mono' ?_
      (Eventually.of_forall fun p ↦ ?_)
    · exact hf.aestronglyMeasurable.comp_fst.star.mul
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (hf.continuous_fourier.comp continuous_snd).aestronglyMeasurable)
    · simp only [Function.uncurry, norm_mul, RCLike.norm_conj, norm_exp_ofReal_mul_I, one_mul]
      exact mul_le_mul_of_nonneg_left (hbound p.2) (norm_nonneg _)
  simp_rw [integral_sineKernel_mul hf, ← integral_const_mul]
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
  have hconj : ∫ x, conj (f x) * exp ((2 * Real.pi * x * ξ : ℝ) * I) = conj (𝓕 f ξ) := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
    congr 1
    ext x
    rw [smul_eq_mul, map_mul, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_comm]
    congr 2
    push_cast
    ring
  simp_rw [← mul_assoc]
  rw [integral_mul_const, hconj, ofReal_pow, conj_mul']

/-- **Positivity of the sine kernel's quadratic form**: for integrable `f`,
`0 ≤ ∫∫ conj (f x) K(x, y) f y dy dx`; in particular the form is real. -/
theorem integral_conj_mul_integral_sineKernel_mul_nonneg {f : ℝ → ℂ} (hf : Integrable f) :
    0 ≤ ∫ x, conj (f x) * ∫ y, (sineKernel x y : ℂ) * f y := by
  rw [integral_conj_mul_integral_sineKernel_mul hf, integral_complex_ofReal, zero_le_real]
  exact setIntegral_nonneg measurableSet_Ioc fun ξ _ ↦ by positivity

/-- **The sine kernel is a contraction**: for `f` integrable and square integrable,
`∫∫ conj (f x) K(x, y) f y dy dx ≤ ∫ |f|²`. By
`TauCeti.integral_conj_mul_integral_sineKernel_mul` the left side is the part of `∫ |𝓕 f|²` on the
band `|ξ| ≤ 1/2`, and the bound is Plancherel's theorem. -/
theorem integral_conj_mul_integral_sineKernel_mul_le {f : ℝ → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2) :
    ∫ x, conj (f x) * ∫ y, (sineKernel x y : ℂ) * f y ≤ ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [integral_conj_mul_integral_sineKernel_mul hf, integral_complex_ofReal, real_le_real]
  have hF : Integrable fun ξ ↦ ‖𝓕 f ξ‖ ^ 2 :=
    (hf.memLp_fourier_two hf₂).integrable_norm_pow two_ne_zero
  have hP := hf.integral_inner_fourier_fourier hf₂ hf hf₂
  simp only [inner_self_eq_norm_sq_to_K] at hP
  have hP' : ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    exact_mod_cast hP
  rw [← hP']
  exact setIntegral_le_integral hF (Eventually.of_forall fun ξ ↦ by positivity)

/-! ### The pair correlation function -/

/-- **The pair correlation function of the sine kernel** is `1 - K(x, y)²`, that is
`1 - (sin (π (x - y)) / (π (x - y)))²` off the diagonal. -/
theorem pairCorrelation_sineKernel (x y : ℝ) :
    pairCorrelation sineKernel x y = 1 - sineKernel x y ^ 2 := by
  simp [pairCorrelation_def]

/-- **Repulsion in the sine process**: the pair correlation function `1 - K(x, y)²` of the sine
kernel tends to `0` as `y → x`. -/
theorem tendsto_pairCorrelation_sineKernel (x : ℝ) :
    Tendsto (pairCorrelation sineKernel x) (𝓝 x) (𝓝 0) := by
  have hc : Continuous fun y ↦ 1 - sineKernel x y ^ 2 :=
    continuous_const.sub ((continuous_sineKernel.comp (Continuous.prodMk_right x)).pow 2)
  have h := hc.tendsto x
  simp only [sineKernel_self, one_pow, sub_self] at h
  exact h.congr fun y ↦ (pairCorrelation_sineKernel x y).symm

end TauCeti
