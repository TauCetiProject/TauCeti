/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# The Fourier–Stieltjes transform of a real density

For an integrable real function `g` on `ℝ`, its Fourier–Stieltjes transform is
`fourierStieltjes g t = ∫ exp (i t x) g x dx`, the transform of the signed measure `g dx`, or of
the function of bounded variation `G x = ∫_{-∞}^x g`. It uses the kernel `exp (i t x)` of
Mathlib's characteristic function `charFun`, so that for a nonnegative density it is the
characteristic function of the measure with that density. Unlike `charFun`, it also applies to
signed densities, such as the derivative of a normal distribution function corrected by Edgeworth
terms; this is the generality in which Esseen's smoothing inequality compares a distribution
function with an approximation.

## Main definitions

* `TauCeti.fourierStieltjes g t`: the transform `∫ exp (i t x) g x dx`.

## Main results

* `TauCeti.charFun_withDensity_eq_fourierStieltjes`: for a nonnegative density, the transform is
  the characteristic function of `volume.withDensity (ENNReal.ofReal ∘ g)`.
* `TauCeti.fourierStieltjes_eq_fourier`: the transform is Mathlib's Fourier transform `𝓕` of `g`,
  with kernel `exp (-2π i x ξ)`, at the frequency `ξ = -t / (2π)`.
* `TauCeti.fourierStieltjes_apply_neg`: the transform at `-t` is the conjugate of the transform at
  `t`.
* `TauCeti.norm_fourierStieltjes_le`: the bound `‖fourierStieltjes g t‖ ≤ ∫ |g|`.
* `TauCeti.hasDerivAt_fourierStieltjes`: when `x g` is integrable, the transform is differentiable,
  with derivative `i ∫ x exp (i t x) g x dx`.
* `TauCeti.norm_fourierStieltjes_sub_le`: when `x g` is integrable, the transform is Lipschitz,
  with constant `∫ |x g x|`.
* `TauCeti.fourierStieltjes_deriv`: the transform of `g'` is `-(i t)` times the transform of `g`.

## References

* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975.
* R. N. Bhattacharya and R. Ranga Rao, *Normal Approximation and Asymptotic Expansions*,
  Wiley, 1976.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped ComplexConjugate FourierTransform Real

namespace TauCeti

/-- The **Fourier–Stieltjes transform** `∫ exp (i t x) g x dx` of a real function `g` on `ℝ`, with
the kernel `exp (i t x)` of Mathlib's `charFun`. It is the transform of the signed measure
`g dx`; every statement about it assumes `g` integrable, since otherwise the Bochner integral
returns `0`. -/
def fourierStieltjes (g : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, cexp (t * x * I) * g x

theorem fourierStieltjes_def (g : ℝ → ℝ) (t : ℝ) :
    fourierStieltjes g t = ∫ x : ℝ, cexp (t * x * I) * g x := (rfl)

/-- The kernel `exp (i t x)` has modulus one. -/
private theorem norm_cexp_mul_mul_I (t x : ℝ) : ‖cexp (t * x * I)‖ = 1 := by
  rw [← ofReal_mul, norm_exp_ofReal_mul_I]

private theorem integrable_cexp_mul_mul_I_mul {g : ℝ → ℝ} (hg : Integrable g) (t : ℝ) :
    Integrable fun x : ℝ ↦ cexp (t * x * I) * g x :=
  hg.ofReal.bdd_mul (by fun_prop) (ae_of_all _ fun x ↦ (norm_cexp_mul_mul_I t x).le)

/-- For a nonnegative density `g`, the Fourier–Stieltjes transform is the characteristic function
of the measure with density `g`. If `g` is not integrable, both sides are `0`. -/
theorem charFun_withDensity_eq_fourierStieltjes {g : ℝ → ℝ} (hg : AEMeasurable g)
    (hnn : 0 ≤ᵐ[volume] g) (t : ℝ) :
    charFun (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) t = fourierStieltjes g t := by
  rw [charFun_apply_real, TauCeti.MeasureTheory.integral_withDensity_ofReal hg hnn,
    fourierStieltjes_def]
  simp_rw [real_smul, mul_comm]

/-- The Fourier–Stieltjes transform is Mathlib's Fourier transform, with kernel
`exp (-2π i x ξ)`, at the frequency `ξ = -t / (2π)`. -/
theorem fourierStieltjes_eq_fourier (g : ℝ → ℝ) (t : ℝ) :
    fourierStieltjes g t = 𝓕 (fun x ↦ (g x : ℂ)) (-t / (2 * π)) := by
  rw [fourierStieltjes_def, Real.fourier_real_eq_integral_exp_smul]
  congr 1 with x
  rw [smul_eq_mul, show -2 * π * x * (-t / (2 * π)) = t * x by field_simp]
  push_cast
  ring

/-- At `t = 0` the Fourier–Stieltjes transform is the total mass `∫ g`. -/
@[simp]
theorem fourierStieltjes_apply_zero (g : ℝ → ℝ) : fourierStieltjes g 0 = ∫ x, g x := by
  simp only [fourierStieltjes_def, ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  exact integral_ofReal

@[simp]
theorem fourierStieltjes_zero : fourierStieltjes 0 = 0 := by
  ext t
  simp [fourierStieltjes_def]

theorem fourierStieltjes_add {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    fourierStieltjes (f + g) t = fourierStieltjes f t + fourierStieltjes g t := by
  simp only [fourierStieltjes_def, Pi.add_apply, ofReal_add, mul_add]
  exact integral_add (integrable_cexp_mul_mul_I_mul hf t) (integrable_cexp_mul_mul_I_mul hg t)

@[simp]
theorem fourierStieltjes_smul (c : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    fourierStieltjes (c • g) t = c * fourierStieltjes g t := by
  simp only [fourierStieltjes_def, Pi.smul_apply, smul_eq_mul, ofReal_mul, ← integral_const_mul]
  congr 1 with x
  ring

@[simp]
theorem fourierStieltjes_neg (g : ℝ → ℝ) (t : ℝ) :
    fourierStieltjes (-g) t = -fourierStieltjes g t := by
  simpa using fourierStieltjes_smul (-1) g t

/-- The transform of a real function at `-t` is the conjugate of its value at `t`, as for
Mathlib's `charFun_neg`. -/
@[simp]
theorem fourierStieltjes_apply_neg (g : ℝ → ℝ) (t : ℝ) :
    fourierStieltjes g (-t) = conj (fourierStieltjes g t) := by
  rw [fourierStieltjes_def, fourierStieltjes_def, ← integral_conj]
  congr 1 with x
  rw [map_mul, conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, conj_ofReal, conj_I, ofReal_neg]
  ring

theorem fourierStieltjes_sub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    fourierStieltjes (f - g) t = fourierStieltjes f t - fourierStieltjes g t := by
  rw [sub_eq_add_neg, fourierStieltjes_add hf hg.neg, fourierStieltjes_neg, sub_eq_add_neg]

theorem fourierStieltjes_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) (t : ℝ) :
    fourierStieltjes (∑ i ∈ s, f i) t = ∑ i ∈ s, fourierStieltjes (f i) t := by
  simp only [fourierStieltjes_def, Finset.sum_apply, ofReal_sum, Finset.mul_sum]
  exact integral_finsetSum s fun i hi ↦ integrable_cexp_mul_mul_I_mul (hf i hi) t

/-- The Fourier–Stieltjes transform is bounded by the total variation `∫ |g|` of `g dx`. -/
theorem norm_fourierStieltjes_le (g : ℝ → ℝ) (t : ℝ) :
    ‖fourierStieltjes g t‖ ≤ ∫ x, |g x| := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [norm_cexp_mul_mul_I]

/-- The Fourier–Stieltjes transform of an integrable function is continuous. -/
theorem continuous_fourierStieltjes {g : ℝ → ℝ} (hg : Integrable g) :
    Continuous (fourierStieltjes g) :=
  continuous_of_dominated
    (fun t ↦ (integrable_cexp_mul_mul_I_mul hg t).aestronglyMeasurable)
    (fun t ↦ ae_of_all _ fun x ↦ by simp [norm_cexp_mul_mul_I]) hg.abs
    (ae_of_all _ fun _ ↦ by fun_prop)

/-- If `g` and `x g` are integrable, the Fourier–Stieltjes transform of `g` is differentiable,
with derivative `i ∫ x exp (i t x) g x dx`. -/
theorem hasDerivAt_fourierStieltjes {g : ℝ → ℝ} (hg : Integrable g)
    (hxg : Integrable fun x ↦ x * g x) (t : ℝ) :
    HasDerivAt (fourierStieltjes g) (I * fourierStieltjes (fun x ↦ x * g x) t) t := by
  have hG : Integrable fun x ↦ (g x : ℂ) := hg.ofReal
  have hxG : Integrable fun x : ℝ ↦ x • (g x : ℂ) := by
    refine (hxg.ofReal (𝕜 := ℂ)).congr (ae_of_all _ fun x ↦ ?_)
    simp
  have h := (Real.hasDerivAt_fourier hG hxG (-t / (2 * π))).scomp t
    ((hasDerivAt_id' t).neg.div_const (2 * π))
  have hfun : fourierStieltjes g = (𝓕 fun x ↦ (g x : ℂ)) ∘ fun t ↦ -t / (2 * π) :=
    funext fun t ↦ fourierStieltjes_eq_fourier g t
  rw [hfun]
  convert h using 1
  rw [fourierStieltjes_eq_fourier, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul, ← integral_smul]
  congr 1 with x
  simp only [smul_eq_mul, real_smul, ofReal_mul, ofReal_neg, ofReal_div, ofReal_ofNat]
  field_simp
  simp

/-- If `g` and `x g` are integrable, the Fourier–Stieltjes transform of `g` is Lipschitz, with
constant the first absolute moment `∫ |x g x|`. -/
theorem norm_fourierStieltjes_sub_le {g : ℝ → ℝ} (hg : Integrable g)
    (hxg : Integrable fun x ↦ x * g x) (s t : ℝ) :
    ‖fourierStieltjes g t - fourierStieltjes g s‖ ≤ (∫ x, |x * g x|) * |t - s| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fourierStieltjes g) (C := ∫ x, |x * g x|)
    (fun u _ ↦ (hasDerivAt_fourierStieltjes hg hxg u).hasDerivWithinAt)
    (fun u _ ↦ by simpa using norm_fourierStieltjes_le (fun x ↦ x * g x) u)
    (Set.mem_univ s) (Set.mem_univ t)
  simpa [Real.norm_eq_abs] using h

/-- **The transform of a derivative.** If `g` is differentiable and `g` and `g'` are integrable,
the Fourier–Stieltjes transform of `g'` is `-(i t)` times that of `g`. This is Mathlib's
`Real.fourier_deriv` transported through `fourierStieltjes_eq_fourier`. -/
theorem fourierStieltjes_deriv {g : ℝ → ℝ} (hg : Integrable g) (hd : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) (t : ℝ) :
    fourierStieltjes (deriv g) t = -(t * I) * fourierStieltjes g t := by
  have hd' : deriv (fun x ↦ (g x : ℂ)) = fun x ↦ ((deriv g x : ℝ) : ℂ) :=
    funext fun x ↦ ((hd x).hasDerivAt.ofReal_comp).deriv
  have h := congrFun (Real.fourier_deriv hg.ofReal
    (fun x ↦ ((hd x).hasDerivAt.ofReal_comp).differentiableAt) (hd' ▸ hg'.ofReal)) (-t / (2 * π))
  rw [hd'] at h
  rw [fourierStieltjes_eq_fourier, h, fourierStieltjes_eq_fourier, smul_eq_mul]
  push_cast
  field_simp

end TauCeti
