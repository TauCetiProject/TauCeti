/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The aliasing formula

Let `f : ℝ → ℂ` be continuous, and suppose that `f` and its Fourier transform
`𝓕 f ξ = ∫ 𝐞 (-(x ξ)) f x dx` are both `O(|x| ^ (-b))` at infinity for some `b > 1`. Sampling `f`
with step `T > 0` gives the sequence `f (n T)`, `n ∈ ℤ`, and the **aliasing formula**

`∑_{k ∈ ℤ} 𝓕 f (ξ + k / T) = T ∑_{n ∈ ℤ} 𝐞 (-(n T ξ)) f (n T)`

says that `T` times the Fourier series of the samples is the periodization of the spectrum with
period `1 / T`, both series converging absolutely (for the samples this is
`TauCeti.summable_norm_comp_add_int_mul`). In particular, if `𝓕 f` vanishes outside
`[-B, B]`, the left side is `𝓕 f ξ` whenever `|ξ| < 1 / T - B`, a range containing `(-B, B)` when
`2 B T ≤ 1`, so that the samples determine the spectrum; for `2 B T > 1` the shifted copies
`𝓕 f (· + k / T)` may overlap and the samples only see their sum. The statements below allow any
nonzero real `T` (the identity of sums any real `T`), with the factor `|T|` in place of `T`.

The formula is Poisson summation (`Real.tsum_eq_tsum_fourier_of_rpow_decay`) applied to the
dilated spectrum `u ↦ 𝓕 f (u / T)`, whose Fourier transform is `u ↦ |T| f (-T u)` by the dilation
law `TauCeti.fourier_comp_smul` and Fourier inversion `Continuous.fourierInv_fourier_eq`. For
Schwartz functions the same identity follows from
`SchwartzMap.tsum_apply_int_mul_add_eq_tsum_fourier` applied to `𝓕 f`; the decay hypotheses here
also admit functions that are not Schwartz functions, such as `x ↦ Real.sinc (π x) ^ 2`, whose
transform is the triangle `ξ ↦ max 0 (1 - |ξ|)`.

## Main results

* `Continuous.hasSum_fourier_add_div`, `Continuous.tsum_fourier_add_div_eq`: the aliasing formula.

## References

* M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*, Cambridge
  University Press, 2014, equations (5.72) to (5.74), pp. 455–456.
* M. Unser, *Sampling — 50 years after Shannon*, Proceedings of the IEEE 88 (2000), 569–587,
  Appendix A, equations (A.6) and (A.7), p. 583.
-/

public section

open Asymptotics Filter MeasureTheory
open scoped FourierTransform Real

namespace Continuous

open Real

/-- **The aliasing formula**: if `f : ℝ → ℂ` is continuous and `f` and `𝓕 f` are both
`O(|x| ^ (-b))` at infinity for some `1 < b`, then for every nonzero sampling step `T` and every
frequency `ξ`, the periodization `∑ₖ 𝓕 f (ξ + k / T)` of the spectrum is summable, with sum `|T|`
times the Fourier series `∑ₙ 𝐞 (-(n T ξ)) f (n T)` of the samples. -/
theorem hasSum_fourier_add_div {f : ℝ → ℂ} (hc : Continuous f) {b : ℝ} (hb : 1 < b)
    (hf : f =O[cocompact ℝ] (|·| ^ (-b))) (hFf : 𝓕 f =O[cocompact ℝ] (|·| ^ (-b)))
    {T : ℝ} (hT : T ≠ 0) (ξ : ℝ) :
    HasSum (fun k : ℤ ↦ 𝓕 f (ξ + k / T))
      (((|T| : ℝ) : ℂ) * ∑' n : ℤ, 𝐞 (-(n * T * ξ)) • f (n * T)) := by
  have hint : IntegrableAtFilter (fun x : ℝ ↦ |x| ^ (-b)) (cocompact ℝ) := by
    simpa only [Real.norm_eq_abs, Metric.cobounded_eq_cocompact] using
      TauCeti.integrableAtFilter_norm_rpow_cobounded (E := ℝ) (mu := volume) (s := -b)
        (by simp only [Module.finrank_self, Nat.cast_one]; linarith)
  have hfi : Integrable f := hc.locallyIntegrable.integrable_of_isBigO_cocompact hf hint
  have hFc : Continuous (𝓕 f) := hfi.continuous_fourier
  have hFi : Integrable (𝓕 f) := hFc.locallyIntegrable.integrable_of_isBigO_cocompact hFf hint
  -- Fourier inversion: the double transform is the reflection.
  have hinv (x : ℝ) : 𝓕 (𝓕 f) x = f (-x) := by
    rw [← congrFun (hc.fourierInv_fourier_eq hfi hFi) (-x), fourierInv_eq_fourier_neg, neg_neg]
  -- Dilating a function preserves decay of order `|x| ^ (-b)`: the case `a = 0` of the affine
  -- change of variable `Asymptotics.IsBigO.comp_add_mul_rpow_cocompact`.
  have hdil {g : ℝ → ℂ} {c : ℝ} (hc₀ : c ≠ 0) (hg : g =O[cocompact ℝ] (|·| ^ (-b))) :
      (fun x ↦ g (c * x)) =O[cocompact ℝ] (|·| ^ (-b)) :=
    (hg.comp_add_mul_rpow_cocompact 0 hc₀).congr_left fun x ↦ by
      rw [zero_add, mul_comm]
  -- Poisson summation for the dilated spectrum `F u = 𝓕 f (T⁻¹ u)`, with `𝓕 F u = |T| f (-T u)`.
  set F : ℝ → ℂ := fun u ↦ 𝓕 f (T⁻¹ * u) with hF
  have hFF : 𝓕 F = fun u ↦ ((|T| : ℝ) : ℂ) * f (-T * u) := by
    ext u
    have h := TauCeti.fourier_comp_smul (𝓕 f) T⁻¹ u
    simp only [smul_eq_mul, Module.finrank_self, pow_one, abs_inv, inv_inv] at h
    rw [hF, h, hinv, Complex.real_smul, neg_mul]
  have hP := tsum_eq_tsum_fourier_of_rpow_decay (f := F)
    (hFc.comp (continuous_const.mul continuous_id)) hb (hdil (inv_ne_zero hT) hFf)
    (hFF ▸ (hdil (neg_ne_zero.2 hT) hf).const_mul_left ((|T| : ℝ) : ℂ)) (T * ξ)
  have hsum : Summable fun k : ℤ ↦ 𝓕 f (ξ + k / T) := by
    simpa only [div_eq_mul_inv] using
      (TauCeti.summable_norm_comp_add_int_mul hb hFf ξ (inv_ne_zero hT)).of_norm
  convert hsum.hasSum using 1
  calc ((|T| : ℝ) : ℂ) * ∑' n : ℤ, 𝐞 (-(n * T * ξ)) • f (n * T)
      = ∑' n : ℤ, 𝓕 F n * AddCircle.fourier n ((T * ξ : ℝ) : UnitAddCircle) := by
        rw [← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
        refine tsum_congr fun n ↦ ?_
        simp only [hFF, Equiv.neg_apply, AddCircle.fourier_coe_apply, Circle.smul_def,
          fourierChar_apply, smul_eq_mul]
        -- Write the sample point as `-T n`: both sides become `|T| f (-T n)` times an
        -- exponential, and it remains to match the two exponents.
        rw [show ((-n : ℤ) : ℝ) * T = -T * n by push_cast; ring, mul_comm (Complex.exp _),
          ← mul_assoc]
        congr 2
        push_cast
        ring
    _ = ∑' k : ℤ, F (T * ξ + k) := hP.symm
    _ = ∑' k : ℤ, 𝓕 f (ξ + k / T) := by
        refine tsum_congr fun k ↦ ?_
        simp only [hF]
        rw [show T⁻¹ * (T * ξ + k) = ξ + k / T by field_simp]

/-- **The aliasing formula**, as an identity of sums: under the decay hypotheses of
`Continuous.hasSum_fourier_add_div`, `∑ₖ 𝓕 f (ξ + k / T) = |T| ∑ₙ 𝐞 (-(n T ξ)) f (n T)` for
every real `T`. For a sampling step `T > 0` the factor `|T|` is `T`; for `T = 0` both sides are
`0`, the left one as the sum of a constant family over `ℤ`. -/
theorem tsum_fourier_add_div_eq {f : ℝ → ℂ} (hc : Continuous f) {b : ℝ} (hb : 1 < b)
    (hf : f =O[cocompact ℝ] (|·| ^ (-b))) (hFf : 𝓕 f =O[cocompact ℝ] (|·| ^ (-b))) (T ξ : ℝ) :
    ∑' k : ℤ, 𝓕 f (ξ + k / T) = ((|T| : ℝ) : ℂ) * ∑' n : ℤ, 𝐞 (-(n * T * ξ)) • f (n * T) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp only [div_zero, add_zero, tsum_const, Nat.card_eq_zero_of_infinite, zero_nsmul, abs_zero,
      Complex.ofReal_zero, zero_mul]
  · exact (hasSum_fourier_add_div hc hb hf hFf hT ξ).tsum_eq

end Continuous
