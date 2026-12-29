/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
public import TauCeti.Analysis.SpecialFunctions.Dawson.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The Hilbert transform of a Gaussian

With the kernel `1 / (π (x - t))` of `TauCeti.HasHilbertTransformAt`, the Hilbert transform of a
Gaussian is Dawson's integral `F = TauCeti.dawson`: for complex `a` with `0 < Re a` and every real
`x`,
`H [e^{-a t²}] (x) = (2 / √π) F (√a x)`,
where `√a` is the principal square root. For real `a > 0` this is the classical pair.

The odd difference of the Gaussian around `x`, divided by `t`, is the sum of the values at `t` and
at `-t` of
`∫_0^1 2 a x e^{-a t² + 2 a x s t - a x²} ds`. Hence the principal value is `π⁻¹` times the integral
of this function over the whole line, and Fubini's theorem with the Gaussian integral over `t`
gives `2 / √π` times the integral over `(0, 1)` that defines `F (√a x)`.

## Main results

* `TauCeti.hasHilbertTransformAt_cexp_neg_mul_sq`: the pair for complex `a` with `0 < Re a`.
* `TauCeti.hasHilbertTransformAt_exp_neg_mul_sq`: the pair for real `a`. For `a ≤ 0` the truncated
  integrals diverge and the statement reads `0 = 0`.

## References

* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, (4.148), p. 166,
  and (5.33), p. 257.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace TauCeti

/-- The integrand of the double integral behind the Gaussian pair: a Gaussian in `t`, with a
parameter `s` that is integrated over `(0, 1)`. -/
private def gaussianKernel (a : ℂ) (x t s : ℝ) : ℂ :=
  2 * a * x * cexp (-a * t ^ 2 + 2 * a * x * s * t + -a * x ^ 2)

private theorem continuous_gaussianKernel (a : ℂ) (x : ℝ) :
    Continuous (Function.uncurry (gaussianKernel a x)) := by
  unfold gaussianKernel Function.uncurry
  fun_prop

/-- The kernel is absolutely integrable over `ℝ × (0, 1)`. -/
private theorem integrable_gaussianKernel {a : ℂ} (ha : 0 < a.re) (x : ℝ) :
    Integrable (Function.uncurry (gaussianKernel a x))
      (volume.prod (volume.restrict (Ioc 0 1))) := by
  have hg : Integrable fun t : ℝ => ‖2 * a * x‖ * Real.exp (a.re * x ^ 2) *
      Real.exp (-(a.re / 2) * t ^ 2) :=
    (integrable_exp_neg_mul_sq (half_pos ha)).const_mul _
  refine (hg.comp_fst (volume.restrict (Ioc (0 : ℝ) 1))).mono'
    (continuous_gaussianKernel a x).aestronglyMeasurable ?_
  have hs : ∀ᵐ p : ℝ × ℝ ∂volume.prod (volume.restrict (Ioc 0 1)), p.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hs] with ⟨t, s⟩ hs
  have hre : (-a * t ^ 2 + 2 * a * x * s * t + -a * x ^ 2).re =
      a.re * (-t ^ 2 + 2 * x * s * t - x ^ 2) := by
    have : -a * t ^ 2 + 2 * a * x * s * t + -a * x ^ 2 =
        a * ((-t ^ 2 + 2 * x * s * t - x ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, re_mul_ofReal]
  have hs2 : x ^ 2 * s ^ 2 ≤ x ^ 2 := mul_le_of_le_one_right (sq_nonneg x)
    (pow_le_one₀ hs.1.le hs.2)
  have hle : a.re * (-t ^ 2 + 2 * x * s * t - x ^ 2) ≤ a.re * x ^ 2 + -(a.re / 2) * t ^ 2 := by
    nlinarith [mul_nonneg ha.le (sq_nonneg (t - 2 * x * s)), mul_le_mul_of_nonneg_left hs2 ha.le]
  simp only [Function.uncurry_apply_pair, gaussianKernel]
  rw [norm_mul, norm_exp, hre, mul_assoc ‖_‖, ← Real.exp_add]
  gcongr

/-- The integral of the kernel over the parameter, for `t ≠ 0`. -/
private theorem intervalIntegral_gaussianKernel (a : ℂ) (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ∫ s in (0 : ℝ)..1, gaussianKernel a x t s =
      (t : ℂ)⁻¹ * (cexp (-a * ((x - t : ℝ) : ℂ) ^ 2) - cexp (-a * t ^ 2 + -a * x ^ 2)) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
  have hd (s : ℝ) : HasDerivAt
      (fun s : ℝ => (t : ℂ)⁻¹ * cexp (-a * t ^ 2 + 2 * a * x * s * t + -a * x ^ 2))
      (gaussianKernel a x t s) s := by
    have h : HasDerivAt (fun s : ℝ => -a * t ^ 2 + 2 * a * x * s * t + -a * x ^ 2)
        (2 * a * x * 1 * t) s :=
      ((((hasDerivAt_id s).ofReal_comp.const_mul (2 * a * x)).mul_const (t : ℂ)).const_add
        _).add_const _
    refine (h.cexp.const_mul (t : ℂ)⁻¹).congr_deriv ?_
    rw [gaussianKernel]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (((continuous_gaussianKernel a x).comp (by fun_prop : Continuous fun s : ℝ => (t, s))
      ).intervalIntegrable 0 1), mul_sub]
  congr 3 <;> push_cast <;> ring

/-- The integral of the kernel over the line. -/
private theorem integral_gaussianKernel {a : ℂ} (ha : 0 < a.re) (x s : ℝ) :
    ∫ t : ℝ, gaussianKernel a x t s =
      2 * √π * (a ^ (2⁻¹ : ℂ) * x) * cexp (-(a ^ (2⁻¹ : ℂ) * x) ^ 2) *
        cexp ((s * (a ^ (2⁻¹ : ℂ) * x)) ^ 2) := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hsq : (a ^ (2⁻¹ : ℂ)) ^ 2 = a := cpow_ofNat_inv_pow a 2
  have hpow : a * (π / a) ^ (1 / 2 : ℂ) = √π * a ^ (2⁻¹ : ℂ) := by
    have : a ^ (2⁻¹ : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, ha0]
    have harg : a.arg ≠ π := fun h => (arg_eq_pi_iff.1 h).1.not_gt ha
    rw [div_eq_mul_inv, ofReal_mul_cpow Real.pi_pos.le, one_div, inv_cpow _ _ harg,
      Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
    nth_rewrite 1 [← hsq]
    push_cast
    field_simp
  simp only [gaussianKernel]
  rw [integral_const_mul, integral_cexp_quadratic (by simpa using ha), neg_neg, mul_pow _ (x : ℂ),
    mul_pow (s : ℂ), mul_pow _ (x : ℂ), hsq, mul_assoc _ (cexp _), ← Complex.exp_add]
  have hexp : -a * (x : ℂ) ^ 2 - (2 * a * x * s) ^ 2 / (4 * -a) =
      -(a * x ^ 2) + s ^ 2 * (a * x ^ 2) := by
    field_simp
    ring
  rw [hexp]
  linear_combination 2 * (x : ℂ) * cexp (-(a * x ^ 2) + s ^ 2 * (a * x ^ 2)) * hpow

/-- **The Hilbert transform of a complex Gaussian.** For `0 < Re a` and every real `x`,
`H [e^{-a t²}] (x) = (2 / √π) F (√a x)`, where `F` is Dawson's integral and `√a` is the principal
square root. -/
theorem hasHilbertTransformAt_cexp_neg_mul_sq {a : ℂ} (ha : 0 < a.re) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => cexp (-a * t ^ 2))
      ((2 / √π : ℝ) * dawson (a ^ (2⁻¹ : ℂ) * x)) x := by
  set g : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..1, gaussianKernel a x t s with hg
  have hgi : Integrable g := by
    simpa only [hg, intervalIntegral.integral_of_le zero_le_one, Function.uncurry_apply_pair] using
      (integrable_gaussianKernel ha x).integral_prod_left
  -- the odd difference, divided by `t`, is twice the even part of `g`
  have hodd : EqOn (fun t => g t + g (-t)) (fun t : ℝ => t⁻¹ •
      (cexp (-a * ((x - t : ℝ) : ℂ) ^ 2) - cexp (-a * ((x + t : ℝ) : ℂ) ^ 2))) (Ioi 0) := by
    intro t (ht : 0 < t)
    simp only [hg]
    rw [intervalIntegral_gaussianKernel a x ht.ne',
      intervalIntegral_gaussianKernel a x (neg_ne_zero.2 ht.ne'), sub_neg_eq_add, real_smul]
    push_cast
    rw [neg_sq, inv_neg]
    ring
  have hmem : MemLp (fun t : ℝ => cexp (-a * t ^ 2)) 1 :=
    memLp_one_iff_integrable.2 (integrable_cexp_neg_mul_sq ha)
  convert hasHilbertTransformAt_of_integrableOn_Ioi
    (eventually_nhdsWithin_of_forall fun ε hε =>
      integrableOn_inv_sub_smul_of_memLp le_rfl ENNReal.one_ne_top hmem x hε)
    ((hgi.add hgi.comp_neg).integrableOn.congr_fun hodd measurableSet_Ioi) using 1
  rw [← setIntegral_congr_fun measurableSet_Ioi hodd,
    ← integral_eq_setIntegral_Ioi_add_comp_neg hgi]
  simp only [hg, intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  rw [integral_integral_swap (integrable_gaussianKernel ha x)]
  simp only [integral_gaussianKernel ha x]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, dawson_eq, real_smul]
  have hπ : (π : ℂ) = √π * √π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hπ0 : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  push_cast
  rw [hπ]
  field_simp

/-- For `a ≤ 0` the function `e^{-a t²}` is at least `1`, so none of its truncated Hilbert integrals
converges. -/
private theorem not_integrableOn_inv_sub_smul_exp_neg_mul_sq {a : ℝ} (ha : a ≤ 0) (ε x : ℝ) :
    ¬IntegrableOn (fun y : ℝ => (x - y)⁻¹ • ((Real.exp (-a * y ^ 2) : ℝ) : ℂ))
      {y : ℝ | ε < |x - y|} := by
  intro h
  have hsub : Ioi (|ε| + x) ⊆ {y : ℝ | ε < |x - y|} := fun y (hy : |ε| + x < y) => by
    rw [mem_ofPred_eq, abs_sub_comm]
    exact (le_abs_self ε).trans_lt ((lt_sub_iff_add_lt.2 hy).trans_le (le_abs_self _))
  have hinv : IntegrableOn (fun y : ℝ => (x - y)⁻¹) (Ioi (|ε| + x)) := by
    refine Integrable.mono (h.mono_set hsub) (by fun_prop) (.of_forall fun y => ?_)
    rw [norm_smul, norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg (neg_nonneg.2 ha) (sq_nonneg y)))
  refine not_integrableOn_Ioi_inv (a := |ε|) ?_
  simpa [sub_add_cancel_right] using (integrableOn_Ioi_comp_add_right_iff.2 hinv).neg

/-- **The Hilbert transform of a Gaussian is Dawson's integral** (King (4.148) and (5.33)): for
`a > 0` and every `x`, `H [e^{-a t²}] (x) = (2 / √π) F (√a x)`. For `a ≤ 0` the truncated integrals
diverge, and both sides are `0` by convention. -/
theorem hasHilbertTransformAt_exp_neg_mul_sq (a x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => (Real.exp (-a * t ^ 2) : ℂ))
      ((2 / √π : ℝ) * dawson ((√a * x : ℝ) : ℂ)) x := by
  rcases le_or_gt a 0 with ha | ha
  · rw [Real.sqrt_eq_zero'.2 ha, zero_mul, ofReal_zero, dawson_zero, mul_zero,
      hasHilbertTransformAt_iff_tendsto]
    refine tendsto_const_nhds.congr fun ε => ?_
    rw [hilbertTruncated_def, integral_undef (not_integrableOn_inv_sub_smul_exp_neg_mul_sq ha ε x),
      smul_zero]
  · have h := hasHilbertTransformAt_cexp_neg_mul_sq (a := a) (by simpa using ha) x
    have hsqrt : (a : ℂ) ^ (2⁻¹ : ℂ) = √a := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow ha.le]
      norm_num
    simpa only [hsqrt, ofReal_exp, ofReal_mul, ofReal_neg, ofReal_pow] using h

end TauCeti
