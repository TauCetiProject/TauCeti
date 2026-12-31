/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Bound
import TauCeti.Analysis.Complex.Sqrt

/-!
# The Parseval relation for the Hankel transform

For complex `ν` with `Re ν ≥ −1/2`, suppose `r^{1/2} f(r)` and `k^{1/2} g(k)` are integrable
on `(0, ∞)`. The kernel bound gives absolute integrability of the double integral, so Fubini's
theorem and the symmetry of `J_ν(kr)` give the Parseval relation. The relation also holds for every
complex `ν` when `f` and `g` are integrable on `(0, ∞)` with the weight `(r^{Re ν} + 1) r`.

## Main results

* `TauCeti.integral_mul_hankelTransform_eq_integral_hankelTransform_mul` proves
  `∫₀^∞ f(r) H_ν g(r) r dr = ∫₀^∞ H_ν f(k) g(k) k dk`.
* `TauCeti.integral_mul_hankelTransform_eq_integral_hankelTransform_mul_of_weight`: the same at
  every order, for the weight `(r^{Re ν} + 1) r`.

## References

* S. K. Upadhyay and J. S. Maurya, *The Bessel Wavelet Transform*, Springer Nature Singapore, 2025,
  Theorem 1.22, (1.77), p. 24, for the Parseval relation.
* The proof is adapted from B. Braams, [lean-SFIT](https://github.com/bjbraams/lean-SFIT)
  at `33d8c89`, file `SFIT/Hankel/Inversion.lean`.
-/

public section

open Complex Filter MeasureTheory Set

namespace TauCeti

variable {ν : ℂ} {A : ℝ}

/-- The double Hankel integrand `f(r) g(k) J_ν(kr) k r` is integrable on `(0, ∞)²` when
`√x ‖J_ν(x)‖ ≤ A` on `(0, ∞)` and `r^{1/2} f`, `k^{1/2} g` are integrable on `(0, ∞)`. -/
private theorem integrable_mul_besselJ_mul_mul_mul
    (hA : ∀ x : ℝ, 0 < x → √x * ‖besselJ ν x‖ ≤ A) {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0))
    (hg : IntegrableOn (fun k ↦ (√k : ℂ) * g k) (Ioi 0)) :
    Integrable (Function.uncurry fun r k : ℝ ↦ f r * g k * besselJ ν (k * r) * k * r)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hs : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hmem : ∀ᵐ z ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi 0)),
      z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem hs
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ besselJ ν (z.2 * z.1) * (√(z.2 * z.1) : ℂ))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    (by fun_prop : Measurable fun z : ℝ × ℝ ↦
      besselJ ν (z.2 * z.1) * (√(z.2 * z.1) : ℂ)).aestronglyMeasurable
  refine ((hf.mul_prod hg).mul_bdd (c := A) hmeas ?_).congr ?_
  · filter_upwards [hmem] with z hz
    have h := hA (z.2 * z.1) (mul_pos hz.2 hz.1)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    exact_mod_cast h
  · filter_upwards [hmem] with z hz
    rw [Real.sqrt_mul hz.2.le, ofReal_mul, Function.uncurry_apply_pair]
    linear_combination (f z.1 * g z.2 * besselJ ν (z.2 * z.1)) *
      ((z.1 : ℂ) * mul_self_ofReal_sqrt hz.2.le + (√z.2 : ℂ) * √z.2 * mul_self_ofReal_sqrt hz.1.le)

/-- Fubini's theorem for the double Hankel integral, when it converges absolutely. -/
private theorem integral_mul_hankelTransform_eq_of_integrable {f g : ℝ → ℂ}
    (h : Integrable (Function.uncurry fun r k : ℝ ↦ f r * g k * besselJ ν (k * r) * k * r)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    ∫ r in Ioi (0 : ℝ), f r * hankelTransform ν g r * r =
      ∫ k in Ioi (0 : ℝ), hankelTransform ν f k * g k * k := by
  have hl (r : ℝ) : f r * hankelTransform ν g r * r =
      ∫ k in Ioi (0 : ℝ), f r * g k * besselJ ν (k * r) * k * r := by
    rw [hankelTransform_def, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
    -- the kernel is symmetric: `J_ν(rk) = J_ν(kr)`
    beta_reduce
    rw [mul_comm (r : ℂ) (k : ℂ)]
    ring
  have hr (k : ℝ) : hankelTransform ν f k * g k * k =
      ∫ r in Ioi (0 : ℝ), f r * g k * besselJ ν (k * r) * k * r := by
    rw [hankelTransform_def, ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    ring
  simp only [hl, hr]
  exact integral_integral_swap h

/-- **The Parseval relation** for the Hankel transform: for `Re ν ≥ -1/2` and `r ↦ r^{1/2} f(r)`,
`k ↦ k^{1/2} g(k)` integrable on `(0, ∞)`,
`∫₀^∞ f(r) H_ν g(r) r dr = ∫₀^∞ H_ν f(k) g(k) k dk`. -/
theorem integral_mul_hankelTransform_eq_integral_hankelTransform_mul
    (hν : -1 / 2 ≤ ν.re) {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0))
    (hg : IntegrableOn (fun k ↦ (√k : ℂ) * g k) (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), f r * hankelTransform ν g r * r =
      ∫ k in Ioi (0 : ℝ), hankelTransform ν f k * g k * k := by
  obtain ⟨A, hA⟩ := exists_sqrt_mul_norm_besselJ_le hν
  exact integral_mul_hankelTransform_eq_of_integrable (integrable_mul_besselJ_mul_mul_mul hA hf hg)

/-- **The Parseval relation at every order**: for complex `ν` and `f`, `g` integrable on `(0, ∞)`
with the weight `(r^{Re ν} + 1) r`, `∫₀^∞ f(r) H_ν g(r) r dr = ∫₀^∞ H_ν f(k) g(k) k dk`. -/
theorem integral_mul_hankelTransform_eq_integral_hankelTransform_mul_of_weight {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (((r ^ ν.re + 1) * r : ℝ) : ℂ) * f r) (Ioi 0))
    (hg : IntegrableOn (fun k ↦ (((k ^ ν.re + 1) * k : ℝ) : ℂ) * g k) (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), f r * hankelTransform ν g r * r =
      ∫ k in Ioi (0 : ℝ), hankelTransform ν f k * g k * k := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_le ν
  have hs : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hmem : ∀ᵐ z ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi 0)),
      z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem hs
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦
      besselJ ν (z.2 * z.1) / (((z.1 ^ ν.re + 1) * (z.2 ^ ν.re + 1) : ℝ) : ℂ))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    (by fun_prop : Measurable fun z : ℝ × ℝ ↦
      besselJ ν (z.2 * z.1) / (((z.1 ^ ν.re + 1) * (z.2 ^ ν.re + 1) : ℝ) : ℂ)).aestronglyMeasurable
  refine integral_mul_hankelTransform_eq_of_integrable
    (((hf.mul_prod hg).mul_bdd (c := A) hmeas ?_).congr ?_)
  · filter_upwards [hmem] with z ⟨(hr : 0 < z.1), (hk : 0 < z.2)⟩
    have h := hA (z.2 * z.1) (mul_pos hk hr)
    rw [ofReal_mul, Real.mul_rpow hk.le hr.le] at h
    have hrν := Real.rpow_nonneg hr.le ν.re
    have hkν := Real.rpow_nonneg hk.le ν.re
    rw [norm_div, norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    exact h.trans (mul_le_mul_of_nonneg_left (by nlinarith) hA0)
  · filter_upwards [hmem] with z ⟨(hr : 0 < z.1), (hk : 0 < z.2)⟩
    have h1 : ((z.1 ^ ν.re + 1 : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (by linarith [Real.rpow_nonneg hr.le ν.re])
    have h2 : ((z.2 ^ ν.re + 1 : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (by linarith [Real.rpow_nonneg hk.le ν.re])
    rw [Function.uncurry_apply_pair]
    simp only [ofReal_mul]
    field_simp

end TauCeti
