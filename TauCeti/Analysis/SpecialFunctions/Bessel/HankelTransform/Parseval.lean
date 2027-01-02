/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Bound
import TauCeti.MeasureTheory.Function.L1Space.Domination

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

/-- A product bound on the kernel reduces absolute convergence to two weighted integrals. -/
private theorem integrable_mul_besselJ_mul_mul_mul {w : ℝ → ℝ} (hw : Measurable w)
    (hA : ∀ r k : ℝ, 0 < r → 0 < k → ‖besselJ ν (k * r)‖ * k * r ≤ A * (w r * w k))
    {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (w r : ℂ) * f r) (Ioi 0))
    (hg : IntegrableOn (fun k ↦ (w k : ℂ) * g k) (Ioi 0)) :
    Integrable (Function.uncurry fun r k : ℝ ↦ f r * g k * besselJ ν (k * r) * k * r)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hs : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hmem : ∀ᵐ z ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi 0)),
      z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem hs
  have hp : Integrable (fun z : ℝ × ℝ ↦ ((w z.1 * w z.2 : ℝ) : ℂ) • (f z.1 * g z.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine (hf.mul_prod hg).congr (.of_forall fun z ↦ ?_)
    simp only [smul_eq_mul, ofReal_mul]
    ring
  refine (hp.smul_of_norm_le_mul (C := |A|)
    (f := fun z ↦ besselJ ν (z.2 * z.1) * z.2 * z.1)
    (by fun_prop) (by fun_prop) ?_).congr (.of_forall fun z ↦ ?_)
  · filter_upwards [hmem] with z ⟨(hr : 0 < z.1), (hk : 0 < z.2)⟩
    simp only [norm_mul, norm_real]
    rw [Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hk.le]
    simpa only [abs_mul, Real.norm_eq_abs] using (hA _ _ hr hk).trans (le_abs_self _)
  · simp only [smul_eq_mul, Function.uncurry]
    ring

/-- Absolute convergence of the double Hankel integral gives integrability of both
pairings and equality of their integrals. -/
theorem integrable_and_integral_mul_hankelTransform_eq {f g : ℝ → ℂ}
    (h : Integrable (Function.uncurry fun r k : ℝ ↦ f r * g k * besselJ ν (k * r) * k * r)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    IntegrableOn (fun r ↦ f r * hankelTransform ν g r * r) (Ioi 0) ∧
    IntegrableOn (fun k ↦ hankelTransform ν f k * g k * k) (Ioi 0) ∧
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
  exact ⟨h.integral_prod_left, h.integral_prod_right, integral_integral_swap h⟩

/-- Fubini's theorem for the double Hankel integral, when it converges absolutely. -/
theorem integral_mul_hankelTransform_eq_of_integrable {f g : ℝ → ℂ}
    (h : Integrable (Function.uncurry fun r k : ℝ ↦ f r * g k * besselJ ν (k * r) * k * r)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    ∫ r in Ioi (0 : ℝ), f r * hankelTransform ν g r * r =
      ∫ k in Ioi (0 : ℝ), hankelTransform ν f k * g k * k := by
  exact (integrable_and_integral_mul_hankelTransform_eq h).2.2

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
  refine integral_mul_hankelTransform_eq_of_integrable
    (integrable_mul_besselJ_mul_mul_mul (w := Real.sqrt) (by fun_prop)
      (A := A) ?_ hf hg)
  intro r k hr hk
  have h := hA (k * r) (mul_pos hk hr)
  rw [ofReal_mul, Real.sqrt_mul hk.le] at h
  calc ‖besselJ ν (k * r)‖ * k * r
      = √k * √r * ‖besselJ ν (k * r)‖ * (√r * √k) := by
        rw [show ∀ x y z : ℝ, x * y * z * (y * x) = z * (x * x) * (y * y) by
          intros; ring, Real.mul_self_sqrt hk.le, Real.mul_self_sqrt hr.le]
    _ ≤ A * (√r * √k) := by gcongr

/-- The weight `(r ^ Re ν + 1) r` ensures absolute convergence of the double Hankel integral. -/
theorem integrable_mul_besselJ_mul_mul_mul_of_weight {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (((r ^ ν.re + 1) * r : ℝ) : ℂ) * f r) (Ioi 0))
    (hg : IntegrableOn (fun k ↦ (((k ^ ν.re + 1) * k : ℝ) : ℂ) * g k) (Ioi 0)) :
    Integrable (Function.uncurry fun r k : ℝ ↦ f r * g k * besselJ ν (k * r) * k * r)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  obtain ⟨A, hA⟩ := exists_norm_hankelIntegrand_le ν
  refine (integrable_mul_besselJ_mul_mul_mul (w := fun r ↦ (r ^ ν.re + 1) * r)
      (by fun_prop) (A := A) ?_ hf hg)
  intro r k hr hk
  have h := hA (fun _ ↦ 1) k r hr.le
  simp only [one_mul, mul_one, norm_mul, norm_real] at h
  rw [abs_of_pos hk, Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg (by positivity)] at h
  calc ‖besselJ ν (k * r)‖ * k * r = ‖besselJ ν (k * r)‖ * r * k := mul_right_comm _ _ _
    _ ≤ A * (k ^ ν.re + 1) * ((r ^ ν.re + 1) * r) * k := by gcongr
    _ = _ := by ring

/-- **The Parseval relation at every order**: for complex `ν` and `f`, `g` integrable on `(0, ∞)`
with the weight `(r^{Re ν} + 1) r`, `∫₀^∞ f(r) H_ν g(r) r dr = ∫₀^∞ H_ν f(k) g(k) k dk`. -/
theorem integral_mul_hankelTransform_eq_integral_hankelTransform_mul_of_weight {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (((r ^ ν.re + 1) * r : ℝ) : ℂ) * f r) (Ioi 0))
    (hg : IntegrableOn (fun k ↦ (((k ^ ν.re + 1) * k : ℝ) : ℂ) * g k) (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), f r * hankelTransform ν g r * r =
      ∫ k in Ioi (0 : ℝ), hankelTransform ν f k * g k * k := by
  exact integral_mul_hankelTransform_eq_of_integrable
    (integrable_mul_besselJ_mul_mul_mul_of_weight hf hg)

end TauCeti
