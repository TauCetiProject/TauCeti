/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.IndicialRecurrence
import TauCeti.Analysis.Complex.Periodic.Basic

/-!
# Serre derivatives of shifted `q`-series

A shifted `q`-series is a function `τ ↦ exp (2πi r τ) ∑ₙ aₙ qⁿ` on `ℍ`, with `q = exp (2πi τ)`, a
complex shift `r` and a coefficient series converging at every point of `ℍ`. Such a function is
holomorphic, and the changing-weight Serre derivative `∂_w = D - (w / 12) E₂` maps it to the
shifted `q`-series with the same shift whose coefficients are those of the formal Serre step
`TauCeti.FormalSerre.serreStep w r formalE2`: `(n + r) aₙ` minus `w / 12` times the Cauchy product
with the `q`-series of `E₂`.

## Main results

* `TauCeti.UpperHalfPlane.hasDerivAt_qParam_mul_comp_ofComplex`,
  `TauCeti.UpperHalfPlane.mdifferentiable_qParam_mul` and
  `TauCeti.UpperHalfPlane.normalizedDerivOfComplex_qParam_mul`: the calculus of
  `τ ↦ qParam h (r τ)`.
* `TauCeti.UpperHalfPlane.mdifferentiable_qParam_mul_tsum`: a shifted `q`-series is holomorphic.
* `TauCeti.UpperHalfPlane.serreDerivative_qParam_mul_tsum`: the Serre derivative of a shifted
  `q`-series.
-/

public section

open UpperHalfPlane Complex
open scoped Real Manifold
open Function.Periodic (qParam)

namespace TauCeti.UpperHalfPlane

/-- The derivative of `τ ↦ qParam h (r τ)`, read on `ℂ` through `ofComplex`. -/
theorem hasDerivAt_qParam_mul_comp_ofComplex (h : ℝ) (r : ℂ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt ((fun τ : ℍ ↦ qParam h (r * τ)) ∘ ofComplex)
      (2 * π * I / h * r * qParam h (r * z)) z := by
  have hd := (Periodic.hasDerivAt_qParam h (r * z)).comp z ((hasDerivAt_id z).const_mul r)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by simp; ring)
  filter_upwards [_root_.UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  simp [ofComplex_apply_of_im_pos hw]

/-- The function `τ ↦ qParam h (r τ)` is holomorphic on `ℍ`. -/
theorem mdifferentiable_qParam_mul (h : ℝ) (r : ℂ) : MDiff fun τ : ℍ ↦ qParam h (r * τ) :=
  _root_.UpperHalfPlane.mdifferentiable_iff.mpr fun _ hz ↦
    (hasDerivAt_qParam_mul_comp_ofComplex h r hz).differentiableAt.differentiableWithinAt

/-- The normalized derivative of `τ ↦ qParam h (r τ)` is `(r / h) qParam h (r τ)`. -/
theorem normalizedDerivOfComplex_qParam_mul (h : ℝ) (r : ℂ) :
    Derivative.normalizedDerivOfComplex (fun τ : ℍ ↦ qParam h (r * τ)) =
      fun τ : ℍ ↦ r / h * qParam h (r * τ) := by
  funext τ
  rw [Derivative.normalizedDerivOfComplex,
    (hasDerivAt_qParam_mul_comp_ofComplex h r τ.im_pos).deriv]
  -- Both sides are `(r / h) qParam h (r τ)`; for `h = 0` both vanish, since `r / 0 = 0`.
  rw [← mul_assoc, ← mul_assoc, div_eq_mul_inv, div_eq_mul_inv]
  have : (2 * π * I : ℂ)⁻¹ * (2 * π * I * (h : ℂ)⁻¹) = (h : ℂ)⁻¹ := by
    field_simp [Complex.two_pi_I_ne_zero]
  rw [this, mul_comm (h : ℂ)⁻¹ r]

/-- A shifted `q`-series `τ ↦ exp (2πi r τ) ∑ cₙ qⁿ` whose coefficient series converges at every
point of `ℍ` is holomorphic. -/
theorem mdifferentiable_qParam_mul_tsum (r : ℂ) (P : PowerSeries ℂ)
    (hP : ∀ τ : ℍ, Summable fun n ↦ PowerSeries.coeff n P * qParam 1 τ ^ n) :
    MDiff fun τ : ℍ ↦ qParam 1 (r * τ) * ∑' n, PowerSeries.coeff n P * qParam 1 τ ^ n := by
  have hg : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ PowerSeries.coeff n P *
      cexp (2 * π * I * n * (τ : ℂ) / ((1 : ℝ) : ℂ)))
      (∑' n, PowerSeries.coeff n P * qParam 1 τ ^ n) := fun τ ↦ by
    simpa only [← zpow_natCast, Periodic.qParam_zpow, Int.cast_natCast] using (hP τ).hasSum
  exact (mdifferentiable_qParam_mul 1 r).mul (mdifferentiable_of_hasSum_cexp one_pos hg)

/-- **The Serre derivative of a shifted `q`-series.** One changing-weight Serre step `∂_w` maps
`τ ↦ exp (2πi r τ) ∑ cₙ qⁿ` to `τ ↦ exp (2πi r τ) ∑ c'ₙ qⁿ`, where `c'` is the coefficient series of
the formal Serre step `FormalSerre.serreStep w r formalE2 P`, and the new coefficient series again
converges at every point of `ℍ`. -/
theorem serreDerivative_qParam_mul_tsum (r : ℂ) (w : ℤ) (P : PowerSeries ℂ)
    (hP : ∀ τ : ℍ, Summable fun n ↦ PowerSeries.coeff n P * qParam 1 τ ^ n) :
    (∀ τ : ℍ, Summable fun n ↦
      PowerSeries.coeff n (FormalSerre.serreStep w r formalE2 P) * qParam 1 τ ^ n) ∧
    Derivative.serreDerivative (w : ℂ)
        (fun τ : ℍ ↦ qParam 1 (r * τ) * ∑' n, PowerSeries.coeff n P * qParam 1 τ ^ n) =
      fun τ : ℍ ↦ qParam 1 (r * τ) *
        ∑' n, PowerSeries.coeff n (FormalSerre.serreStep w r formalE2 P) * qParam 1 τ ^ n := by
  set g : ℍ → ℂ := fun τ ↦ ∑' n, PowerSeries.coeff n P * qParam 1 τ ^ n
  have hq (τ : ℍ) (n : ℕ) : qParam 1 τ ^ n = cexp (2 * π * I * n * (τ : ℂ) / ((1 : ℝ) : ℂ)) := by
    rw [← zpow_natCast, Periodic.qParam_zpow, Int.cast_natCast]
  have hg : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ PowerSeries.coeff n P *
      cexp (2 * π * I * n * (τ : ℂ) / ((1 : ℝ) : ℂ))) (g τ) := fun τ ↦ by
    convert (hP τ).hasSum using 1
    funext n
    rw [hq]
  have hgM : MDiff g := mdifferentiable_of_hasSum_cexp one_pos hg
  have hDg (τ : ℍ) : HasSum (fun n : ℕ ↦ (n : ℂ) * PowerSeries.coeff n P * qParam 1 τ ^ n)
      (Derivative.normalizedDerivOfComplex g τ) := by
    simpa only [hq, Complex.ofReal_one, div_one] using
      hasSum_normalizedDerivOfComplex_of_hasSum_cexp one_pos hg τ
  have hstep (τ : ℍ) : HasSum
      (fun n ↦ PowerSeries.coeff n (FormalSerre.serreStep w r formalE2 P) * qParam 1 τ ^ n)
      (Derivative.normalizedDerivOfComplex g τ + r * g τ -
        (w : ℂ) * 12⁻¹ * (EisensteinSeries.E2 τ * g τ)) := by
    have h := ((hDg τ).add ((hP τ).hasSum.mul_left r)).sub
      ((hasSum_formalE2_mul P hP τ).mul_left ((w : ℂ) * 12⁻¹))
    refine h.congr_fun fun n ↦ ?_
    simp only [FormalSerre.coeff_serreStep_eq_sub_coeff_mul]
    ring
  refine ⟨fun τ ↦ (hstep τ).summable, ?_⟩
  have hfun : (fun τ : ℍ ↦ qParam 1 (r * τ) * g τ) = (fun τ : ℍ ↦ qParam 1 (r * τ)) * g := rfl
  funext τ
  rw [hfun, Derivative.serreDerivative_apply,
    Derivative.normalizedDerivOfComplex_mul _ _ (mdifferentiable_qParam_mul 1 r) hgM,
    normalizedDerivOfComplex_qParam_mul 1, (hstep τ).tsum_eq]
  simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_one, div_one]
  ring

end TauCeti.UpperHalfPlane
