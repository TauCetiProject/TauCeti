/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.LaplaceTransform.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Group.Integral

/-!
# The two-sided Laplace transform

For `Φ : ℝ → ℂ` and `λ ∈ ℂ` the two-sided Laplace transform is `F(λ) = ∫ Φ(θ) e^{λθ} dθ` over the
whole line, with the positive sign in the exponent. It is a Bochner integral, so it is `0` where
`θ ↦ Φ(θ) e^{λθ}` is not integrable. The convergence-carrying form is
`TauCeti.HasLaplace Φ (-λ) z volume`.

## Main definitions

* `TauCeti.fourierLaplace Φ λ`: the transform `∫ Φ(θ) e^{λθ} dθ`.

## Main results

* `TauCeti.HasLaplace.fourierLaplace_eq`: a convergent transform has the value recorded by
  `TauCeti.HasLaplace`, with the opposite sign of the parameter.
* `TauCeti.fourierLaplace_congr_ae`: the transform depends only on the almost everywhere class.
* `TauCeti.fourierLaplace_comp_sub_right`: a shift of `Φ` by `s` multiplies the transform by
  `e^{λs}`.
* `TauCeti.fourierLaplace_add_mul_I_eq_fourier`: on the vertical line `Re λ = a` the transform is
  the Fourier transform of `θ ↦ Φ(θ) e^{aθ}`.
* `TauCeti.fourierLaplace_inversion`: the inversion formula
  `Φ(θ) = (2π)⁻¹ ∫ F(a + it) e^{-(a + it)θ} dt` on a vertical line.
* `TauCeti.integrable_fourierLaplace_add_mul_I`: for smooth `Φ` with compact support the transform
  is integrable along every vertical line, so the inversion formula applies.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §4.2.4 (1)–(2), p. 175.

The definition and the proof of the shift rule are adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), `SFVK/MotionGroups/Basic/Hyperbola.lean` and
`SFVK/MotionGroups/Hyperbola.lean`.
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped Real FourierTransform ContDiff

namespace TauCeti

/-- The two-sided Laplace transform `F(λ) = ∫ Φ(θ) e^{λθ} dθ`. Its value is `0` if the integrand is
not integrable. -/
def fourierLaplace (Φ : ℝ → ℂ) (lam : ℂ) : ℂ := ∫ θ, Φ θ * cexp (lam * θ)

/-- The two-sided Laplace transform as an integral over the line. -/
theorem fourierLaplace_def (Φ : ℝ → ℂ) (lam : ℂ) :
    fourierLaplace Φ lam = ∫ θ, Φ θ * cexp (lam * θ) := (rfl)

/-- The transform of the zero function is zero. -/
@[simp]
theorem fourierLaplace_zero (lam : ℂ) : fourierLaplace 0 lam = 0 := by
  simp [fourierLaplace_def]

/-- A convergent Laplace transform over the whole line at `-λ` gives the value of
`fourierLaplace` at `λ`. -/
theorem HasLaplace.fourierLaplace_eq {Φ : ℝ → ℂ} {lam z : ℂ}
    (h : HasLaplace Φ (-lam) z volume) : fourierLaplace Φ lam = z := by
  rw [fourierLaplace_def, ← h.integral_eq]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp only [neg_neg, smul_eq_mul]
  exact mul_comm _ _

/-- Functions equal almost everywhere have the same two-sided Laplace transform. -/
theorem fourierLaplace_congr_ae {Φ Ψ : ℝ → ℂ} (h : Φ =ᵐ[volume] Ψ) (lam : ℂ) :
    fourierLaplace Φ lam = fourierLaplace Ψ lam :=
  integral_congr_ae (h.mono fun θ hθ ↦ by simp only [hθ])

/-- A shift by `s` multiplies the two-sided Laplace transform by `e^{λs}`. No integrability is
needed: both sides are `0` if `Φ(θ) e^{λθ}` is not integrable. -/
theorem fourierLaplace_comp_sub_right (Φ : ℝ → ℂ) (s : ℝ) (lam : ℂ) :
    fourierLaplace (fun θ ↦ Φ (θ - s)) lam = cexp (lam * s) * fourierLaplace Φ lam := by
  rw [fourierLaplace_def, fourierLaplace_def, ← integral_const_mul,
    ← integral_sub_right_eq_self (fun θ ↦ cexp (lam * s) * (Φ θ * cexp (lam * θ))) s]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  have h : lam * θ = lam * s + lam * (θ - s : ℝ) := by push_cast; ring
  simp only [h, exp_add, mul_left_comm]

/-- On the vertical line `Re λ = a` the two-sided Laplace transform is a Fourier transform:
`F(a + it) = 𝓕 f(-t / 2π)` for `f(θ) = Φ(θ) e^{aθ}`. No integrability is needed. -/
theorem fourierLaplace_add_mul_I_eq_fourier (Φ : ℝ → ℂ) (a t : ℝ) :
    fourierLaplace Φ (a + t * I) =
      𝓕 (fun θ : ℝ ↦ Φ θ * cexp (a * θ)) (-(t / (2 * π))) := by
  rw [fourierLaplace_def, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp only [smul_eq_mul]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-- **Inversion of the two-sided Laplace transform** on a vertical line: if the transform of `Φ`
converges absolutely at `a` and `t ↦ F(a + it)` is integrable, then
`Φ(θ) = (2π)⁻¹ ∫ F(a + it) e^{-(a + it)θ} dt` at every point `θ` where `Φ` is continuous. -/
theorem fourierLaplace_inversion {Φ : ℝ → ℂ} {a θ : ℝ} (hΦ : ContinuousAt Φ θ)
    (hi : Integrable fun θ : ℝ ↦ Φ θ * cexp (a * θ))
    (hF : Integrable fun t : ℝ ↦ fourierLaplace Φ (a + t * I)) :
    (2 * π)⁻¹ * ∫ t : ℝ, fourierLaplace Φ (a + t * I) * cexp (-(a + t * I) * θ) = Φ θ := by
  have h2π : -(2 * π) ≠ 0 := neg_ne_zero.2 Real.two_pi_pos.ne'
  -- the Fourier transform of `θ ↦ Φ(θ) e^{aθ}` is the transform on the line `Re λ = a`, read at
  -- `t = -2π ξ`
  have hFf (ξ : ℝ) : 𝓕 (fun θ : ℝ ↦ Φ θ * cexp (a * θ)) ξ =
      fourierLaplace Φ (a + ((-(2 * π) * ξ : ℝ) : ℂ) * I) := by
    rw [fourierLaplace_add_mul_I_eq_fourier]
    field_simp
  have hfi : Integrable (𝓕 fun θ : ℝ ↦ Φ θ * cexp (a * θ)) := by
    simpa only [← hFf] using hF.comp_mul_left' h2π
  have hcont : ContinuousAt (fun θ : ℝ ↦ Φ θ * cexp (a * θ)) θ := hΦ.mul (by fun_prop)
  have hinv := hi.fourierInv_fourier_eq hfi hcont
  rw [Real.fourierInv_eq'] at hinv
  -- substitute `t = -2π ξ` in the inversion integral
  have hpt (ξ : ℝ) : fourierLaplace Φ (a + ((-(2 * π) * ξ : ℝ) : ℂ) * I) *
      cexp (-(a + ((-(2 * π) * ξ : ℝ) : ℂ) * I) * θ) =
      cexp (-(a * θ)) * (cexp ((2 * π * inner ℝ ξ θ : ℝ) * I) •
        𝓕 (fun θ : ℝ ↦ Φ θ * cexp (a * θ)) ξ) := by
    rw [hFf, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, mul_comm (fourierLaplace _ _)]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  have hsub := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ fourierLaplace Φ (a + t * I) * cexp (-(a + t * I) * θ)) (-(2 * π))
  simp only [hpt, integral_const_mul, hinv, abs_inv, abs_neg, abs_of_pos Real.two_pi_pos] at hsub
  rw [← inv_smul_eq_iff₀ (inv_ne_zero Real.two_pi_pos.ne'), inv_inv, Complex.real_smul] at hsub
  rw [← hsub, mul_left_comm (cexp _) (Φ θ), ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    mul_one]
  push_cast
  field_simp

/-- For smooth `Φ` with compact support the two-sided Laplace transform is integrable along every
vertical line `Re λ = a`, so `TauCeti.fourierLaplace_inversion` applies to it. -/
theorem integrable_fourierLaplace_add_mul_I {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hc : HasCompactSupport Φ) (a : ℝ) :
    Integrable fun t : ℝ ↦ fourierLaplace Φ (a + t * I) := by
  have hsmooth : ContDiff ℝ ∞ fun θ : ℝ ↦ Φ θ * cexp (a * θ) :=
    hΦ.mul (contDiff_const.mul ofRealCLM.contDiff).cexp
  have hsupp : HasCompactSupport fun θ : ℝ ↦ Φ θ * cexp (a * θ) := hc.mul_right
  have h := (𝓕 (hsupp.toSchwartzMap hsmooth)).integrable (μ := volume)
  have hcoe : ⇑(hsupp.toSchwartzMap hsmooth) = fun θ : ℝ ↦ Φ θ * cexp (a * θ) :=
    funext fun θ ↦ by simp
  rw [SchwartzMap.fourier_coe, hcoe] at h
  refine (h.comp_mul_left' (R := -(2 * π)⁻¹) (by simp [Real.pi_ne_zero])).congr
    (.of_forall fun t ↦ ?_)
  simp only [fourierLaplace_add_mul_I_eq_fourier, neg_mul, inv_mul_eq_div]

end TauCeti
