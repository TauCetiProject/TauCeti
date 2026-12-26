/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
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

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §4.2.4 (1), p. 175.

The definition and the proof of the shift rule are adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), `SFVK/MotionGroups/Basic/Hyperbola.lean` and
`SFVK/MotionGroups/Hyperbola.lean`.
-/

public section

noncomputable section

open Complex MeasureTheory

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

end TauCeti
