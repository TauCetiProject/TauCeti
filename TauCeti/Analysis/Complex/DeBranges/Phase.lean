/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import TauCeti.Analysis.Complex.DeBranges.Kernel
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Contour.Argument.Deriv
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# The phase of a Hermite–Biehler function

Let `E` be an entire function and `K` its de Branges kernel. On the real line write
`E(x) = |E(x)| e^{-iψ(x)}` with `ψ` continuous. Then `ψ` is differentiable where `E(x) ≠ 0`, with

`ψ'(x) = -Im (E'(x) / E(x)) = π K(x, x) / |E(x)|²`

(`TauCeti.hasDerivAt_phase`), and the quotient `θ = E# / E`, `E#(z) = conj (E (conj z))`, satisfies
`θ(x) = e^{2iψ(x)}` and `θ'(x) / θ(x) = 2i ψ'(x)`
(`TauCeti.conj_comp_conj_div_eq_exp_of_eq_norm_mul_exp`,
`TauCeti.logDeriv_conj_comp_conj_div_ofReal`).

If `E` is a Hermite–Biehler function, then `K(x, x) > 0`, so `ψ'(x) > 0`
(`TauCeti.IsHermiteBiehler.deriv_phase_pos`).

## References

* L. de Branges, *Hilbert spaces of entire functions*, Prentice–Hall, 1968, §19.
* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793.
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate Real

namespace TauCeti

variable {E : ℂ → ℂ} {ψ : ℝ → ℝ} {x : ℝ}

/-- On the real line, `-Im (E' / E) = π K(x, x) / |E(x)|²`. -/
theorem neg_im_deriv_div_ofReal (hE : Differentiable ℂ E) (x : ℝ) :
    -(deriv E x / E x).im = π * (deBrangesKernel E x x).re / ‖E x‖ ^ 2 := by
  rw [deBrangesKernel_ofReal_self hE, ofReal_re, div_im, mul_im, conj_re, conj_im,
    normSq_eq_norm_sq]
  field_simp
  ring

/-- The derivative of the quotient `E# / E` on the real line:
`θ'(x) / θ(x) = 2i · π K(x, x) / |E(x)|²`. -/
theorem logDeriv_conj_comp_conj_div_ofReal (hE : Differentiable ℂ E) (x : ℝ) :
    logDeriv (fun z ↦ conj (E (conj z)) / E z) x =
      (2 * (π * (deBrangesKernel E x x).re / ‖E x‖ ^ 2) : ℝ) * I := by
  by_cases hx : E x = 0
  · simp [logDeriv_apply, hx]
  have h1 : HasDerivAt (fun z ↦ conj (E (conj z))) (conj (deriv E x)) x := by
    have h := (hE (conj (x : ℂ))).hasDerivAt.conj_conj
    rw [conj_conj, conj_ofReal] at h
    simpa [Function.comp_def] using h
  have hx' : conj (E x) ≠ 0 := (map_ne_zero _).2 hx
  have hθ : logDeriv (fun z ↦ conj (E (conj z)) / E z) x =
      conj (deriv E x / E x) - deriv E x / E x := by
    rw [logDeriv_fun_div _ (by simpa using hx') hx h1.differentiableAt (hE x)]
    simp only [logDeriv_apply, h1.deriv, conj_ofReal, map_div₀]
  have hK := congrArg ((↑) : ℝ → ℂ) (neg_im_deriv_div_ofReal hE x)
  have hc := sub_conj (deriv E x / E x)
  rw [hθ]
  push_cast at hK hc ⊢
  linear_combination 2 * I * hK - hc

/-- If `E(x) = |E(x)| e^{-iψ(x)}` and `E(x) ≠ 0`, then the quotient `E# / E` is `e^{2iψ(x)}` at the
real point `x`. -/
theorem conj_comp_conj_div_eq_exp_of_eq_norm_mul_exp (hx : E x ≠ 0)
    (h : E x = ‖E x‖ * cexp (-(I * ψ x))) :
    conj (E (conj (x : ℂ))) / E x = cexp (2 * I * ψ x) := by
  rw [conj_ofReal, Complex.conj_div_eq_exp_of_eq_norm_mul_exp hx (θ := -ψ x) (by simpa using h)]
  congr 1
  push_cast
  ring

/-- **The derivative of the phase of an entire function.** If `E` is entire, `E = |E| e^{-iψ}` on
the real line near `x`, with `ψ` continuous at `x`, and `E(x) ≠ 0`, then
`ψ'(x) = π K(x, x) / |E(x)|²`, with `K` the de Branges kernel of `E`. -/
theorem hasDerivAt_phase (hE : Differentiable ℂ E) (hx : E x ≠ 0) (hψ : ContinuousAt ψ x)
    (h : ∀ᶠ y : ℝ in 𝓝 x, E y = ‖E y‖ * cexp (-(I * ψ y))) :
    HasDerivAt ψ (π * (deBrangesKernel E x x).re / ‖E x‖ ^ 2) x := by
  have h1 := (hE x).hasDerivAt.comp_ofReal.of_eq_norm_mul_exp
    (φ := fun y ↦ -ψ y) hx hψ.neg (h.mono fun y hy ↦ by simpa using hy)
  simpa [← neg_im_deriv_div_ofReal hE, Pi.neg_def] using h1.neg

namespace IsHermiteBiehler

/-- **The phase of a Hermite–Biehler function is increasing**: if `E = |E| e^{-iψ}` on the real line
near `x`, with `ψ` continuous at `x`, and `E(x) ≠ 0`, then `ψ'(x) > 0`. -/
theorem deriv_phase_pos (hE : IsHermiteBiehler E) (hx : E x ≠ 0) (hψ : ContinuousAt ψ x)
    (h : ∀ᶠ y : ℝ in 𝓝 x, E y = ‖E y‖ * cexp (-(I * ψ y))) : 0 < deriv ψ x := by
  rw [(hasDerivAt_phase hE.differentiable hx hψ h).deriv]
  exact div_pos (mul_pos Real.pi_pos (hE.re_deBrangesKernel_self_pos hx))
    (pow_pos (norm_pos_iff.2 hx) 2)

end IsHermiteBiehler

end TauCeti
