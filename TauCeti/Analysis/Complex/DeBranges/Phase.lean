/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import TauCeti.Analysis.Complex.DeBranges.Kernel
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Calculus.LogDeriv.Symmetry
import TauCeti.Analysis.Contour.Argument.Deriv
import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# The phase of a Hermite–Biehler function

Let `E` be an entire function and `K` its de Branges kernel. On the real line write
`E(x) = |E(x)| e^{-iψ(x)}` with `ψ` continuous. Then `ψ` is differentiable where `E(x) ≠ 0`, with

`ψ'(x) = -Im (E'(x) / E(x)) = π K(x, x) / |E(x)|²`

(`TauCeti.hasDerivAt_phase`), and the quotient `θ = E# / E`, `E#(z) = conj (E (conj z))`, satisfies
`θ'(x) / θ(x) = 2i ψ'(x)` (`TauCeti.logDeriv_conj_comp_conj_div_ofReal`), so that
`|θ'(x)| = 2 |ψ'(x)|` (`TauCeti.norm_deriv_conj_comp_conj_div_ofReal`). At such a point
`θ(x) = conj (E(x)) / E(x) = e^{2iψ(x)}`, by `Complex.conj_div_eq_exp_of_eq_norm_mul_exp`.

If `E` is a Hermite–Biehler function, then `K(x, x) > 0` wherever `E(x) ≠ 0`, so `ψ'(x) > 0` there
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
  have hθ : logDeriv (fun z ↦ conj (E (conj z)) / E z) x =
      conj (logDeriv E x) - logDeriv E x := by
    simpa only [Function.comp_apply, logDeriv_conj_conj, conj_ofReal] using
      logDeriv_fun_div (f := conj ∘ E ∘ conj) (x : ℂ) (by simpa using hx) hx
        (differentiableAt_conj_conj_iff.2 (hE _)) (hE x)
  have hK := congrArg ((↑) : ℝ → ℂ) (neg_im_deriv_div_ofReal hE x)
  have hc := sub_conj (deriv E x / E x)
  rw [hθ, logDeriv_apply]
  push_cast at hK hc ⊢
  linear_combination 2 * I * hK - hc

/-- The modulus of the derivative of `θ = E# / E` on the real line:
`|θ'(x)| = 2 |π K(x, x) / |E(x)|²|`. If `E(x) = 0`, both sides are `0` by convention: either `E = 0`
or `θ` is not continuous at `x`. -/
theorem norm_deriv_conj_comp_conj_div_ofReal (hE : Differentiable ℂ E) (x : ℝ) :
    ‖deriv (fun z ↦ conj (E (conj z)) / E z) x‖ =
      |2 * (π * (deBrangesKernel E x x).re / ‖E x‖ ^ 2)| := by
  have h1 {y : ℝ} (hy : E y ≠ 0) : ‖conj (E (conj (y : ℂ))) / E y‖ = 1 := by simp [hy]
  by_cases hx : E x = 0
  · suffices deriv (fun z ↦ conj (E (conj z)) / E z) x = 0 by simp [this, hx]
    have hlim : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] x) (𝓝[≠] x) :=
      continuous_ofReal.continuousAt.tendsto_nhdsNE ofReal_injective
    by_cases hf : ∃ᶠ y : ℝ in 𝓝[≠] x, E y = 0
    · exact deriv_zero_of_frequently_const (c := 0)
        (hlim.frequently (hf.mono fun y hy ↦ by rw [hy, div_zero]))
    · refine deriv_zero_of_not_differentiableAt fun hd ↦ zero_ne_one (α := ℝ) ?_
      have h0 := hd.continuousAt.norm.tendsto.comp (hlim.mono_right nhdsWithin_le_nhds)
      rw [hx, div_zero, norm_zero] at h0
      exact tendsto_nhds_unique (h0.congr' ((not_frequently.1 hf).mono fun y hy ↦ h1 hy))
        tendsto_const_nhds
  · have h := congrArg norm (logDeriv_conj_comp_conj_div_ofReal hE x)
    rwa [logDeriv_apply, norm_div, h1 hx, div_one, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_eq_abs] at h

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

/-- **The derivative of the phase of a Hermite–Biehler function is positive**: if `E = |E| e^{-iψ}`
on the real line near `x`, with `ψ` continuous at `x`, and `E(x) ≠ 0`, then `ψ'(x) > 0`. -/
theorem deriv_phase_pos (hE : IsHermiteBiehler E) (hx : E x ≠ 0) (hψ : ContinuousAt ψ x)
    (h : ∀ᶠ y : ℝ in 𝓝 x, E y = ‖E y‖ * cexp (-(I * ψ y))) : 0 < deriv ψ x := by
  rw [(hasDerivAt_phase hE.differentiable hx hψ h).deriv]
  exact div_pos (mul_pos Real.pi_pos (hE.re_deBrangesKernel_self_pos hx))
    (pow_pos (norm_pos_iff.2 hx) 2)

end IsHermiteBiehler

end TauCeti
