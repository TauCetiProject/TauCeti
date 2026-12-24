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

/-!
# The phase of a Hermite–Biehler function

Let `E` be a Hermite–Biehler function and `K` the reproducing kernel of its de Branges space. On
the real line write `E(x) = |E(x)| e^{-iψ(x)}` with `ψ` continuous. Then `ψ` is differentiable
where `E(x) ≠ 0`, with

`ψ'(x) = -Im (E'(x) / E(x)) = π K(x, x) / |E(x)|² > 0`

(`TauCeti.IsHermiteBiehler.hasDerivAt_phase`, `TauCeti.IsHermiteBiehler.deriv_phase_pos`), and the
quotient `θ = E# / E`, `E#(z) = conj (E (conj z))`, satisfies `θ(x) = e^{2iψ(x)}` and
`θ'(x) / θ(x) = 2i ψ'(x)` (`TauCeti.conj_div_eq_cexp_of_eq_norm_mul_cexp`,
`TauCeti.logDeriv_conj_div_ofReal`).

The diagonal value `K(x, x)` is positive because `K(x, x) = ‖K_x‖²`, and the kernel function `K_i`
does not vanish at `x`, since `|E(i)| > |E#(i)|` while `|E(x)| = |E#(x)|`.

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

/-- The diagonal of the de Branges kernel on the real line: `K(x, x) = -Im (E'(x) conj (E(x))) / π`.
-/
theorem deBrangesKernel_ofReal_self (hE : Differentiable ℂ E) (x : ℝ) :
    deBrangesKernel E x x = (-(deriv E x * conj (E x)).im / π : ℝ) := by
  have h := deBrangesKernel_conj_self hE x
  rw [conj_ofReal] at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 := sub_conj (deriv E x * conj (E x))
  rw [map_mul, conj_conj] at h1
  rw [h]
  push_cast at h1 ⊢
  field_simp
  linear_combination -h1

/-- On the real line, `-Im (E' / E) = π K(x, x) / |E(x)|²`. -/
theorem neg_im_deriv_div_ofReal (hE : Differentiable ℂ E) (x : ℝ) :
    -(deriv E x / E x).im = π * (deBrangesKernel E x x).re / ‖E x‖ ^ 2 := by
  rw [deBrangesKernel_ofReal_self hE, ofReal_re, mul_div_cancel₀ _ Real.pi_ne_zero, neg_div,
    div_eq_mul_inv, inv_def, ← mul_assoc, im_mul_ofReal, normSq_eq_norm_sq, div_eq_mul_inv]

/-- The derivative of the quotient `E# / E` on the real line:
`θ'(x) / θ(x) = 2i · π K(x, x) / |E(x)|²`. -/
theorem logDeriv_conj_div_ofReal (hE : Differentiable ℂ E) (x : ℝ) :
    logDeriv (fun z ↦ conj (E (conj z)) / E z) x =
      (2 * (π * (deBrangesKernel E x x).re / ‖E x‖ ^ 2) : ℝ) * I := by
  by_cases hx : E x = 0
  · simp [logDeriv_apply, hx]
  have h1 : HasDerivAt (fun z ↦ conj (E (conj z))) (conj (deriv E x)) x := by
    have h := (hE (conj (x : ℂ))).hasDerivAt.conj_conj
    rw [conj_conj, conj_ofReal] at h
    simpa [Function.comp_def] using h
  have hx' : conj (E x) ≠ 0 := (map_ne_zero _).2 hx
  rw [logDeriv_fun_div _ (by simpa using hx') hx h1.differentiableAt (hE x), logDeriv_apply,
    logDeriv_apply, h1.deriv, conj_ofReal, ← map_div₀, ← neg_im_deriv_div_ofReal hE,
    ← neg_sub, sub_conj]
  push_cast
  ring

/-- If `E(x) = |E(x)| e^{-iψ(x)}` and `E(x) ≠ 0`, then the quotient `E# / E` is `e^{2iψ(x)}` at the
real point `x`. -/
theorem conj_div_eq_cexp_of_eq_norm_mul_cexp (hx : E x ≠ 0)
    (h : E x = ‖E x‖ * cexp (-(I * ψ x))) :
    conj (E (conj (x : ℂ))) / E x = cexp (2 * I * ψ x) := by
  have hn : (‖E x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  rw [conj_ofReal, h, map_mul, conj_ofReal, ← exp_conj, mul_div_mul_left _ _ hn, ← exp_sub]
  congr 1
  simp
  ring

namespace IsHermiteBiehler

/-- The diagonal value `K(x, x)` of the de Branges kernel is positive at a real point where `E`
does not vanish. -/
theorem re_deBrangesKernel_self_pos (hE : IsHermiteBiehler E) (hx : E x ≠ 0) :
    0 < (deBrangesKernel E x x).re := by
  have : Fact (IsHermiteBiehler E) := ⟨hE⟩
  -- The kernel function at `i` does not vanish at `x`.
  have hne : (x : ℂ) ≠ conj I := fun h ↦ by simpa using congrArg im h
  have hK : deBrangesKernel E I x ≠ 0 := by
    rw [deBrangesKernel_of_ne hne]
    refine div_ne_zero (fun h ↦ ?_) (mul_ne_zero two_pi_I_ne_zero (sub_ne_zero.2 hne.symm))
    have h1 := congrArg norm (sub_eq_zero.1 h)
    rw [conj_ofReal, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj,
      mul_right_inj' (norm_ne_zero_iff.2 hx)] at h1
    exact (hE.norm_lt (z := I) (by simp)).ne' h1
  have hk : RKHS.kerFun (DeBrangesSpace E) (x : ℂ) 1 ≠ 0 := fun h ↦ by
    have h1 := DeBrangesSpace.toFun_kerFun_one (E := E) (x : ℂ)
    rw [h] at h1
    have h2 : deBrangesKernel E x I = 0 := by simpa using (congrFun h1 I).symm
    exact hK (by rw [← deBrangesKernel_conj_symm hE.differentiable, h2, map_zero])
  rw [← DeBrangesSpace.norm_kerFun_one_sq, ofReal_re]
  exact pow_pos (norm_pos_iff.2 hk) 2

/-- **The derivative of the phase of a Hermite–Biehler function.** If `E = |E| e^{-iψ}` on the real
line near `x`, with `ψ` continuous at `x`, and `E(x) ≠ 0`, then `ψ'(x) = π K(x, x) / |E(x)|²`, with
`K` the reproducing kernel of the de Branges space of `E`. -/
theorem hasDerivAt_phase (hE : IsHermiteBiehler E) (hx : E x ≠ 0) (hψ : ContinuousAt ψ x)
    (h : ∀ᶠ y : ℝ in 𝓝 x, E y = ‖E y‖ * cexp (-(I * ψ y))) :
    HasDerivAt ψ (π * (deBrangesKernel E x x).re / ‖E x‖ ^ 2) x := by
  have h1 := (hE.differentiable x).hasDerivAt.comp_ofReal.of_eq_norm_mul_cexp
    (φ := fun y ↦ -ψ y) hx hψ.neg (h.mono fun y hy ↦ by simpa using hy)
  simpa [← neg_im_deriv_div_ofReal hE.differentiable, Pi.neg_def] using h1.neg

/-- **The phase of a Hermite–Biehler function is increasing**: if `E = |E| e^{-iψ}` on the real line
near `x`, with `ψ` continuous at `x`, and `E(x) ≠ 0`, then `ψ'(x) > 0`. -/
theorem deriv_phase_pos (hE : IsHermiteBiehler E) (hx : E x ≠ 0) (hψ : ContinuousAt ψ x)
    (h : ∀ᶠ y : ℝ in 𝓝 x, E y = ‖E y‖ * cexp (-(I * ψ y))) : 0 < deriv ψ x := by
  rw [(hE.hasDerivAt_phase hx hψ h).deriv]
  exact div_pos (mul_pos Real.pi_pos (hE.re_deBrangesKernel_self_pos hx))
    (pow_pos (norm_pos_iff.2 hx) 2)

end IsHermiteBiehler

end TauCeti
