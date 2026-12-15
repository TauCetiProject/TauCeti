/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Mellin transforms of derivatives

For a `C¹` function `f` with compact support not containing `0`, integration by parts on the
half-line gives `𝓜(f')(s) = -(s - 1) 𝓜f(s - 1)` (`mellin_deriv`), and so the Euler derivative
`x f'(x)` is diagonal: `𝓜(x f')(s) = -s 𝓜f(s)` (`mellin_mul_deriv`). The boundary terms vanish
because `f` vanishes near `0` and near `∞`; in logarithmic coordinates `x = e^{-u}` the integrand
is the derivative of a compactly supported `C¹` function, whose integral is `0`.

## Main results

* `HasCompactSupport.cexp_mul_smul_comp_exp_neg`: compact support in logarithmic coordinates.
* `TauCeti.mellin_deriv`: `𝓜(f')(s) = -(s - 1) 𝓜f(s - 1)`.
* `TauCeti.mellin_mul_deriv`: `𝓜(x f')(s) = -s 𝓜f(s)`.

Adapted from B. Braams, `lean-SFVK`, `SFVK/AffineHeisenberg/Affine.lean`
(<https://github.com/bjbraams/lean-SFVK>).
-/

public section

open Complex MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- In logarithmic coordinates `x = e^{-u}`, a function with compact support not containing `0`
becomes compactly supported: `u ↦ e^{cu} f(e^{-u})` has compact support for every `c`. -/
theorem _root_.HasCompactSupport.cexp_mul_smul_comp_exp_neg {F : Type*} [Zero F]
    [SMulZeroClass ℂ F] {f : ℝ → F} (hfc : HasCompactSupport f) (hf0 : (0 : ℝ) ∉ tsupport f)
    (c : ℂ) : HasCompactSupport fun u : ℝ ↦ cexp (c * u) • f (Real.exp (-u)) := by
  simpa only [Function.comp_def, Pi.smul_def', Homeomorph.coe_neg] using
    ((hfc.comp_exp hf0).comp_homeomorph (Homeomorph.neg ℝ)).smul_left
      (f := fun u : ℝ ↦ cexp (c * u))

/-- **Mellin transform of a derivative.** For a `C¹` function `f` with compact support not
containing `0`, `𝓜(f')(s) = -(s - 1) 𝓜f(s - 1)` for every `s`. -/
theorem mellin_deriv {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hf0 : (0 : ℝ) ∉ tsupport f) (s : ℂ) :
    mellin (deriv f) s = -(s - 1) • mellin f (s - 1) := by
  -- without completeness every Bochner integral, hence every Mellin transform, is `0`
  by_cases hE : CompleteSpace E
  swap
  · simp only [mellin, integral_of_not_completeSpace hE, smul_zero]
  -- in logarithmic coordinates `H u = e^{-(s-1)u} f(e^{-u})` is `C¹` with compact support
  set H : ℝ → E := fun u ↦ cexp (-(s - 1) * u) • f (Real.exp (-u)) with hH
  have hHc : HasCompactSupport H := hfc.cexp_mul_smul_comp_exp_neg hf0 _
  have hexp : ContDiff ℝ 1 fun u : ℝ ↦ cexp (-(s - 1) * u) :=
    (contDiff_const.mul ofRealCLM.contDiff).cexp
  have hHd : ContDiff ℝ 1 H := hexp.smul (hf.comp (Real.contDiff_exp.comp contDiff_neg))
  -- its derivative is `-(s-1) H u - e^{-su} f'(e^{-u})`
  have hd (u : ℝ) : deriv H u =
      -(s - 1) • H u - cexp (-s * u) • deriv f (Real.exp (-u)) := by
    have hl : HasDerivAt (fun u : ℝ ↦ cexp (-(s - 1) * u)) (cexp (-(s - 1) * u) * -(s - 1)) u := by
      simpa using (((hasDerivAt_id u).ofReal_comp).const_mul (-(s - 1))).cexp
    have hr : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-u)) u := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_neg u).exp
    have hfd := (hf.differentiable one_ne_zero (Real.exp (-u))).hasDerivAt.scomp u hr
    have hH' : HasDerivAt H (cexp (-(s - 1) * u) • (-Real.exp (-u)) • deriv f (Real.exp (-u)) +
        (cexp (-(s - 1) * u) * -(s - 1)) • f (Real.exp (-u))) u := hl.smul hfd
    -- the two exponentials combine: `e^{-(s-1)u} e^{-u} = e^{-su}`
    have he : cexp (-(s - 1) * u) * ((-Real.exp (-u) : ℝ) : ℂ) = -cexp (-s * u) := by
      rw [ofReal_neg, Complex.ofReal_exp, ofReal_neg, mul_neg, ← Complex.exp_add]
      ring_nf
    rw [hH'.deriv, hH, ← Complex.coe_smul, smul_smul, he]
    module
  have hHi : Integrable H := hHd.continuous.integrable_of_hasCompactSupport hHc
  have hDi : Integrable (deriv H) :=
    (hHd.continuous_deriv le_rfl).integrable_of_hasCompactSupport hHc.deriv
  have hint : ∫ u, deriv H u = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun u ↦ (hHd.differentiable one_ne_zero u).hasDerivAt) hDi hHi
  have hfun (u : ℝ) : cexp (-s * u) • deriv f (Real.exp (-u)) = -(s - 1) • H u - deriv H u := by
    rw [hd, sub_sub_cancel]
  rw [mellin_eq_integral_exp_smul, mellin_eq_integral_exp_smul]
  simp_rw [hfun]
  rw [integral_sub (f := fun u ↦ -(s - 1) • H u) (hHi.smul _) hDi, integral_smul, hint, sub_zero]

/-- **Mellin transform of the Euler derivative.** For a `C¹` function `f` with compact support
not containing `0`, `𝓜(x f'(x))(s) = -s 𝓜f(s)` for every `s`. -/
theorem mellin_mul_deriv {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hf0 : (0 : ℝ) ∉ tsupport f) (s : ℂ) :
    mellin (fun x ↦ (x : ℂ) • deriv f x) s = -s • mellin f s := by
  have h := mellin_cpow_smul (deriv f) s 1
  simp only [cpow_one] at h
  rw [h, mellin_deriv hf hfc hf0, add_sub_cancel_right]

end TauCeti
