/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Mellin transforms of derivatives

For a `C¹` function `f` with compact support not containing `0`, integration by parts on the
half-line gives `𝓜(f')(s) = -(s - 1) 𝓜f(s - 1)` (`mellin_deriv`), and so the Euler derivative
`x f'(x)` is diagonal: `𝓜(x f')(s) = -s 𝓜f(s)` (`mellin_mul_deriv`). The boundary terms vanish
because `f` vanishes near `0` and near `∞`; in logarithmic coordinates `x = e^{-u}` the function
`u ↦ f(e^{-u})` has compact support.

## Main results

* `TauCeti.mellin_deriv`: `𝓜(f')(s) = -(s - 1) 𝓜f(s - 1)`.
* `TauCeti.mellin_mul_deriv`: `𝓜(x f')(s) = -s 𝓜f(s)`.

Adapted from B. Braams, `lean-SFVK`, `SFVK/AffineHeisenberg/Affine.lean`
(<https://github.com/bjbraams/lean-SFVK>).
-/

public section

open Complex MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Mellin transform of a derivative.** For a `C¹` function `f` with compact support not
containing `0`, `𝓜(f')(s) = -(s - 1) 𝓜f(s - 1)` for every `s`. -/
theorem mellin_deriv {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hf0 : (0 : ℝ) ∉ tsupport f) (s : ℂ) :
    mellin (deriv f) s = -(s - 1) • mellin f (s - 1) := by
  let g : ℝ → E := fun u ↦ f (Real.exp (-u))
  have hg : ContDiff ℝ 1 g := hf.comp (Real.contDiff_exp.comp contDiff_neg)
  have hgc : HasCompactSupport g := by
    simpa only [g, Function.comp_def, Homeomorph.coe_neg] using
      (hfc.comp_exp hf0).comp_homeomorph (Homeomorph.neg ℝ)
  have hexp : ContDiff ℝ 1 fun u : ℝ ↦ cexp (-(s - 1) * u) :=
    (contDiff_const.mul ofRealCLM.contDiff).cexp
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℂ) (fun _ _ ↦ hexp.contDiffAt) hg hgc 1
  have hd (u : ℝ) : cexp (-(s - 1) * u) • deriv g u =
      -(cexp (-s * u) • deriv f (Real.exp (-u))) := by
    have hr : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-u)) u := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_neg u).exp
    have hfd := (hf.differentiable one_ne_zero (Real.exp (-u))).hasDerivAt.scomp u hr
    have he : cexp (-(s - 1) * u) * ((-Real.exp (-u) : ℝ) : ℂ) = -cexp (-s * u) := by
      rw [ofReal_neg, Complex.ofReal_exp, ofReal_neg, mul_neg, ← Complex.exp_add]
      ring_nf
    change cexp _ • deriv (f ∘ fun u : ℝ ↦ Real.exp (-u)) u = _
    rw [hfd.deriv, ← Complex.coe_smul, smul_smul, he, neg_smul]
  simp only [ContinuousLinearMap.lsmul_apply, fderiv_apply_one_eq_deriv, hd,
    (Complex.hasDerivAt_exp_mul_ofReal (-(s - 1)) _).deriv, mul_smul, integral_neg,
    integral_smul, neg_inj] at h
  rw [mellin_eq_integral_exp_smul, mellin_eq_integral_exp_smul]
  exact h

/-- **Mellin transform of the Euler derivative.** For a `C¹` function `f` with compact support
not containing `0`, `𝓜(x f'(x))(s) = -s 𝓜f(s)` for every `s`. -/
theorem mellin_mul_deriv {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hf0 : (0 : ℝ) ∉ tsupport f) (s : ℂ) :
    mellin (fun x ↦ (x : ℂ) • deriv f x) s = -s • mellin f s := by
  have h := mellin_cpow_smul (deriv f) s 1
  simp only [cpow_one] at h
  rw [h, mellin_deriv hf hfc hf0, add_sub_cancel_right]

end TauCeti
