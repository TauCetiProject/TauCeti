/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.MellinInversion
import TauCeti.Analysis.SpecialFunctions.Gaussian.Mellin

/-!
# The Gaussian Mellin weight

The *Gaussian Mellin weight* is the log-normal profile

`W_G(y) = (2√π)⁻¹ exp(−(log y)²/4)`, `y > 0`,

normalized so that its Mellin transform is exactly the entire Gaussian
`𝓜W_G(s) = ∫₀^∞ W_G(y) y^{s−1} dy = e^{s²}` for every `s ∈ ℂ`. Equivalently, `W_G` is the inverse
Mellin transform of `e^{s²}` along every vertical line,

`W_G(y) = (2πi)⁻¹ ∫_{(σ)} e^{s²} y^{−s} ds`.

This is the form in which the weight smooths arithmetic sums: inserting the inversion formula
into `∑ₙ aₙ W_G(n/Z)` and exchanging sum and integral, which is legitimate on a line where the
Dirichlet series `∑ₙ aₙ n^{−s}` converges absolutely, gives a Mellin–Barnes integral
`(2πi)⁻¹ ∫_{(σ)} e^{s²} Z^s ∑ₙ aₙ n^{−s} ds`. On the line `Re s = σ` the factor `e^{s²}` has
modulus `e^{σ² − t²}` (`TauCeti.norm_exp_ofReal_mul_sq`), which is what makes contour shifts
possible. The weight is positive on all of `(0, ∞)`, so it is not compactly supported there.

The value at `y ≤ 0` is junk (`Real.log` is even with `Real.log 0 = 0`) and is never read by the
Mellin transform.

## Main definitions

* `TauCeti.gaussianMellinWeight`: the weight `W_G`.

## Main results

* `TauCeti.hasMellin_gaussianMellinWeight`, `TauCeti.mellin_gaussianMellinWeight`: `W_G` is Mellin
  convergent everywhere, with `𝓜W_G(s) = e^{s²}`.
* `TauCeti.mellinInv_cexp_sq`: `W_G(y)` is the inverse Mellin transform of `e^{s²}` on every
  vertical line, for `y > 0`.
* `TauCeti.gaussianMellinWeight_exp`, `TauCeti.gaussianMellinWeight_pos`,
  `TauCeti.contDiffOn_gaussianMellinWeight`: the logarithmic form, positivity and smoothness on
  `y ≠ 0`.

## References

* OpenAI, *The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane `Re(s) > 7/8`*, preprint of
  30 September 2026, Lemma 4.6.
-/

public section

open Complex MeasureTheory Set
open scoped Real ContDiff

namespace TauCeti

/-- The **Gaussian Mellin weight** `W_G(y) = (2√π)⁻¹ exp(−(log y)²/4)`, whose Mellin transform is
`e^{s²}` (`TauCeti.mellin_gaussianMellinWeight`). Only its values on `y > 0` are meaningful; at
`y ≤ 0` it is evaluated with Mathlib's `Real.log`. -/
noncomputable def gaussianMellinWeight (y : ℝ) : ℝ :=
  (2 * √π)⁻¹ * Real.exp (-Real.log y ^ 2 / 4)

theorem gaussianMellinWeight_def (y : ℝ) :
    gaussianMellinWeight y = (2 * √π)⁻¹ * Real.exp (-Real.log y ^ 2 / 4) := (rfl)

/-- The logarithmic form of the Gaussian Mellin weight: `W_G(e^u) = (2√π)⁻¹ e^{−u²/4}`. -/
@[simp]
theorem gaussianMellinWeight_exp (u : ℝ) :
    gaussianMellinWeight (Real.exp u) = (2 * √π)⁻¹ * Real.exp (-u ^ 2 / 4) := by
  rw [gaussianMellinWeight_def, Real.log_exp]

theorem gaussianMellinWeight_pos (y : ℝ) : 0 < gaussianMellinWeight y := by
  rw [gaussianMellinWeight_def]
  positivity

/-- The Gaussian Mellin weight is smooth away from `0`, in particular on `(0, ∞)`. -/
theorem contDiffOn_gaussianMellinWeight :
    ContDiffOn ℝ ∞ gaussianMellinWeight {0}ᶜ := by
  have h : gaussianMellinWeight = fun y ↦ (2 * √π)⁻¹ * Real.exp (-Real.log y ^ 2 / 4) :=
    funext gaussianMellinWeight_def
  rw [h]
  exact contDiffOn_const.mul ((Real.contDiffOn_log.pow 2).neg.div_const 4).exp

/-- The complex form of the weight, as the log-normal profile `e^{−(log y)²/4}` scaled by
`(2√π)⁻¹`. -/
private theorem ofReal_gaussianMellinWeight (y : ℝ) :
    (gaussianMellinWeight y : ℂ) =
      (2 * √π : ℂ)⁻¹ • cexp (-(1 / 4) * Real.log y ^ 2) := by
  rw [gaussianMellinWeight_def, smul_eq_mul]
  push_cast
  ring_nf

/-- **The Mellin transform of the Gaussian Mellin weight.** For every `s ∈ ℂ`, `W_G` is Mellin
convergent at `s` and `𝓜W_G(s) = e^{s²}`. -/
theorem hasMellin_gaussianMellinWeight (s : ℂ) :
    HasMellin (fun y ↦ (gaussianMellinWeight y : ℂ)) s (cexp (s ^ 2)) := by
  have h := hasMellin_cexp_neg_mul_log_sq (a := 1 / 4) (by norm_num) s
  have hc := hasMellin_const_smul h.1 (2 * √π : ℂ)⁻¹
  -- The normalization: `(π / (1/4))^{1/2} = 2√π` cancels the factor `(2√π)⁻¹`.
  have hsqrt : ((π : ℂ) / (1 / 4)) ^ (1 / 2 : ℂ) = 2 * √π := by
    have h4 : (π : ℂ) / (1 / 4) = ((2 * √π) ^ 2 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
      push_cast
      ring
    have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h4, h2, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by positivity), ofReal_mul, ofReal_ofNat]
  rw [h.2, hsqrt, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul,
    show (4 : ℂ) * (1 / 4) = 1 by norm_num, div_one] at hc
  simpa only [ofReal_gaussianMellinWeight] using hc

/-- The Mellin transform of the Gaussian Mellin weight is `𝓜W_G(s) = e^{s²}`. -/
@[simp]
theorem mellin_gaussianMellinWeight (s : ℂ) :
    mellin (fun y ↦ (gaussianMellinWeight y : ℂ)) s = cexp (s ^ 2) :=
  (hasMellin_gaussianMellinWeight s).2

/-- The Gaussian Mellin weight is Mellin convergent at every `s ∈ ℂ`. -/
theorem mellinConvergent_gaussianMellinWeight (s : ℂ) :
    MellinConvergent (fun y ↦ (gaussianMellinWeight y : ℂ)) s :=
  (hasMellin_gaussianMellinWeight s).1

/-- **Mellin inversion for the Gaussian Mellin weight.** For every `σ ∈ ℝ` and `y > 0`,
`(2πi)⁻¹ ∫_{(σ)} e^{s²} y^{−s} ds = W_G(y)`. -/
theorem mellinInv_cexp_sq (σ : ℝ) {y : ℝ} (hy : 0 < y) :
    mellinInv σ (fun s ↦ cexp (s ^ 2)) y = gaussianMellinWeight y := by
  have hm : mellin (fun y ↦ (gaussianMellinWeight y : ℂ)) = fun s ↦ cexp (s ^ 2) :=
    funext mellin_gaussianMellinWeight
  have hcont : ContinuousAt (fun y ↦ (gaussianMellinWeight y : ℂ)) y :=
    continuous_ofReal.continuousAt.comp
      ((contDiffOn_gaussianMellinWeight.continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds hy.ne')))
  rw [← hm]
  exact mellinInv_mellin_eq σ _ hy (mellinConvergent_gaussianMellinWeight σ)
    (hm ▸ verticalIntegrable_cexp_sq σ) hcont

end TauCeti
