/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.FoxH.Contour
public import Mathlib.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.TransformSideInversion
import TauCeti.Analysis.SpecialFunctions.FoxH.Vertical

/-!
# The Mellin transform of the Fox H-function

Let `w₀` satisfy `|Im w₀| < π Δ / 2`, and suppose that some vertical line has all left poles
strictly to its left and all right poles strictly to its right. Then the function `x ↦ H(e^{w₀} x)`
of `x > 0` is the inverse Mellin transform of `s ↦ e^{-s w₀} K(s)` along that line
(`TauCeti.FoxHParams.foxHLog_add_log_eq_mellinInv`). Conversely, its Mellin transform converges
absolutely on the whole strip between the two families of poles and equals `e^{-s w₀} K(s)` there
(`TauCeti.FoxHParams.hasMellin_foxHLog_add_log`). For `w₀ = 0` this says that the kernel `K` is the
Mellin transform of the Fox `H`-function on the positive half-line.

The transform is what makes Mellin convolutions of Fox `H`-functions computable: it turns them
into products of kernels.

## References

* A. P. Prudnikov, Yu. A. Brychkov and O. I. Marichev, *Integrals and Series*, vol. 3,
  8.3.1.1, p. 626.
* S. B. Yakubovich and Yu. F. Luchko, *The Hypergeometric Approach to Integral Transforms and
  Convolutions*, (1.50), p. 7.
-/

public section

noncomputable section

open Complex Filter Set
open scoped Real

namespace TauCeti.FoxHParams

variable {P : FoxHParams} {w₀ : ℂ}

/-- If `|Im w₀| < π Δ / 2`, then along a line strictly between the two families of poles the Fox
`H`-function of `e^{w₀} x`, `x > 0`, is the inverse Mellin transform of `s ↦ K(s) e^{-s w₀}`. -/
theorem foxHLog_add_log_eq_mellinInv (hw₀ : |w₀.im| < π / 2 * P.delta) {c : ℝ}
    (hl : ∀ p ∈ P.leftPoles, p.re < c) (hr : ∀ p ∈ P.rightPoles, c < p.re) {x : ℝ} (hx : 0 < x) :
    P.foxHLog (w₀ + Real.log x) = mellinInv c (P.foxHIntegrand w₀) x := by
  rw [foxHLog_eq_integral (by simpa using hw₀) hl hr, mellinInv, real_smul]
  push_cast
  rw [one_div]
  congr 2 with t
  rw [foxHIntegrand_def, foxHIntegrand_def, smul_eq_mul, mul_left_comm,
    cpow_def_of_ne_zero (ofReal_ne_zero.2 hx.ne'), ← Complex.exp_add, ofReal_log hx.le]
  congr 2
  ring

/-- **The Mellin transform of the Fox `H`-function.** If `|Im w₀| < π Δ / 2` and `Re s` lies
strictly between the real parts of the left poles and those of the right poles, then the Mellin
transform of `x ↦ H(e^{w₀} x)` converges absolutely at `s` and equals `e^{-s w₀} K(s)`. -/
theorem hasMellin_foxHLog_add_log (hw₀ : |w₀.im| < π / 2 * P.delta) {s : ℂ}
    (hl : ∀ p ∈ P.leftPoles, p.re < s.re) (hr : ∀ p ∈ P.rightPoles, s.re < p.re) :
    HasMellin (fun x : ℝ => P.foxHLog (w₀ + Real.log x)) s
      (cexp (-(s * w₀)) * P.foxHKernel s) := by
  -- The gap between the poles contains an open strip `a < Re z < b` around `Re s`.
  obtain ⟨a, has, ha⟩ := exists_lt_forall_leftPoles_re_lt hl
  obtain ⟨b, hsb, hb⟩ := exists_gt_forall_rightPoles_lt_re hr
  have hav {σ : ℝ} (hσ : σ ∈ Ioo a b) : P.LineAvoidsPoles σ :=
    lineAvoidsPoles_of_forall_re_lt (fun p hp => (ha p hp).trans hσ.1)
      fun p hp => hσ.2.trans (hb p hp)
  have h := (hasMellin_mellinInv (F := P.foxHIntegrand w₀) ⟨has, hsb⟩
    (fun z hz => (differentiableAt_foxHIntegrand w₀ fun hp =>
      lineAvoidsPoles_iff.mp (hav hz) z hp rfl).differentiableWithinAt)
    (fun α β _ => tendsto_prod_principal_iff.mp (tendsto_foxHIntegrand_vertical hw₀ α β))
    fun σ hσ => integrable_foxHIntegrand_line hw₀ (hav hσ)).2 s ⟨has, hsb⟩
  rw [mul_comm, ← foxHIntegrand_def]
  exact (hasMellin_congr fun x hx => foxHLog_add_log_eq_mellinInv hw₀ hl hr hx).mpr h

end TauCeti.FoxHParams
