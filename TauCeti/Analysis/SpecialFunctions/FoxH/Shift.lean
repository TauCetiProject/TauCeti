/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.FoxH.Contour
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables

/-!
# Shift of the parameters of the Fox `H`-function

The substitution `s ↦ s + σ` in the Mellin–Barnes integral of a Fox `H`-function corresponds to an
operation on its parameters: the *shift* `TauCeti.FoxHParams.shift` by `σ ∈ ℂ` replaces every pair
`(a, α)` by `(a + α σ, α)`. The kernel becomes `K(s + σ)`.

In the logarithmic variable `w`, the identity for the function holds for separated
parameters in the open strip `|Im w| < π Δ / 2`. For the contour integral on a given vertical line,
with its residue corrections, it holds for all parameters and all `w`, the line being moved by
`Re σ`.

## Main results

* `TauCeti.FoxHParams.residue_foxHIntegrand_shift`: translation of the integrand's residues.
* `TauCeti.FoxHParams.foxHContour_shift`: the formula for the corrected contour integral on a
  vertical line.
* `TauCeti.FoxHParams.cexp_mul_foxHLog`: the shift formula `e^{σ w} H(w | P) = H(w | P.shift σ)`.

## References

* A. P. Prudnikov, Yu. A. Brychkov, O. I. Marichev, *Integrals and Series*, vol. 3, Gordon and
  Breach, 1990, 8.2.2.15, p. 619 (for the Meijer `G`-function).
* S. B. Yakubovich, Yu. F. Luchko, *The Hypergeometric Approach to Integral Transforms and
  Convolutions*, Kluwer, 1994, (1.48)–(1.49), p. 7.
-/

public section

noncomputable section

open Complex Set MeasureTheory
open scoped Real

namespace TauCeti.FoxHParams

variable (P : FoxHParams) (σ : ℂ)

/-! ### The contour integral -/

/-- The residue of the shifted integrand at `p` is `e^{σ w}` times the original residue at
`p + σ`. -/
theorem residue_foxHIntegrand_shift (w p : ℂ) :
    Contour.residue ((P.shift σ).foxHIntegrand w) p =
      cexp (σ * w) * Contour.residue (P.foxHIntegrand w) (p + σ) := by
  rw [funext (P.foxHIntegrand_shift σ w), Contour.residue_const_mul,
    Contour.residue_comp_add_const]

/-- **Shift on a vertical line.** The corrected contour integral of the shifted parameters on the
line `Re s = c` is `e^{σ w}` times that of `P` on the line `Re s = c + Re σ`. This holds for all
parameters and all `w`: if one of the two integrands is not integrable on its line, neither is the
other. -/
theorem foxHContour_shift (c : ℝ) (w : ℂ) :
    (P.shift σ).foxHContour c w = cexp (σ * w) * P.foxHContour (c + σ.re) w := by
  have hint : ∫ t : ℝ, (P.shift σ).foxHIntegrand w (c + t * I) =
      cexp (σ * w) * ∫ t : ℝ, P.foxHIntegrand w ((c + σ.re : ℝ) + t * I) := by
    rw [← integral_add_right_eq_self (fun t : ℝ => P.foxHIntegrand w (_ + t * I)) σ.im,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    have h : (c : ℂ) + t * I + σ = ((c + σ.re : ℝ) : ℂ) + ((t + σ.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    simp only [foxHIntegrand_shift, h]
  have hsum {S T : Set ℂ} (h : ∀ s, s ∈ S ↔ s + σ ∈ T) :
      ∑ᶠ s ∈ S, Contour.residue ((P.shift σ).foxHIntegrand w) s =
        cexp (σ * w) * ∑ᶠ s ∈ T, Contour.residue (P.foxHIntegrand w) s := by
    simp only [residue_foxHIntegrand_shift, h, ← smul_eq_mul, ← smul_finsum]
    exact congrArg _ (finsum_comp_equiv (Equiv.addRight σ)
      (f := fun s => ∑ᶠ _ : s ∈ T, Contour.residue (P.foxHIntegrand w) s))
  rw [foxHContour_def, foxHContour_def, hint,
    hsum (T := P.leftPoles ∩ {s | c + σ.re < s.re}) (by simp),
    hsum (T := P.rightPoles ∩ {s | s.re < c + σ.re}) (by simp)]
  ring

/-! ### The Fox `H`-function -/

variable {P} {w : ℂ}

/-- **Shift formula for the Fox `H`-function.** For separated parameters, `|Im w| < π Δ / 2` and
`σ ∈ ℂ`, `e^{σ w} H(w | P) = H(w | P.shift σ)`. -/
theorem cexp_mul_foxHLog (hP : P.Separated) (hw : |w.im| < π / 2 * P.delta) (σ : ℂ) :
    cexp (σ * w) * P.foxHLog w = (P.shift σ).foxHLog w := by
  rw [foxHLog_def (P.shift σ), foxHContour_shift, (foxHLog_eq_foxHContour hP hw
    ((P.lineAvoidsPoles_shift σ).1 (P.shift σ).lineAvoidsPoles_foxHAbscissa)).2]

end TauCeti.FoxHParams
