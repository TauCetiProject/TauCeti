/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Integral.Dilation

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Fisher information of a density

For a function `p : F → ℝ` on a real inner product space `F` with a reference measure `volume`,
the *location Fisher information* is

`J(p) = ∫⁻ y, ‖∇p(y)‖² / p(y)`,

valued in `[0, ∞]`. For a positive differentiable probability density `p`, it is the second
moment `∫ ‖∇ log p‖² p` of the score `∇ log p` of the law with density `p`; on the line it is the
Fisher information at `θ = 0` of the location family `p(· - θ)`. This is a different object from
`TauCeti.fisherInformation`, the Fisher information of a real-parameter family of laws.

The definition is meant for positive differentiable densities. On other functions the junk values
of `gradient` and of division make it meaningless: the indicator function of `[0, 1]` gets the
value `0`, although the uniform law on `[0, 1]` has infinite Fisher information in the sense of
absolutely continuous densities.

The Fisher information is the derivative of the differential entropy along the heat flow
(de Bruijn's identity), and Stam's inequality for it is the core of Stam's proof of the entropy
power inequality.

## Main definitions

* `TauCeti.locationFisherInformation p`: the Fisher information `∫⁻ ‖∇p‖² / p` of `p`.

## Main results

* `TauCeti.locationFisherInformation_eq_lintegral_gradient_log`: for a differentiable `p`, the
  Fisher information is the second moment `∫⁻ ‖∇ log p‖²` of the score against the measure with
  density `p`.
* `TauCeti.locationFisherInformation_const_mul`: `J(k p) = k J(p)` for `k ≥ 0`.
* `TauCeti.locationFisherInformation_comp_smul`: `J(p(a • ·)) = a² |a|⁻ⁿ J(p)` on a space of
  dimension `n` with an additive Haar measure.

## References

* A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and
  Shannon*, Information and Control **2** (1959), 101–112.
* O. Rioul, *Information theoretic proofs of entropy power inequalities*, IEEE Trans. Inform.
  Theory **57** (2011), 33–55, arXiv:0704.1751v2, equations (13) and (14), p. 8.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal Gradient

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasureSpace F]

/-- The **location Fisher information** `J(p) = ∫⁻ ‖∇p(y)‖² / p(y) dy` of a function `p`, in
`[0, ∞]`. It is meant for positive differentiable densities, for which it is the second moment of
the score `∇ log p` (`TauCeti.locationFisherInformation_eq_lintegral_gradient_log`); on other
functions the junk values of `gradient` and of division make it meaningless. -/
def locationFisherInformation (p : F → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (‖∇ p y‖ ^ 2 / p y)

/-- The defining formula of the location Fisher information. -/
theorem locationFisherInformation_def (p : F → ℝ) :
    locationFisherInformation p = ∫⁻ y, ENNReal.ofReal (‖∇ p y‖ ^ 2 / p y) :=
  (rfl)

/-- **The score form of the Fisher information.** For a differentiable `p`, the Fisher information
is the second moment of the score `∇ log p` against the measure with density `p`:
`J(p) = ∫⁻ ‖∇ log p‖² p`. Where `p ≤ 0` both integrands vanish, so no positivity is needed. -/
theorem locationFisherInformation_eq_lintegral_gradient_log [BorelSpace F] {p : F → ℝ}
    (hp : Differentiable ℝ p) :
    locationFisherInformation p =
      ∫⁻ y, ‖∇ (fun y ↦ Real.log (p y)) y‖ₑ ^ 2
        ∂volume.withDensity fun y ↦ ENNReal.ofReal (p y) := by
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _
    hp.continuous.measurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    locationFisherInformation_def]
  refine lintegral_congr fun y ↦ ?_
  rw [Pi.mul_apply]
  rcases le_or_gt (p y) 0 with hy | hy
  · rw [ENNReal.ofReal_of_nonpos hy, zero_mul,
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hy)]
  have hlog : HasGradientAt (fun y ↦ Real.log (p y)) ((p y)⁻¹ • ∇ p y) y := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hp y).hasGradientAt.hasFDerivAt.log hy.ne'
  rw [hlog.gradient, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul hy.le, norm_smul, norm_inv, Real.norm_of_nonneg hy.le]
  congr 1
  field_simp

/-- **Homogeneity of the Fisher information:** `J(k p) = k J(p)` for `k ≥ 0`. -/
theorem locationFisherInformation_const_mul {k : ℝ} (hk : 0 ≤ k) (p : F → ℝ) :
    locationFisherInformation (fun y ↦ k * p y) =
      ENNReal.ofReal k * locationFisherInformation p := by
  have hkp : (fun y ↦ k * p y) = k • p := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul]
  have hg (y : F) : ∇ (fun y ↦ k * p y) y = k • ∇ p y := by
    simp only [hkp, gradient, fderiv_const_smul_field, Pi.smul_apply, map_smul]
  have hint (y : F) : ENNReal.ofReal (‖∇ (fun y ↦ k * p y) y‖ ^ 2 / (k * p y)) =
      ENNReal.ofReal k * ENNReal.ofReal (‖∇ p y‖ ^ 2 / p y) := by
    rw [hg, ← ENNReal.ofReal_mul hk, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · congr 1
      field_simp
  simp_rw [locationFisherInformation_def, hint]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **Dilation of the Fisher information.** On a space of dimension `n` with an additive Haar
measure, `J(p(a • ·)) = a² |a|⁻ⁿ J(p)`. For `a = 0` both sides vanish. -/
theorem locationFisherInformation_comp_smul [BorelSpace F] [FiniteDimensional ℝ F]
    [(volume : Measure F).IsAddHaarMeasure] (p : F → ℝ) (a : ℝ) :
    locationFisherInformation (fun y ↦ p (a • y)) =
      ENNReal.ofReal (a ^ 2 * |(a ^ finrank ℝ F)⁻¹|) * locationFisherInformation p := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [locationFisherInformation_def]
  have hg (y : F) : ∇ (fun y ↦ p (a • y)) y = a • ∇ p (a • y) := by
    simp only [gradient, fderiv_comp_smul, map_smul]
  have hint (y : F) : ENNReal.ofReal (‖∇ (fun y ↦ p (a • y)) y‖ ^ 2 / p (a • y)) =
      ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (‖∇ p (a • y)‖ ^ 2 / p (a • y)) := by
    rw [hg, ← ENNReal.ofReal_mul (sq_nonneg a), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      mul_div_assoc]
  simp_rw [locationFisherInformation_def, hint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_smul volume (fun y ↦ ENNReal.ofReal (‖∇ p y‖ ^ 2 / p y)) ha,
    ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg a)]

end TauCeti
