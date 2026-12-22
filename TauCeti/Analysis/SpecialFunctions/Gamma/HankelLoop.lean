/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation

/-!
# Hankel's loop integral for `1/Γ` at a fixed radius

Hankel's integral `1/Γ(z) = (2πi)⁻¹ ∫_{−∞}^{(0+)} e^t t^{−z} dt` (DLMF 5.9.2) runs along the
lower side of the negative real axis (`ph t = −π`) from `−∞` to `−ε`, counterclockwise around the
circle `|t| = ε`, and back to `−∞` along the upper side (`ph t = π`), with `t^{−z}` principal on
the positive axis and continuous along the path. Written out at a fixed radius `ε > 0`, the two
banks of the cut combine into one ray integral and the loop becomes

`1/Γ(z) = (sin πz/π) ∫_ε^∞ e^{−r} r^{−z} dr + (ε^{1−z}/2π) ∫_{−π}^{π} exp(ε e^{iθ} + i(1 − z)θ) dθ`,

for every complex `z` (Mathlib's `(Gamma z)⁻¹`, which vanishes at the poles `z = 0, −1, −2, …`)
and every `ε > 0`. In particular the right side does not depend on `ε`.

## Main results

* `Complex.inv_Gamma_eq_hankel`: the ray integral converges, and the fixed-radius Hankel formula
  holds, for every `z ∈ ℂ` and every `ε > 0`.

## Implementation notes

The ray integral is the upper incomplete Gamma function `Γ(1 − z, ε)`
(`Complex.upperIncompleteGamma_ofReal`). On the circle, `θ ↦ Γ(1 − z, e^{log ε + iθ + iπ})`,
continued to the logarithmic plane by `Complex.upperIncompleteGammaLog`, is a primitive of the
integrand up to a constant factor (DLMF 8.8.13). The difference of its values at `θ = ±π` is
evaluated by the jump of the continuation across the cut, DLMF 8.2.10
(`Complex.exp_mul_upperIncompleteGammaLog_add_pi_mul_I_sub`), which contains `1/Γ(z)` for every
`z`, including the poles of `Γ`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 2, §1.7, pp. 37–38.
* R. Remmert, *Classical Topics in Complex Function Theory*, Ch. 2, §3.4, pp. 53–55.
* N. M. Temme, *Special Functions*, (3.6), p. 48.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §12.22, p. 244.
* NIST Digital Library of Mathematical Functions, equation 5.9.2,
  <https://dlmf.nist.gov/5.9.E2>.

The proof is adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Gamma/HankelAndPrymConvergence.lean` (`inv_Gamma_eq_hankel_fixed_radius`,
`HankelContour.hasDerivAt_upperIncompleteGammaOnLog_circle`,
`HankelContour.integral_circle_eq_upperIncompleteGammaOnLog`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace Complex

/-- On the circle of radius `ε`, `θ ↦ Γ(1 − z, e^{log ε + iθ + iπ})` on the logarithmic plane is a
primitive of `−i e^{iπ(1 − z)} ε^{1−z} exp(ε e^{iθ} + i(1 − z)θ)`. -/
private theorem hasDerivAt_upperIncompleteGammaLog_hankelCircle (z : ℂ) {ε : ℝ} (hε : 0 < ε)
    (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => upperIncompleteGammaLog (1 - z) (Real.log ε + θ * I + π * I))
      (-(I * cexp (π * I * (1 - z)) * (ε : ℂ) ^ (1 - z) *
        cexp (ε * cexp (θ * I) + I * (1 - z) * θ))) θ := by
  have hw : HasDerivAt (fun u : ℂ => (Real.log ε : ℂ) + u * I + π * I) I θ := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id (θ : ℂ)).mul_const I).const_add (Real.log ε : ℂ) |>.add_const (π * I)
  refine ((hasDerivAt_upperIncompleteGammaLog (1 - z) _).comp (θ : ℂ) hw).comp_ofReal
    |>.congr_deriv ?_
  -- `e^{log ε + iθ + iπ} = −ε e^{iθ}` and `ε^{1−z} = e^{(1−z) log ε}`
  have hexp : cexp ((Real.log ε : ℂ) + θ * I + π * I) = -((ε : ℂ) * cexp (θ * I)) := by
    rw [exp_add, exp_pi_mul_I, exp_add, ← ofReal_exp, Real.exp_log hε]
    ring
  rw [hexp, cpow_def_of_ne_zero (ofReal_ne_zero.2 hε.ne'), ← ofReal_log hε.le, mul_assoc I,
    ← exp_add, mul_assoc I, ← exp_add]
  ring_nf

/-- The circle part of the Hankel contour as an increment of `Complex.upperIncompleteGammaLog`
between `log ε − iπ + iπ = log ε` and `log ε + iπ + iπ`. -/
private theorem cpow_mul_integral_hankelCircle (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (ε : ℂ) ^ (1 - z) * ∫ θ in -π..π, cexp (ε * cexp (θ * I) + I * (1 - z) * θ) =
      I * cexp (-(π * I * (1 - z))) *
        (upperIncompleteGammaLog (1 - z) (Real.log ε + π * I + π * I) -
          upperIncompleteGammaLog (1 - z) (Real.log ε)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π)
    (fun θ _ => hasDerivAt_upperIncompleteGammaLog_hankelCircle z hε θ)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h
  rw [ofReal_neg, show (Real.log ε : ℂ) + -π * I + π * I = Real.log ε by ring] at h
  have hI : cexp (-(π * I * (1 - z))) * cexp (π * I * (1 - z)) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  set X := ∫ θ in -π..π, cexp (ε * cexp (θ * I) + I * (1 - z) * θ)
  linear_combination I * cexp (-(π * I * (1 - z))) * h + I ^ 2 * (ε : ℂ) ^ (1 - z) * X * hI +
    (ε : ℂ) ^ (1 - z) * X * I_sq

/-- **Hankel's loop integral** (DLMF 5.9.2) at a fixed radius: for every `z ∈ ℂ` and `ε > 0`,
`r ↦ e^{−r} r^{−z}` is integrable on `(ε, ∞)` and
`1/Γ(z) = (sin πz/π) ∫_ε^∞ e^{−r} r^{−z} dr + (ε^{1−z}/2π) ∫_{−π}^{π} exp(ε e^{iθ} + i(1 − z)θ) dθ`.
This is `(2πi)⁻¹ ∫ e^t t^{−z} dt` along the lower bank of the negative axis from `−∞` to `−ε`,
counterclockwise around `|t| = ε`, and back along the upper bank. At the poles `z = 0, −1, …`
both sides vanish, Mathlib's `(Gamma z)⁻¹` being `0` there. -/
theorem inv_Gamma_eq_hankel (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun r : ℝ => cexp (-(r : ℂ)) * (r : ℂ) ^ (-z)) (Ioi ε) ∧
    (Gamma z)⁻¹ =
      sin (π * z) / π * (∫ r in Ioi ε, cexp (-(r : ℂ)) * (r : ℂ) ^ (-z)) +
        (ε : ℂ) ^ (1 - z) / (2 * π) *
          ∫ θ in -π..π, cexp (ε * cexp (θ * I) + I * (1 - z) * θ) := by
  refine ⟨?_, ?_⟩
  · -- the integrand of `Γ(1 − z, ε)`, shifted from `(0, ∞)` to `(ε, ∞)`
    have hi := ((measurePreserving_add_left volume ε).integrableOn_comp_preimage
      (MeasurableEquiv.addLeft ε).measurableEmbedding
      (f := fun r : ℝ => (r : ℂ) ^ (-z) * cexp (-(r : ℂ))) (s := Ioi ε)).1 (by
        simpa only [Function.comp_def, ofReal_add, preimage_const_add_Ioi, sub_self,
          sub_sub_cancel_left] using
          integrableOn_upperIncompleteGamma_integrand (1 - z) (ofReal_mem_slitPlane.2 hε))
    exact hi.congr_fun (fun r _ => mul_comm _ _) measurableSet_Ioi
  -- the ray integral is `Γ(1 − z, ε)`
  have hray : ∫ r in Ioi ε, cexp (-(r : ℂ)) * (r : ℂ) ^ (-z) = upperIncompleteGamma (1 - z) ε := by
    rw [upperIncompleteGamma_ofReal, sub_sub_cancel_left]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ => mul_comm _ _
  have hU : upperIncompleteGammaLog (1 - z) (Real.log ε) = upperIncompleteGamma (1 - z) ε := by
    rw [upperIncompleteGammaLog_ofReal, ← ofReal_exp, Real.exp_log hε]
  -- the jump of the continuation across the cut, DLMF 8.2.10, at `w = log ε + iπ`
  have hj := exp_mul_upperIncompleteGammaLog_add_pi_mul_I_sub (1 - z) (Real.log ε + π * I)
  rw [add_sub_cancel_right, hU, sub_sub_cancel] at hj
  have hc := cpow_mul_integral_hankelCircle z hε
  rw [hU] at hc
  have he₁ : cexp (π * I * (1 - z)) = -cexp (-(π * z) * I) := by
    rw [show π * I * (1 - z) = π * I + -(π * z) * I by ring, exp_add, exp_pi_mul_I, neg_one_mul]
  have he₂ : cexp (-(π * I * (1 - z))) = -cexp (π * z * I) := by
    rw [show -(π * I * (1 - z)) = -(π * I) + π * z * I by ring, exp_add, exp_neg, exp_pi_mul_I,
      inv_neg_one, neg_one_mul]
  have hπ : (π : ℂ) * (π : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [hray]
  linear_combination (-((π : ℂ)⁻¹ / 2)) * hc - (π : ℂ)⁻¹ / 2 * I * hj -
    (π : ℂ)⁻¹ / 2 * I * upperIncompleteGamma (1 - z) ε * he₁ +
    (π : ℂ)⁻¹ / 2 * I * upperIncompleteGamma (1 - z) ε * he₂ -
    (π : ℂ)⁻¹ / 2 * upperIncompleteGamma (1 - z) ε * two_sin (π * z) + (Gamma z)⁻¹ * I_sq +
    (Gamma z)⁻¹ * I ^ 2 * hπ

end Complex
