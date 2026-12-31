/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Complementary
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Loop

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

By the reflection formula for reciprocal Gamma and the unit-circle integral for Tricomi's
function (`Complex.integral_exp_eq_mul_tricomiIncompleteGamma`), the ray and circle terms
are respectively `Q(1 − z, ε) / Γ(z)` and `P(1 − z, ε) / Γ(z)`. The regularized functions
satisfy `P + Q = 1` even at integral orders.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 2, §1.7, pp. 37–38.
* R. Remmert, *Classical Topics in Complex Function Theory*, Ch. 2, §3.4, pp. 53–55.
* N. M. Temme, *Special Functions*, (3.6), p. 48.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §12.22, p. 244.
* NIST Digital Library of Mathematical Functions, equation 5.9.2,
  <https://dlmf.nist.gov/5.9.E2>.

The ray integrability argument is adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Gamma/HankelAndPrymConvergence.lean`
(`inv_Gamma_eq_hankel_fixed_radius`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace Complex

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
  have hc : (∫ θ in -π..π, cexp (ε * cexp (θ * I) + I * (1 - z) * θ)) =
      2 * π / Gamma (1 - (1 - z)) * tricomiIncompleteGamma (1 - z) ε := by
    rw [← integral_exp_eq_mul_tricomiIncompleteGamma]
    exact intervalIntegral.integral_congr fun θ _ => by ring_nf
  have h := regularizedGammaQ_eq_upperIncompleteGamma_div (1 - z) (ofReal_mem_slitPlane.2 hε)
  rw [regularizedGammaQ_def, regularizedGamma_def, div_eq_mul_inv] at h
  rw [hray, hc, sub_sub_cancel, ← inv_Gamma_mul_inv_Gamma_one_sub, ← mul_assoc _ (_ / _) _,
    div_mul_div_cancel₀ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)),
    div_eq_mul_inv]
  linear_combination (Gamma z)⁻¹ * h

end Complex
