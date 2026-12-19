/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Basic
public import TauCeti.NumberTheory.ModularForms.ModularLambda.Theta
import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Deriv
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Legendre
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.AGM
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# Carlson's symmetric integral at theta constants

On the positive imaginary axis the complete elliptic integrals at complementary moduli
are values of Carlson's symmetric integral with middle arguments `k′²` and `k²`. Their ratio
recovers the imaginary parameter and hence the nome. Scaling the arguments of the first
integral by `θ₃⁴` gives the constant value
`R_F(0, θ₃⁴, θ₄⁴) = π/2` (DLMF 20.9.4–20.9.5).

The unscaled formula `R_F(0, 1 - λ, 1) = (π/2) θ₃²` also continues to any preconnected
part of the upper half-plane meeting a line `Re τ = 2n` on which `1 - λ` stays in the
slit plane. This condition keeps the integral on its principal branch.

The starting points are Jacobi's AGM evaluation `TauCeti.legendreK_thetaModulus` and
`TauCeti.Real.ofReal_legendreK_eq_carlsonRF` (DLMF 19.25.1).
-/

public section

open Complex Filter
open scoped Real Topology

namespace TauCeti

/-- Carlson's form of the complete integral at the rectangular modulus (DLMF 20.9.2). -/
theorem carlsonRF_thetaComplModulus_sq {t : ℝ} (ht : 0 < t) :
    carlsonRF 0 (thetaComplModulus (I * t) ^ 2) 1 =
      π / 2 * jacobiThetaThree 0 (I * t) ^ 2 := by
  have hk : (thetaModulus (I * t)).re ^ 2 < 1 := by
    nlinarith [thetaModulus_I_mul_re_pos ht, Real.thetaModulus_I_mul_re_lt_one t]
  have hK := Real.ofReal_legendreK_eq_carlsonRF hk
  rw [ofReal_sub, ofReal_one, ofReal_pow, Real.ofReal_re_thetaModulus_I_mul] at hK
  have hc := thetaModulus_sq_add_thetaComplModulus_sq (τ := I * t) (by simpa)
  rw [eq_sub_of_add_eq ((add_comm _ _).trans hc), ← hK, (legendreK_thetaModulus ht).1]

/-- The ratio of the complementary and original Carlson integrals recovers `t` from
the moduli at `it`. -/
theorem carlsonRF_thetaModulus_sq_div_carlsonRF_thetaComplModulus_sq {t : ℝ} (ht : 0 < t) :
    carlsonRF 0 (thetaModulus (I * t) ^ 2) 1 /
      carlsonRF 0 (thetaComplModulus (I * t) ^ 2) 1 = t := by
  have h := carlsonRF_thetaComplModulus_sq (inv_pos.mpr ht)
  rw [Real.thetaComplModulus_I_mul_inv, Real.jacobiThetaThree_zero_I_mul_inv_sq] at h
  have h₃ := jacobiThetaThree_zero_ne_zero (τ := I * t) (by simpa)
  rw [h, carlsonRF_thetaComplModulus_sq ht]
  rw [div_eq_iff (mul_ne_zero (by positivity) (pow_ne_zero 2 h₃)), mul_left_comm]

/-- The nome in terms of Carlson's symmetric integral (DLMF 20.9.5). -/
theorem exp_neg_pi_mul_carlsonRF_div_carlsonRF {t : ℝ} (ht : 0 < t) :
    cexp (-π * carlsonRF 0 (thetaModulus (I * t) ^ 2) 1 /
      carlsonRF 0 (thetaComplModulus (I * t) ^ 2) 1) = cexp (-π * t) := by
  rw [mul_div_assoc, carlsonRF_thetaModulus_sq_div_carlsonRF_thetaComplModulus_sq ht]

/-- Carlson's symmetric integral of the fourth powers of the rectangular theta constants
is independent of the parameter (DLMF 20.9.4). -/
theorem carlsonRF_jacobiThetaThree_pow_four_jacobiThetaFour_pow_four {t : ℝ} (ht : 0 < t) :
    carlsonRF 0 (jacobiThetaThree 0 (I * t) ^ 4) (jacobiThetaFour 0 (I * t) ^ 4) =
      π / 2 := by
  have ha : 0 < (jacobiThetaThree 0 (I * t)).re :=
    one_pos.trans_le (one_le_jacobiThetaThree_zero_I_mul_re ht)
  have h₃ := jacobiThetaThree_zero_ne_zero (τ := I * t) (by simpa)
  have h := carlsonRF_ofReal_mul (pow_pos ha 4) 0 (thetaComplModulus (I * t) ^ 2) 1
  rw [ofReal_pow, Real.ofReal_re_jacobiThetaThree_zero_I_mul, mul_zero, mul_one,
    carlsonRF_thetaComplModulus_sq ht] at h
  have hscale : jacobiThetaThree 0 (I * t) ^ 4 * thetaComplModulus (I * t) ^ 2 =
      jacobiThetaFour 0 (I * t) ^ 4 := by
    rw [thetaComplModulus_def]
    field_simp
  have hs : 0 < (jacobiThetaThree 0 (I * t) ^ 2).re := by
    rw [← Real.ofReal_re_jacobiThetaThree_zero_I_mul, ← ofReal_pow, ofReal_re]
    positivity
  have hroot : (jacobiThetaThree 0 (I * t) ^ 4) ^ (1 / 2 : ℂ) =
      jacobiThetaThree 0 (I * t) ^ 2 := by
    simpa only [one_div, ← pow_mul, Nat.reduceMul] using sq_cpow_two_inv hs
  rw [hscale, carlsonRF_comm_right, cpow_neg, hroot] at h
  rw [h, mul_comm (π / 2 : ℂ), inv_mul_cancel_left₀ (pow_ne_zero 2 h₃)]

/-- The principal Carlson formula for the modular lambda function on a preconnected
part of the upper half-plane meeting a line `Re τ = 2n` and avoiding the cut `λ ∈ [1, ∞)`. -/
theorem carlsonRF_modularLambda_of_isPreconnected {s : Set ℂ} (hs : IsPreconnected s)
    (hu : ∀ τ ∈ s, 0 < τ.im) (hcut : ∀ τ ∈ s, 1 - ModularForm.modularLambda τ ∈ slitPlane)
    {t : ℝ} {n : ℤ} (ht : I * t + n * 2 ∈ s) {τ : ℂ} (hτ : τ ∈ s) :
    carlsonRF 0 (1 - ModularForm.modularLambda τ) 1 =
      π / 2 * jacobiThetaThree 0 τ ^ 2 := by
  have hop : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hf : AnalyticOnNhd ℂ (fun z ↦ carlsonRF 0 (1 - ModularForm.modularLambda z) 1) s := by
    intro z hz
    have hl : AnalyticAt ℂ ModularForm.modularLambda z :=
      DifferentiableOn.analyticAt (s := {w : ℂ | 0 < w.im})
        (fun _ hw ↦ (ModularForm.differentiableAt_modularLambda hw).differentiableWithinAt)
        (hop.mem_nhds (hu z hz))
    exact (analyticOnNhd_carlsonRF_middle (Or.inr rfl) one_mem_slitPlane _
      (hcut z hz)).comp (f := fun w ↦ 1 - ModularForm.modularLambda w)
        (analyticAt_const.sub hl)
  have hg : AnalyticOnNhd ℂ (fun z ↦ π / 2 * jacobiThetaThree 0 z ^ 2) s := by
    simp_rw [jacobiThetaThree_zero]
    intro z hz
    have hj : AnalyticAt ℂ jacobiTheta z :=
      DifferentiableOn.analyticAt (s := {w : ℂ | 0 < w.im})
        (fun _ hw ↦ (differentiableAt_jacobiTheta hw).differentiableWithinAt)
        (hop.mem_nhds (hu z hz))
    exact analyticAt_const.mul (hj.pow 2)
  refine hf.eqOn_of_preconnected_of_frequently_eq hg hs ht ?_ hτ
  -- The translated imaginary axis supplies accumulation points even if the set is not open.
  have hlim : Tendsto (fun u : ℝ ↦ I * u + n * 2) (𝓝[≠] t) (𝓝[≠] (I * t + n * 2)) :=
    (by fun_prop : ContinuousWithinAt (fun u : ℝ ↦ I * u + n * 2) {t}ᶜ t).tendsto_nhdsWithin
      fun _ hu' he ↦ hu' (ofReal_injective (mul_left_cancel₀ I_ne_zero (add_right_cancel he)))
  have ht' : 0 < t := by simpa using hu _ ht
  apply hlim.frequently
  apply Eventually.frequently
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds ht')] with u hu'
  have hlambda : Function.Periodic ModularForm.modularLambda 2 := ModularForm.modularLambda_add_two
  have hθ : Function.Periodic jacobiTheta 2 := fun z ↦ by rw [add_comm, jacobiTheta_two_add]
  rw [hlambda.int_mul n, ModularForm.one_sub_modularLambda_eq_thetaComplModulus_sq
    (by simpa using hu')]
  simpa only [jacobiThetaThree_zero, hθ.int_mul n (I * u)] using carlsonRF_thetaComplModulus_sq hu'

end TauCeti
