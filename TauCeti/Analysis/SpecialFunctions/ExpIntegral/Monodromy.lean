/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Generalized
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Series
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Monodromy of the generalized exponential integral and `∂_a γ*` at `a = 0`

On the logarithmic plane, `E_p(e^w) = e^{(p−1)w} Γ(1 − p, e^w)` (`TauCeti.expIntegralELog`).
The continuation formula DLMF 8.2.9 for `Γ(1 − p, ·)` gives the monodromy of `E_p` (DLMF 8.19.18):
for `p ∉ {1, 2, …}`,
`E_p(e^{w + 2πim}) = 2πi e^{mpπi} Γ(p)⁻¹ (sin(mpπ)/sin(pπ)) e^{(p−1)w} + E_p(e^w)`,
and at `p = n + 1` the limiting form
`E_{n+1}(e^{w + 2πim}) = E_{n+1}(e^w) + 2πim (−1)^{n+1} e^{nw}/n!`, which is DLMF 6.4.2 at
`n = 0` (`TauCeti.expIntegralELog_one_add_two_pi_mul_I`). At the integers `p ≤ 0` both sides of
8.19.18 are `E_p(e^w)`, since `e^{2πimp} = 1` and `sin(mpπ) = 0`.

The identity `γ*(a, z) = z^{−a} − E_{1−a}(z)/Γ(a)` (`TauCeti.tricomiIncompleteGamma_one_sub`)
holds for every `a`, and `1/Γ` has the value `0` and the derivative `1` at `a = 0`; so
`∂_a γ*(a, z)|_{a=0} = −E₁(z) − ln z` for `z` off the cut (DLMF 8.8.14).

## Main results

* `TauCeti.expIntegralELog_add_two_pi_mul_I`: DLMF 8.19.18.
* `TauCeti.expIntegralELog_natCast_add_one_add_two_pi_mul_I`: its limiting form at the positive
  integers.
* `TauCeti.deriv_tricomiIncompleteGamma_left_zero`: DLMF 8.8.14.

## References

* NIST *Digital Library of Mathematical Functions*, 8.8.14 and 8.19.18,
  <https://dlmf.nist.gov/8.8.E14>, <https://dlmf.nist.gov/8.19.E18>.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/IncompleteGamma/ExponentialIntegral/RepresentationsAndContinuation.lean`
(`genExpIntEOnLog_monodromy`, `genExpIntEOnLog_nat_monodromy`) and
`DLMF/IncompleteGamma/SeriesRecurrences.lean` (`tricomiIncompleteGamma_deriv_parameter_zero`),
here derived from Tau Ceti's continuation formulas for `Γ(a, ·)` and from DLMF 8.19.1.
-/

public section

open Complex
open scoped Real Nat

namespace TauCeti

/-- **The monodromy of the generalized exponential integral** (DLMF 8.19.18): for
`p ∉ {1, 2, …}`, every `w` and every integer `m`,
`E_p(e^{w + 2πim}) = 2πi e^{mpπi} Γ(p)⁻¹ (sin(mpπ)/sin(pπ)) e^{(p−1)w} + E_p(e^w)`, on the
logarithmic plane. At the integers `p ≤ 0` the first term is `0`. -/
theorem expIntegralELog_add_two_pi_mul_I {p : ℂ} (hp : ∀ n : ℕ, p ≠ n + 1) (w : ℂ) (m : ℤ) :
    expIntegralELog p (w + 2 * π * I * m) =
      2 * π * I * cexp (m * p * π * I) / Gamma p *
          (sin (m * p * π) / sin (p * π)) * cexp ((p - 1) * w) +
        expIntegralELog p w := by
  have ha (n : ℕ) : 1 - p ≠ -n := fun h => hp n (by linear_combination -h)
  have h₁ : cexp ((p - 1) * (w + 2 * π * I * m)) =
      cexp ((p - 1) * w) * cexp (m * p * π * I) ^ 2 := by
    rw [show (p - 1) * (w + 2 * π * I * m) =
        (p - 1) * w + 2 * (m * p * π * I) + ((-m : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_add, ← exp_natCast_mul]
    push_cast
    ring_nf
  have h₂ : cexp (2 * π * I * m * (1 - p)) = cexp (-(m * p * π) * I) ^ 2 := by
    rw [show 2 * π * I * m * (1 - p) = 2 * (-(m * p * π) * I) + (m : ℂ) * (2 * π * I) by ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one, ← exp_natCast_mul]
    push_cast
    ring_nf
  have hXY : cexp (m * p * π * I) * cexp (-(m * p * π) * I) = 1 := by
    rw [← exp_add, show (m : ℂ) * p * π * I + -(m * p * π) * I = 0 by ring, exp_zero]
  have hs := two_sin (m * p * π)
  rw [expIntegralELog_def, expIntegralELog_def, upperIncompleteGammaLog_add_two_pi_mul_I ha w m,
    h₁, h₂]
  by_cases hpZ : ∃ k : ℤ, p = k
  · -- at an integer `p ≤ 0`, `X² = 1` and `sin(mpπ) = 0`
    obtain ⟨k, rfl⟩ := hpZ
    have hX : cexp (m * k * π * I) ^ 2 = 1 := by
      rw [← exp_natCast_mul, show ((2 : ℕ) : ℂ) * (m * k * π * I) = ((m * k : ℤ) : ℂ) * (2 * π * I)
        by push_cast; ring, exp_int_mul_two_pi_mul_I]
    have h0 : sin (m * k * π) = 0 := by
      rw [show (m : ℂ) * k * π = ((m * k : ℤ) : ℂ) * π by push_cast; ring, sin_int_mul_pi]
    have hY : cexp (-(m * k * π) * I) ^ 2 = 1 := by
      rw [← exp_natCast_mul, show ((2 : ℕ) : ℂ) * (-(m * k * π) * I) =
        ((-(m * k) : ℤ) : ℂ) * (2 * π * I) by push_cast; ring, exp_int_mul_two_pi_mul_I]
    rw [hX, hY, h0]
    ring
  · -- off the integers, `Γ(1 − p) = π/(sin(pπ) Γ(p))`
    push Not at hpZ
    have hG : Gamma p ≠ 0 := Gamma_ne_zero fun n h => hpZ (-n) (by rw [h]; push_cast; ring)
    have hS : sin (p * π) ≠ 0 := by
      rw [mul_comm]
      exact sin_pi_mul_ne_zero (mem_integerComplement_iff.mpr fun ⟨n, hn⟩ => hpZ n hn.symm)
    have hΓ : Gamma (1 - p) = π * (sin (p * π))⁻¹ * (Gamma p)⁻¹ := by
      rw [← inv_mul_cancel_left₀ hG (Gamma (1 - p)), Gamma_mul_Gamma_one_sub, mul_comm (π : ℂ) p,
        div_eq_mul_inv]
      ring
    rw [hΓ]
    set X := cexp (m * p * π * I)
    set Y := cexp (-(m * p * π) * I)
    set E := cexp ((p - 1) * w)
    set F := upperIncompleteGammaLog (1 - p) w
    set S := sin (p * π)
    linear_combination (-π * I * X * (Gamma p)⁻¹ * S⁻¹ * E) * hs +
      (E * F * (X * Y + 1) - E * π * S⁻¹ * (Gamma p)⁻¹ * X * Y) * hXY +
      (E * π * S⁻¹ * (Gamma p)⁻¹ * X * (X - Y)) * I_sq

/-- **The monodromy of `E_{n+1}`** (the limiting form of DLMF 8.19.18 at the positive integers):
`E_{n+1}(e^{w + 2πim}) = E_{n+1}(e^w) + 2πim (−1)^{n+1} e^{nw}/n!` for every `n : ℕ`, every `w`
and every integer `m`. At `n = 0` it is DLMF 6.4.2. -/
theorem expIntegralELog_natCast_add_one_add_two_pi_mul_I (n : ℕ) (w : ℂ) (m : ℤ) :
    expIntegralELog (n + 1) (w + 2 * π * I * m) =
      expIntegralELog (n + 1) w + 2 * π * I * m * (-1) ^ (n + 1) * cexp (n * w) / (n ! : ℂ) := by
  have he : cexp (n * (w + 2 * π * I * m)) = cexp (n * w) := by
    rw [show (n : ℂ) * (w + 2 * π * I * m) = n * w + ((n * m : ℤ) : ℂ) * (2 * π * I) by
      push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [expIntegralELog_def, expIntegralELog_def, show (n : ℂ) + 1 - 1 = n by ring,
    show 1 - ((n : ℂ) + 1) = -n by ring, upperIncompleteGammaLog_neg_natCast_add_two_pi_mul_I, he]
  ring

/-- **The parameter derivative of Tricomi's `γ*` at `a = 0`** (DLMF 8.8.14):
`∂_a γ*(a, z)|_{a=0} = −E₁(z) − ln z` for every `z` off the cut. -/
theorem deriv_tricomiIncompleteGamma_left_zero {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (fun a => tricomiIncompleteGamma a z) 0 = -expIntegralE 1 z - log z := by
  have hf : (fun a => tricomiIncompleteGamma a z) =
      fun a => z ^ (-a) - expIntegralE (1 - a) z * (Gamma a)⁻¹ := by
    funext a
    have h := tricomiIncompleteGamma_one_sub (1 - a) hz
    rw [sub_sub_cancel, sub_sub_cancel_left] at h
    rw [h, div_eq_mul_inv]
  have hpow : HasDerivAt (fun a : ℂ => z ^ (-a)) (z ^ (-(0 : ℂ)) * log z * (-1)) 0 :=
    (hasDerivAt_neg (0 : ℂ)).const_cpow (Or.inl (slitPlane_ne_zero hz))
  have hE : DifferentiableAt ℂ (fun a => expIntegralE (1 - a) z) 0 :=
    (differentiable_expIntegralE_left hz _).comp (0 : ℂ)
      (by fun_prop : DifferentiableAt ℂ (fun a : ℂ => 1 - a) 0)
  have hg : HasDerivAt (fun a : ℂ => (Gamma a)⁻¹) 1 0 := by
    simpa using hasDerivAt_inv_Gamma_neg_nat 0
  rw [hf, (hpow.fun_sub (hE.hasDerivAt.fun_mul hg)).deriv]
  simp only [neg_zero, cpow_zero, sub_zero, Gamma_zero, inv_zero, mul_zero, zero_add, mul_one,
    one_mul]
  ring

end TauCeti
