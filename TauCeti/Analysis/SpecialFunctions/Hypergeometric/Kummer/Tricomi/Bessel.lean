/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.BesselI

/-!
# The modified Bessel function `K_ν` as a confluent hypergeometric function

Macdonald's function `K_ν` (`Complex.besselK`) is Tricomi's function `U(a, b, ·)`
(`Complex.kummerU`) with `b = 2a` at twice the argument. For every complex order `ν`
and every `z ≠ 0`, including on the cut, the principal power gives
`K_ν(z) = √π (2z)^ν e^{−z} U(ν + ½, 2ν + 1, 2z)`.

For `2ν ∉ ℤ`, `U(ν + ½, 2ν + 1, 2z)` is `π / sin π(2ν + 1)` times a bracket of two terms. Kummer's
second transformation turns these into multiples of `I_ν` and `I_{−ν}`, and the duplication and
reflection formulas of the Gamma function give the constant of
`K_ν = (π/2) (I_{−ν} − I_ν) / sin νπ`. Both sides are entire in `ν`, so the identity extends to all
orders.

## Main results

* `Complex.besselK_eq_kummerU`: DLMF 10.39.6.
* `Complex.kummerU_eq_besselK`: the same identity solved for `U` (DLMF 13.6.10).

## Provenance

The statements and the proof for `2ν ∉ ℤ` are adapted from B. Braams, `lean-DLMF`
(`kummerU_besselK` in `DLMF/Confluent/RelationsBessel.lean`), <https://github.com/bjbraams/lean-DLMF>.

## References

* NIST Digital Library of Mathematical Functions, §§10.39, 13.6(iii),
  <https://dlmf.nist.gov/13.6>.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Chapter 7, Ex. 10.1.
-/

public section

open scoped Real

namespace Complex

/-- The bracket in the definition of `U(ν + ½, 2ν + 1, 2z)` is, up to the factor
`(2z)^ν e^{−z}`, the multiple `√π cos(νπ) / π` of `I_ν(z) − I_{−ν}(z)`. -/
private theorem cpow_mul_exp_neg_mul_bracket_eq (ν z : ℂ) :
    (2 * z) ^ ν * cexp (-z) *
      (regularizedHGFun {ν + 1 / 2} {2 * ν + 1} (2 * z) / Gamma (-ν + 1 / 2) -
        (2 * z) ^ (1 - (2 * ν + 1)) * regularizedHGFun {-ν + 1 / 2} {2 * -ν + 1} (2 * z) /
          Gamma (ν + 1 / 2)) = √π * (besselI ν z - besselI (-ν) z) * (cos (ν * π) / π) := by
  have hrefl := inv_Gamma_mul_inv_Gamma_one_sub (ν + 1 / 2)
  rw [show (1 : ℂ) - (ν + 1 / 2) = -ν + 1 / 2 by ring,
    show (π : ℂ) * (ν + 1 / 2) = ν * π + π / 2 by ring, sin_add_pi_div_two] at hrefl
  have h₁ := cpow_mul_exp_neg_mul_regularizedHGFun_eq_besselI ν z
  have h₂ := cpow_mul_exp_neg_mul_regularizedHGFun_eq_besselI (-ν) z
  have hpow : (2 * z) ^ ν * (2 * z) ^ (1 - (2 * ν + 1)) = (2 * z) ^ (-ν) := by
    rcases eq_or_ne ν 0 with rfl | hν
    · simp
    rcases eq_or_ne z 0 with rfl | hz
    · simp [hν]
    rw [← cpow_add _ _ (mul_ne_zero two_ne_zero hz)]
    ring_nf
  rw [← hrefl]
  generalize Gamma (ν + 1 / 2) = A at h₁ ⊢
  generalize Gamma (-ν + 1 / 2) = A' at h₂ ⊢
  generalize regularizedHGFun {ν + 1 / 2} {2 * ν + 1} (2 * z) = M at h₁ ⊢
  generalize regularizedHGFun {-ν + 1 / 2} {2 * -ν + 1} (2 * z) = M' at h₂ ⊢
  linear_combination A'⁻¹ * h₁ - A⁻¹ * h₂ - cexp (-z) * M' * A⁻¹ * hpow

/-- The identity `K_ν(z) = √π (2z)^ν e^{−z} U(ν + ½, 2ν + 1, 2z)` for `2ν ∉ ℤ`. -/
private theorem besselK_eq_kummerU_of_two_mul_ne_intCast {ν : ℂ} (hν : ∀ n : ℤ, 2 * ν ≠ n)
    (z : ℂ) :
    besselK ν z =
      √π * (2 * z) ^ ν * cexp (-z) * kummerU (ν + 1 / 2) (2 * ν + 1) (2 * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hν₀ : ν ≠ 0 := fun h ↦ hν 0 (by simp [h])
    simp [hν₀]
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs₂ : sin (2 * (ν * π)) ≠ 0 := by
    rw [← mul_assoc, mul_comm (2 * ν)]
    exact sin_pi_mul_ne_zero (mem_integerComplement_of_forall_ne_intCast hν)
  rw [sin_two_mul] at hs₂
  have hs : sin (ν * π) ≠ 0 := fun h ↦ hs₂ (by simp [h])
  have hc : cos (ν * π) ≠ 0 := fun h ↦ hs₂ (by simp [h])
  have hsin : sin (π * (2 * ν + 1)) = -(2 * sin (ν * π) * cos (ν * π)) := by
    rw [show (π : ℂ) * (2 * ν + 1) = 2 * (ν * π) + π by ring, sin_add_pi, sin_two_mul]
  have key := cpow_mul_exp_neg_mul_bracket_eq ν z
  have hsq : (√π : ℂ) * √π = π := by rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  rw [besselK_eq_div_sin (fun n hn ↦ hν (2 * n) (by push_cast; rw [hn])),
    kummerU_eq_div_sin _ (fun n hn ↦ hν (n - 1) (by push_cast; linear_combination hn)) h2z,
    show ν + 1 / 2 - (2 * ν + 1) + 1 = -ν + 1 / 2 by ring,
    show 2 - (2 * ν + 1) = 2 * -ν + 1 by ring, hsin]
  generalize regularizedHGFun {ν + 1 / 2} {2 * ν + 1} (2 * z) / Gamma (-ν + 1 / 2) -
    (2 * z) ^ (1 - (2 * ν + 1)) * regularizedHGFun {-ν + 1 / 2} {2 * -ν + 1} (2 * z) /
      Gamma (ν + 1 / 2) = B at key ⊢
  trans √π * (π / -(2 * sin (ν * π) * cos (ν * π))) * ((2 * z) ^ ν * cexp (-z) * B)
  · rw [key]
    generalize sin (ν * π) = S at hs ⊢
    generalize cos (ν * π) = C at hc ⊢
    field_simp
    linear_combination (besselI ν z - besselI (-ν) z) * hsq
  · ring

/-- **`K_ν` as Tricomi's function** (DLMF 10.39.6). For every `ν` and every `z ≠ 0`,
`K_ν(z) = √π (2z)^ν e^{−z} U(ν + ½, 2ν + 1, 2z)`, with the principal power. -/
theorem besselK_eq_kummerU (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselK ν z =
      √π * (2 * z) ^ ν * cexp (-z) * kummerU (ν + 1 / 2) (2 * ν + 1) (2 * z) := by
  -- Both sides are continuous in `t = 2ν`, and they agree off the integers.
  have hL : Continuous fun t : ℂ ↦ besselK (t / 2) z :=
    (differentiable_besselK_left z).continuous.comp (by fun_prop)
  have hU : Continuous fun t : ℂ ↦ kummerU (t / 2 + 1 / 2) (2 * (t / 2) + 1) (2 * z) :=
    (differentiable_kummerU_left (2 * z)).continuous.comp
      (by fun_prop : Continuous fun t : ℂ ↦ (t / 2 + 1 / 2, 2 * (t / 2) + 1))
  have hR : Continuous fun t : ℂ ↦ √π * (2 * z) ^ (t / 2) * cexp (-z) *
      kummerU (t / 2 + 1 / 2) (2 * (t / 2) + 1) (2 * z) :=
    ((continuous_const.mul ((by fun_prop : Continuous fun t : ℂ ↦ t / 2).const_cpow
      (Or.inl (mul_ne_zero two_ne_zero hz)))).mul continuous_const).mul hU
  have h := congrFun (eq_of_forall_ne_intCast hL hR fun t ht ↦
    besselK_eq_kummerU_of_two_mul_ne_intCast
      (by simpa [mul_div_cancel₀] using ht) z)
    (2 * ν)
  simpa using h

/-- **Tricomi's function at `b = 2a` through `K_ν`** (DLMF 13.6.10). For every `ν` and every
`z ≠ 0`, `U(ν + ½, 2ν + 1, 2z) = π^{−1/2} e^z (2z)^{−ν} K_ν(z)`, with the principal power. -/
theorem kummerU_eq_besselK (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    kummerU (ν + 1 / 2) (2 * ν + 1) (2 * z) =
      (√π : ℂ)⁻¹ * cexp z * (2 * z) ^ (-ν) * besselK ν z := by
  have hpow : (2 * z) ^ ν ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero two_ne_zero hz))
  have hpi : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  rw [besselK_eq_kummerU ν hz, cpow_neg, exp_neg]
  field_simp [exp_ne_zero]

end Complex
