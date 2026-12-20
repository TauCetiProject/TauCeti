/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W

import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.SecondTransformation
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The modified Bessel function `K_ν` as a confluent hypergeometric function

Macdonald's function `K_ν` (`Complex.besselK`) is Tricomi's function `U(a, b, ·)`
(`Complex.kummerU`) with `b = 2a`, and Whittaker's function `W_{κ,μ}` (`Complex.whittakerW`) with
`κ = 0`, at twice the argument:

* `K_ν(z) = √π (2z)^ν e^{−z} U(ν + ½, 2ν + 1, 2z)` (DLMF 10.39.6, 13.6.10);
* `W_{0,ν}(2z) = (2z/π)^{1/2} K_ν(z)` (DLMF 13.18.9) and
  `K_ν(z) = (π/(2z))^{1/2} W_{0,ν}(2z)` (DLMF 10.39.8).

They hold for every complex order `ν`. All powers are principal. The first three identities hold for
every `z ≠ 0`, also on the cut: scaling by a positive number is compatible with principal powers.
The last one fails on the cut, where `(π/(2z))^{1/2}` is not the reciprocal of `(2z/π)^{1/2}`.

For `2ν ∉ ℤ`, `U(ν + ½, 2ν + 1, 2z)` is `π / sin π(2ν + 1)` times a bracket of two terms. Kummer's
second transformation turns these into multiples of `I_ν` and `I_{−ν}`, and the duplication and
reflection formulas of the Gamma function give the constant of
`K_ν = (π/2) (I_{−ν} − I_ν) / sin νπ`. Both sides are entire in `ν`, so the identity extends to all
orders.

## Main results

* `Complex.besselK_eq_kummerU`: DLMF 10.39.6.
* `Complex.kummerU_eq_besselK`: the same identity solved for `U` (DLMF 13.6.10).
* `Complex.whittakerW_zero_eq_besselK`: DLMF 13.18.9.
* `Complex.besselK_eq_whittakerW_zero`: DLMF 10.39.8.

## Provenance

The statements and the proof for `2ν ∉ ℤ` are adapted from B. Braams, `lean-DLMF`
(`kummerU_besselK` in `DLMF/Confluent/RelationsBessel.lean` and `whittakerW_besselK` in
`DLMF/Confluent/Relations.lean`), <https://github.com/bjbraams/lean-DLMF>.

## References

* NIST Digital Library of Mathematical Functions, §§10.39, 13.6(iii), 13.18(iii),
  <https://dlmf.nist.gov/13.6>.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Chapter 7, Ex. 10.1.
-/

public section

open scoped Real

namespace Complex

/-- `(2z)^s 2^{−2s} = (z/2)^s` for the principal powers, for all complex `z` and `s`. -/
private theorem two_mul_cpow_mul_two_cpow (z s : ℂ) :
    (2 * z) ^ s * (2 : ℂ) ^ (-(2 * s)) = (z / 2) ^ s := by
  have h := ofReal_mul_cpow (zero_le_two (α := ℝ)) z s
  have h' := TauCeti.div_ofReal_cpow (zero_le_two (α := ℝ)) z s
  rw [ofReal_ofNat] at h h'
  rw [h, h', div_eq_mul_inv, ← cpow_neg, mul_right_comm, ← cpow_add _ _ two_ne_zero]
  ring_nf

/-- The first term of `U(ν + ½, 2ν + 1, 2z)` through `I_ν`: for all `ν` and `z`,
`(2z)^ν e^{−z} 𝐌(ν + ½, 2ν + 1, 2z) = √π I_ν(z) / Γ(ν + ½)`. -/
private theorem cpow_mul_exp_neg_mul_regularizedHGFun_eq_besselI (ν z : ℂ) :
    (2 * z) ^ ν * (cexp (-z) * regularizedHGFun {ν + 1 / 2} {2 * ν + 1} (2 * z)) =
      √π * besselI ν z * (Gamma (ν + 1 / 2))⁻¹ := by
  rw [show 2 * ν + 1 = 2 * (ν + 1 / 2) by ring, exp_neg_mul_kummer_two_mul_eq_div_Gamma,
    show 1 - 2 * (ν + 1 / 2) = -(2 * ν) by ring, show ν + 1 / 2 + 1 / 2 = ν + 1 by ring,
    show z ^ 2 / 4 = (z / 2) ^ 2 by ring, besselI_def, ← two_mul_cpow_mul_two_cpow]
  ring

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
    rw [Ne, sin_eq_zero_iff]
    rintro ⟨n, hn⟩
    exact hν n (mul_right_cancel₀ hpi (by linear_combination hn))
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
  have h := congrFun (hL.ext_on dense_integerComplement hR fun t ht ↦
    besselK_eq_kummerU_of_two_mul_ne_intCast
      (by simpa [mul_div_cancel₀] using fun n ↦ (mem_integerComplement_iff.1 ht ⟨n, ·.symm⟩)) z)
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

/-- **Whittaker's function at `κ = 0` through `K_ν`** (DLMF 13.18.9). For every `ν` and every
`z ≠ 0`, `W_{0,ν}(2z) = (2z/π)^{1/2} K_ν(z)`, with the principal square root. -/
theorem whittakerW_zero_eq_besselK (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    whittakerW 0 ν (2 * z) = (2 * z / π) ^ (1 / 2 : ℂ) * besselK ν z := by
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
  rw [whittakerW_def, show 1 / 2 + ν - 0 = ν + 1 / 2 by ring, add_comm 1 (2 * ν),
    kummerU_eq_besselK ν hz, TauCeti.div_ofReal_cpow Real.pi_pos.le,
    ← ofReal_sqrt_eq_cpow Real.pi_pos.le, cpow_add _ _ h2z, cpow_neg,
    show -(2 * z) / 2 = -z by ring, exp_neg]
  have hpow : (2 * z) ^ ν ≠ 0 := cpow_ne_zero_iff.2 (Or.inl h2z)
  field_simp [exp_ne_zero]

/-- **`K_ν` through Whittaker's function at `κ = 0`** (DLMF 10.39.8). For every `ν` and every `z`
off the negative real axis, `K_ν(z) = (π/(2z))^{1/2} W_{0,ν}(2z)`, with the principal square root;
at `z = 0` both sides are `0`. -/
theorem besselK_eq_whittakerW_zero (ν : ℂ) {z : ℂ} (hz : z.arg ≠ π) :
    besselK ν z = (π / (2 * z)) ^ (1 / 2 : ℂ) * whittakerW 0 ν (2 * z) := by
  rcases eq_or_ne z 0 with rfl | hz₀
  · simp
  have harg : (2 * z / π).arg ≠ π := by
    rw [show 2 * z / (π : ℂ) = ((2 / π : ℝ) : ℂ) * z by push_cast; ring,
      arg_ofReal_mul (by positivity)]
    exact hz
  have hne : (2 * z / π) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl
    (div_ne_zero (mul_ne_zero two_ne_zero hz₀) (ofReal_ne_zero.2 Real.pi_ne_zero)))
  rw [whittakerW_zero_eq_besselK ν hz₀, ← inv_div (2 * z) (π : ℂ), inv_cpow _ _ harg,
    inv_mul_cancel_left₀ hne]

end Complex
