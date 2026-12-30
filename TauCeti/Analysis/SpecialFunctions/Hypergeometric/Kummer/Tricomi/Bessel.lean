/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.Spherical.Hankel
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Hankel
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.BesselI
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# The Bessel functions `K_ν` and `H⁽¹⁾_ν` as confluent hypergeometric functions

Macdonald's function `K_ν` (`Complex.besselK`) is Tricomi's function `U(a, b, ·)`
(`Complex.kummerU`) with `b = 2a` at twice the argument. For every complex order `ν`
and every `z ≠ 0`, including on the cut, the principal power gives
`K_ν(z) = √π (2z)^ν e^{−z} U(ν + ½, 2ν + 1, 2z)`.

For `2ν ∉ ℤ`, `U(ν + ½, 2ν + 1, 2z)` is `π / sin π(2ν + 1)` times a bracket of two terms. Kummer's
second transformation turns these into multiples of `I_ν` and `I_{−ν}`, and the duplication and
reflection formulas of the Gamma function give the constant of
`K_ν = (π/2) (I_{−ν} − I_ν) / sin νπ`. Both sides are entire in `ν`, so the identity extends to all
orders.

By the connection formula `K_ν(-iz) = (πi/2) e^{νπi/2} H⁽¹⁾_ν(z)` (DLMF 10.27.8), this gives
`H⁽¹⁾_ν(z) = -2 π^{-1/2} i e^{-νπi} (2z)^ν e^{iz} U(ν + ½, 2ν + 1, -2iz)` for `-π/2 < arg z`. With
`U` taken at `ph(-2iz) = arg z - π/2`, as `Complex.kummerULog` at `log(2z) - πi/2`, both sides are
analytic on the slit plane, so the formula holds for every `z ≠ 0`.

## Main results

* `Complex.besselK_eq_kummerU`: DLMF 10.39.6.
* `Complex.kummerU_eq_besselK`: the same identity solved for `U` (DLMF 13.6.10).
* `Complex.kummerU_natCast_add_one_eq_modifiedSphericalBesselK`: at the half-odd orders
  `ν = n + ½`, `U(n + 1, 2n + 2, 2z) = π⁻¹ e^z (2z)^{−n} k_n(z)` on the slit plane, with the
  modified spherical Bessel function `k_n` and an integer power.
* `Complex.hankelH1_eq_kummerULog`: `H⁽¹⁾_ν` through Tricomi's function, DLMF 10.16.6.

## Provenance

The statements and the proof for `2ν ∉ ℤ` are adapted from B. Braams, `lean-DLMF`
(`kummerU_besselK` in `DLMF/Confluent/RelationsBessel.lean`), <https://github.com/bjbraams/lean-DLMF>.

## References

* NIST Digital Library of Mathematical Functions, §§10.16, 10.39, 13.6(iii),
  <https://dlmf.nist.gov/10.16>, <https://dlmf.nist.gov/13.6>.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Chapter 7, Ex. 10.1.
-/

public section

open Filter Topology
open scoped Real

namespace Complex

/-- The bracket in the definition of `U(ν + ½, 2ν + 1, 2z)` is, up to the factor
`(2z)^ν e^{−z}`, the multiple `√π cos(νπ) / π` of `I_ν(z) − I_{−ν}(z)`. -/
private theorem cpow_mul_exp_neg_mul_bracket_eq (ν z : ℂ) :
    (2 * z) ^ ν * cexp (-z) *
      (regularizedHGFun {ν + 1 / 2} {2 * ν + 1} (2 * z) / Gamma (-ν + 1 / 2) -
        (2 * z) ^ (1 - (2 * ν + 1)) * regularizedHGFun {-ν + 1 / 2} {2 * -ν + 1} (2 * z) /
          Gamma (ν + 1 / 2)) = √π * (besselI ν z - besselI (-ν) z) * (cos (ν * π) / π) := by
  have hrefl := inv_Gamma_one_half_add_mul_inv_Gamma_one_half_sub ν
  rw [add_comm _ ν, sub_eq_neg_add, mul_comm _ ν] at hrefl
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

/-- The formula of `Complex.hankelH1_eq_kummerULog` where `-iz` has principal argument
`arg z - π/2`, from that of `K_ν` at `-iz`. -/
private theorem hankelH1_eq_kummerULog_of_neg_pi_div_two_lt_arg (ν : ℂ) {z : ℂ} (hz : z ≠ 0)
    (h : -(π / 2) < arg z) :
    hankelH1 ν z = -(2 * I / √π) * cexp (-(ν * π * I)) * (2 * z) ^ ν * cexp (I * z) *
      kummerULog (ν + 1 / 2) (2 * ν + 1) (log (2 * z) - π / 2 * I) := by
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
  have him : (log (2 * z) - π / 2 * I).im = arg z - π / 2 := by simp [log_im]
  have hexp : cexp (log (2 * z) - π / 2 * I) = 2 * (-I * z) := by
    rw [exp_sub, exp_log h2z, exp_pi_div_two_mul_I, div_I]
    ring
  have hlog : log (2 * (-I * z)) = log (2 * z) - π / 2 * I := by
    rw [← hexp, log_exp] <;> rw [him] <;> linarith [arg_le_pi z, Real.pi_pos]
  have hIz : -I * z ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz
  have hpow : (2 * (-I * z)) ^ ν = (2 * z) ^ ν * cexp (-(ν * π * I / 2)) := by
    rw [mul_left_comm, neg_I_mul_cpow (by simpa only [arg_ofNat_mul] using h), mul_comm]
  have hν : cexp (-(ν * π * I)) = cexp (-(ν * π * I / 2)) * cexp (-(ν * π * I / 2)) := by
    rw [← exp_add]
    ring_nf
  have hs : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  have hsq : (√π : ℂ) * √π = π := by rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hc : 2 / (π * I) * √π = -(2 * I / √π) := by
    rw [← hsq]
    field_simp
    linear_combination I_sq
  rw [hankelH1_eq_besselK ν hz h, besselK_eq_kummerU ν hIz, kummerU_def, hlog, hpow, hν, ← hc,
    show -(-I * z) = I * z by ring]
  ring

/-- **`H⁽¹⁾_ν` as Tricomi's function** (DLMF 10.16.6). For every `ν` and every `z ≠ 0`,
`H⁽¹⁾_ν(z) = -2 π^{-1/2} i e^{-νπi} (2z)^ν e^{iz} U(ν + ½, 2ν + 1, -2iz)`, with principal powers,
where `U` is taken at `ph(-2iz) = arg z - π/2`. For `arg z ≤ -π/2` this is not the principal branch
of `U`, so the formula uses `Complex.kummerULog` at `log(2z) - πi/2`. -/
theorem hankelH1_eq_kummerULog (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    hankelH1 ν z = -(2 * I / √π) * cexp (-(ν * π * I)) * (2 * z) ^ ν * cexp (I * z) *
      kummerULog (ν + 1 / 2) (2 * ν + 1) (log (2 * z) - π / 2 * I) := by
  rcases lt_or_ge (-(π / 2)) (arg z) with h | h
  · exact hankelH1_eq_kummerULog_of_neg_pi_div_two_lt_arg ν hz h
  -- both sides are analytic on the slit plane, and they agree near `1`
  have h2 {w : ℂ} (hw : w ∈ slitPlane) : 2 * w ∈ slitPlane := by
    simpa using TauCeti.ofReal_mul_mem_slitPlane two_pos hw
  have hR : DifferentiableOn ℂ (fun w ↦ -(2 * I / √π) * cexp (-(ν * π * I)) * (2 * w) ^ ν *
      cexp (I * w) * kummerULog (ν + 1 / 2) (2 * ν + 1) (log (2 * w) - π / 2 * I)) slitPlane :=
    fun w hw ↦ by
      have hlog : DifferentiableAt ℂ (fun w ↦ log (2 * w) - π / 2 * I) w :=
        (DifferentiableAt.clog (f := fun w ↦ 2 * w) (by fun_prop) (h2 hw)).sub_const _
      exact ((DifferentiableAt.mul (((differentiableAt_const _).mul
        (DifferentiableAt.cpow_const (by fun_prop) (h2 hw)))) (by fun_prop)).mul
          ((differentiableAt_const _).kummerULog (differentiableAt_const _)
            hlog)).differentiableWithinAt
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_hankelH1 ν)
    (hR.analyticOnNhd isOpen_slitPlane)
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    one_mem_slitPlane ?_ (mem_slitPlane_iff_arg.2 ⟨by linarith [Real.pi_pos], hz⟩)
  have harg : ∀ᶠ w : ℂ in 𝓝 1, -(π / 2) < arg w :=
    (continuousAt_arg one_mem_slitPlane).eventually (lt_mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [harg, eventually_ne_nhds (one_ne_zero (α := ℂ))] with w hw hw₀ using
    hankelH1_eq_kummerULog_of_neg_pi_div_two_lt_arg ν hw₀ hw

/-- **Tricomi's function at `a = n + 1`, `b = 2n + 2` through `k_n`** (DLMF 13.6.10 with
10.47.9). On the slit plane, `U(n + 1, 2n + 2, 2z) = π⁻¹ e^z (2z)^{−n} k_n(z)`, where
`k_n(z) = (π/(2z))^{1/2} K_{n+1/2}(z)` is the modified spherical Bessel function of the third
kind; the power `(2z)^{−n}` is an integer power. -/
theorem kummerU_natCast_add_one_eq_modifiedSphericalBesselK (n : ℕ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    kummerU (n + 1) (2 * n + 2) (2 * z) =
      (π : ℂ)⁻¹ * cexp z * (2 * z) ^ (-(n : ℤ)) * modifiedSphericalBesselK n z := by
  have hz₀ := slitPlane_ne_zero hz
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz₀
  have harg : (2 * z).arg ≠ π := by
    simpa only [arg_ofNat_mul] using slitPlane_arg_ne_pi hz
  have hU := kummerU_eq_besselK ((n : ℂ) + 1 / 2) hz₀
  rw [show (n : ℂ) + 1 / 2 + 1 / 2 = n + 1 by ring,
    show 2 * ((n : ℂ) + 1 / 2) + 1 = 2 * n + 2 by ring] at hU
  -- `(2z)^{−n−½} = (2z)^{−n} (2z)^{−½}` and `(π/(2z))^{½} = √π (2z)^{−½}`
  have hsplit : (2 * z) ^ (-((n : ℂ) + 1 / 2)) =
      (2 * z) ^ (-(n : ℤ)) * ((2 * z) ^ (1 / 2 : ℂ))⁻¹ := by
    rw [neg_add, cpow_add _ _ h2z, cpow_neg, cpow_neg, cpow_natCast, zpow_neg, zpow_natCast]
  have hpi : (π / (2 * z)) ^ (1 / 2 : ℂ) = (√π : ℂ) * ((2 * z) ^ (1 / 2 : ℂ))⁻¹ := by
    rw [div_eq_mul_inv, ofReal_mul_cpow Real.pi_pos.le, inv_cpow _ _ harg, Real.sqrt_eq_rpow,
      ofReal_cpow Real.pi_pos.le]
    norm_num
  have hq : (2 * z) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl h2z)
  have hs : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  have hsq : (√π : ℂ) * √π = π := by rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  rw [hU, hsplit, modifiedSphericalBesselK_eq_besselK n hz, hpi, ← hsq]
  field_simp

end Complex
