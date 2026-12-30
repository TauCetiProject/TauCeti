/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.PrincipalPart.Jet

/-!
# Checks: principal parts of holomorphic multiples

With `q = exp (2 π i τ)` at period `1` and the pole `q⁻¹`:

* `g = 1 + q` agrees with `1` modulo `q`, yet `g q⁻¹ = q⁻¹ + 1` and `1 · q⁻¹ = q⁻¹` have different
  principal parts: since the degree-`0` coefficient is kept, the multiplier must be known modulo
  `q ^ 2`, not modulo `q`.
* `q⁻¹` and `q⁻¹ + q` have the same principal part, but their squares do not: `q⁻²` against
  `q⁻² + 2 + q²`. The principal part of a product of two series with poles is not determined by
  the two principal parts; `TauCeti.UpperHalfPlane.principalJet_mul` is about holomorphic
  multipliers only.
* `1 + q` and `1 + q + q²` agree modulo `q ^ 2`, so by
  `TauCeti.UpperHalfPlane.principalPart_mul_eq_of_trunc_eq` they give `q⁻¹` the same principal
  part.
-/

public section

open UpperHalfPlane TauCeti.UpperHalfPlane HahnSeries

namespace TauCeti.Examples.PrincipalJet

/-- The parameter `q = exp (2 π i τ)` at period `1`, the function these checks are about. The
facts about it used below are private to this file. -/
noncomputable abbrev q : ℍ → ℂ := fun τ ↦ Function.Periodic.qParam 1 τ

private theorem meromorphicAt_q : MeromorphicAt (cuspFunction 1 q) 0 :=
  (analyticAt_cuspFunction_qParam 1).meromorphicAt

private theorem laurentQExpansion_q : laurentQExpansion 1 q = single 1 1 := by
  rw [laurentQExpansion_of_analyticAt (analyticAt_cuspFunction_qParam 1),
    qExpansion_qParam one_pos, HahnSeries.ofPowerSeries_X]

private theorem laurentQExpansion_q_inv : laurentQExpansion 1 q⁻¹ = single (-1) 1 := by
  rw [laurentQExpansion_inv meromorphicAt_q, laurentQExpansion_q, inv_single, inv_one]

private theorem meromorphicAt_one : MeromorphicAt (cuspFunction 1 (1 : ℍ → ℂ)) 0 :=
  meromorphicAt_cuspFunction_const 1

/-- `1 + q` agrees with `1` modulo `q`, but multiplying `q⁻¹` by them gives different principal
parts: the coefficient of `q` in the multiplier reaches the degree-`0` coefficient. -/
example : (laurentQExpansion 1 (1 + q)).coeff 0 = (laurentQExpansion 1 (1 : ℍ → ℂ)).coeff 0 ∧
    principalPart 1 ((1 + q) * q⁻¹) 0 = 1 ∧ principalPart 1 ((1 : ℍ → ℂ) * q⁻¹) 0 = 0 := by
  have hL : laurentQExpansion 1 (1 + q) = 1 + single 1 1 := by
    rw [laurentQExpansion_add meromorphicAt_one meromorphicAt_q, laurentQExpansion_one,
      laurentQExpansion_q]
  refine ⟨?_, ?_, ?_⟩
  · rw [hL, laurentQExpansion_one]
    simp
  · rw [principalPart_apply, laurentQExpansion_mul
      (meromorphicAt_cuspFunction_add meromorphicAt_one meromorphicAt_q)
      (meromorphicAt_cuspFunction_inv meromorphicAt_q), hL, laurentQExpansion_q_inv, add_mul,
      one_mul, single_mul_single]
    simp
  · rw [one_mul, principalPart_apply, laurentQExpansion_q_inv]
    simp

/-- `q⁻¹` and `q⁻¹ + q` have the same principal part, while their squares do not. -/
example : principalPart 1 (q⁻¹ + q) = principalPart 1 q⁻¹ ∧
    principalPart 1 (q⁻¹ * q⁻¹) 0 = 0 ∧ principalPart 1 ((q⁻¹ + q) * (q⁻¹ + q)) 0 = 2 := by
  have hm := meromorphicAt_cuspFunction_add (meromorphicAt_cuspFunction_inv meromorphicAt_q)
    meromorphicAt_q
  have hL : laurentQExpansion 1 (q⁻¹ + q) = single (-1) 1 + single 1 1 := by
    rw [laurentQExpansion_add (meromorphicAt_cuspFunction_inv meromorphicAt_q) meromorphicAt_q,
      laurentQExpansion_q_inv, laurentQExpansion_q]
  refine ⟨?_, ?_, ?_⟩
  · ext n
    rw [principalPart_apply, principalPart_apply, hL, laurentQExpansion_q_inv, coeff_add,
      coeff_single_of_ne (by omega : (-(n : ℤ)) ≠ 1), add_zero]
  · rw [principalPart_apply, laurentQExpansion_mul (meromorphicAt_cuspFunction_inv meromorphicAt_q)
      (meromorphicAt_cuspFunction_inv meromorphicAt_q), laurentQExpansion_q_inv, single_mul_single]
    simp
  · rw [principalPart_apply, laurentQExpansion_mul hm hm, hL]
    simp only [add_mul, mul_add, single_mul_single, coeff_add, coeff_single]
    norm_num

/-- `1 + q` and `1 + q + q²` agree modulo `q ^ 2`, so they give `q⁻¹` the same principal part. -/
example : principalPart 1 ((1 + q) * q⁻¹) = principalPart 1 ((1 + q + q * q) * q⁻¹) := by
  have hm₁ := meromorphicAt_cuspFunction_add meromorphicAt_one meromorphicAt_q
  have hm₂ := meromorphicAt_cuspFunction_add hm₁
    (meromorphicAt_cuspFunction_mul meromorphicAt_q meromorphicAt_q)
  have hL₁ : laurentQExpansion 1 (1 + q) =
      HahnSeries.ofPowerSeries ℤ ℂ (1 + PowerSeries.X) := by
    rw [laurentQExpansion_add meromorphicAt_one meromorphicAt_q, laurentQExpansion_one,
      laurentQExpansion_q]
    simp [HahnSeries.ofPowerSeries_X]
  have hL₂ : laurentQExpansion 1 (1 + q + q * q) =
      HahnSeries.ofPowerSeries ℤ ℂ (1 + PowerSeries.X + PowerSeries.X * PowerSeries.X) := by
    rw [laurentQExpansion_add hm₁ (meromorphicAt_cuspFunction_mul meromorphicAt_q meromorphicAt_q),
      laurentQExpansion_mul meromorphicAt_q meromorphicAt_q, hL₁, laurentQExpansion_q]
    simp [HahnSeries.ofPowerSeries_X]
  have hmem : _root_.HahnModule.of ℂ (laurentQExpansion 1 q⁻¹) ∈
      TauCeti.HahnModule.lattice ℂ ℂ (-1) := by
    rw [laurentQExpansion_q_inv]
    exact TauCeti.HahnModule.of_single_mem_lattice ℂ ℂ le_rfl 1
  refine principalPart_mul_eq_of_trunc_eq
    (analyticAt_cuspFunction_of_laurentQExpansion_eq_coe hm₁ hL₁)
    (analyticAt_cuspFunction_of_laurentQExpansion_eq_coe hm₂ hL₂)
    (meromorphicAt_cuspFunction_inv meromorphicAt_q)
    (meromorphicAt_cuspFunction_inv meromorphicAt_q) hmem hmem rfl ?_
  rw [qExpansion_eq_of_laurentQExpansion_eq_coe hL₁, qExpansion_eq_of_laurentQExpansion_eq_coe hL₂,
    ← pow_two]
  ext n
  rcases n with _ | _ | n <;>
    simp [PowerSeries.coeff_trunc, PowerSeries.coeff_X_pow]

end TauCeti.Examples.PrincipalJet
