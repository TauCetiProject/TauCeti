/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Satake
import TauCeti.Examples.NumberTheory.ModularForms.LFunction.Sign
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Primes

/-!
# Checks for the Satake parameters

* At a prime `p` dividing the level with `a_p = 1` the extended nebentypus vanishes at `p`. The
  Satake parameters are `{1, 0}`, with product `0`, and the Euler factor at `p` is the linear
  `1 - x`. No pair with product `p` is the pair of Satake parameters: inserting `p` for the
  determinant would make the factor quadratic.
* A newform of level `11` and weight `2` with trivial character, such as `η(z)² η(11z)²`, has
  `a₁₁ = 1` (`TauCeti.Examples.FrickeSign.qExpansion_coeff_eleven_eq_one_of_χ_eq_one`), so its
  Satake parameters at `11` are `{1, 0}`. As `χ(11) = 0`, `a₁₂₁ = a₁₁² - χ(11) · 11 = 1`
  (`HeckeRing.GL2.Newform.qExpansion_coeff_prime_sq`); inserting the nonzero value `1` for `χ(11)`
  would give `1 - 11` instead.
-/

public section

open UpperHalfPlane HeckeRing.GL2

namespace TauCeti.Examples.SatakeParameters

/-- At a prime `p` dividing the level with `a_p = 1`, the Satake parameters are `{1, 0}` and the
Euler factor is `1 - x`; no pair with product `p` is the pair of Satake parameters. -/
theorem satakeParameters_eq_one_zero_of_qExpansion_coeff_eq_one {N : ℕ} [NeZero N] {k : ℤ}
    (f : Newform N k) {p : ℕ} (hpN : ¬ p.Coprime N)
    (ha : (qExpansion 1 f.toCuspForm).coeff p = 1) :
    f.satakeParameters p = {1, 0} ∧
      (∀ x : ℂ, ((f.satakeParameters p).map fun α ↦ 1 - α * x).prod = 1 - x) ∧
      ∀ α β : ℂ, α * β = p → f.satakeParameters p ≠ {α, β} := by
  -- `a₀ = 0` for a cusp form, so `p ≠ 0`
  have hp : p ≠ 0 := by
    rintro rfl
    rw [CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N)] at ha
    exact zero_ne_one ha
  have h0 := f.dirichletLift_apply_eq_zero p hpN
  refine ⟨by rw [f.satakeParameters_of_not_coprime hpN, ha], fun x ↦ ?_, fun α β hαβ h ↦ ?_⟩
  · rw [f.prod_map_one_sub_mul_satakeParameters, ha, h0]
    ring
  · have h₂ := ((f.satakeParameters_eq_pair_iff p).mp h).2
    rw [h0, zero_mul, hαβ] at h₂
    exact hp (by exact_mod_cast h₂)

/-- A newform of level `11` and weight `2` with trivial character, such as `η(z)² η(11z)²`, has
`a₁₁ = 1`: at `11` its Satake parameters are `{1, 0}` and its Euler factor is `1 - x`, and no pair
with product `11` is the pair of Satake parameters. -/
example (g : Newform 11 2) (hχ : g.χ = 1) :
    g.satakeParameters 11 = {1, 0} ∧
      (∀ x : ℂ, ((g.satakeParameters 11).map fun α ↦ 1 - α * x).prod = 1 - x) ∧
      ∀ α β : ℂ, α * β = 11 → g.satakeParameters 11 ≠ {α, β} :=
  satakeParameters_eq_one_zero_of_qExpansion_coeff_eq_one g (by norm_num)
    (FrickeSign.qExpansion_coeff_eleven_eq_one_of_χ_eq_one g hχ)

/-- For such a newform `χ(11) = 0` and `a₁₁ = 1`, so `a₁₂₁ = a₁₁² - χ(11) · 11 = 1`. The nonzero
value `1` for `χ(11)` would give `1 - 11` instead. -/
example (g : Newform 11 2) (hχ : g.χ = 1) :
    g.dirichletLift (11 : ℕ) = 0 ∧ (qExpansion 1 g.toCuspForm).coeff 121 = 1 ∧
      (qExpansion 1 g.toCuspForm).coeff 121 ≠ 1 - 11 := by
  have h0 := g.dirichletLift_apply_eq_zero 11 (by norm_num)
  have h := g.qExpansion_coeff_prime_sq Nat.prime_eleven
  rw [FrickeSign.qExpansion_coeff_eleven_eq_one_of_χ_eq_one g hχ, h0] at h
  norm_num at h
  exact ⟨h0, h, by rw [h]; norm_num⟩

end TauCeti.Examples.SatakeParameters
