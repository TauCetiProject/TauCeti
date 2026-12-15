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

`η(z)² η(11z)²` is a newform of level `11` and weight `2` with trivial character
(`TauCeti.Examples.FrickeSign.exists_newform_toCuspForm_eq_etaEleven`), and it has `a₁₁ = 1`
(`TauCeti.Examples.FrickeSign.qExpansion_coeff_eleven_eq_one_of_χ_eq_one`). At the prime `11`
dividing the level the extended nebentypus vanishes, so its Satake parameters at `11` are `{1, 0}`
(`HeckeRing.GL2.Newform.satakeParameters_of_not_coprime`), with product `0`, and the Euler factor
is the linear `1 - x`
(`HeckeRing.GL2.Newform.prod_map_one_sub_mul_satakeParameters_of_not_coprime`). No pair with
product `11` is the pair of Satake parameters: inserting `11` for the determinant would make the
factor quadratic.

As `χ(11) = 0`, `a₁₂₁ = a₁₁² - χ(11) · 11 = 1` (`HeckeRing.GL2.Newform.qExpansion_coeff_prime_sq`);
inserting the nonzero value `1` for `χ(11)` would give `1 - 11` instead.
-/

public section

open UpperHalfPlane HeckeRing.GL2

namespace TauCeti.Examples.SatakeParameters

/-- `η(z)² η(11z)²` is a newform of level `11` and weight `2` with `a₁₁ = 1`: at `11` its Satake
parameters are `{1, 0}` and its Euler factor is `1 - x`, and no pair with product `11` is the pair
of Satake parameters. -/
example : ∃ g : Newform 11 2, g.toCuspForm = FrickeSign.etaEleven ∧
    g.satakeParameters 11 = {1, 0} ∧
      (∀ x : ℂ, ((g.satakeParameters 11).map fun α ↦ 1 - α * x).prod = 1 - x) ∧
      ∀ α β : ℂ, α * β = 11 → g.satakeParameters 11 ≠ {α, β} := by
  obtain ⟨g, hχ, hg⟩ := FrickeSign.exists_newform_toCuspForm_eq_etaEleven
  have h : ¬ Nat.Coprime 11 11 := by norm_num
  have h11 := FrickeSign.qExpansion_coeff_eleven_eq_one_of_χ_eq_one g hχ
  refine ⟨g, hg, by rw [g.satakeParameters_of_not_coprime h, h11], fun x ↦ by
    rw [g.prod_map_one_sub_mul_satakeParameters_of_not_coprime h, h11, one_mul],
    fun α β hαβ hs ↦ ?_⟩
  have h₂ := ((g.satakeParameters_eq_pair_iff 11).mp hs).2
  rw [g.dirichletLift_apply_eq_zero 11 h, zero_mul, hαβ] at h₂
  norm_num at h₂

/-- `η(z)² η(11z)²` has `a₁₁ = 1` and `a₁₂₁ = 1`: for its newform `χ(11) = 0`, so
`a₁₂₁ = a₁₁² - χ(11) · 11 = 1`. The nonzero value `1` for `χ(11)` would give `1 - 11` instead. -/
example : (qExpansion 1 FrickeSign.etaEleven).coeff 11 = 1 ∧
    (qExpansion 1 FrickeSign.etaEleven).coeff 121 = 1 ∧
      (qExpansion 1 FrickeSign.etaEleven).coeff 121 ≠ 1 - 11 := by
  obtain ⟨g, hχ, hg⟩ := FrickeSign.exists_newform_toCuspForm_eq_etaEleven
  have h11 := FrickeSign.qExpansion_coeff_eleven_eq_one_of_χ_eq_one g hχ
  have h := g.qExpansion_coeff_prime_sq Nat.prime_eleven
  rw [h11, g.dirichletLift_apply_eq_zero 11 (by norm_num)] at h
  norm_num at h
  rw [← hg]
  exact ⟨h11, h, by rw [h]; norm_num⟩

end TauCeti.Examples.SatakeParameters
