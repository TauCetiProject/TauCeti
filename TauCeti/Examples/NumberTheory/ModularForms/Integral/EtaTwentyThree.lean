/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
import TauCeti.Combinatorics.Enumerative.Pentagonal.PowerSeries
import TauCeti.NumberTheory.ModularForms.DedekindEta.QExpansion

/-!
# The weight-one eta product at level 23

The eta product `η(z) η(23z)` has character `d ↦ (-23 / d)`, vanishes to order one at each
cusp of `Γ₀(23)`, and has Fourier expansion `q - q² - q³ + ⋯` at infinity.
-/

public section

open Complex PowerSeries UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open TauCeti TauCeti.ModularForm
open scoped MatrixGroups

namespace TauCeti.Examples.EtaTwentyThree

/-- The exponents of `η(z) η(23z)` sum to twice the weight `1`. -/
theorem sum_exponents : ∑ δ ∈ Nat.divisors 23, (fun _ ↦ (1 : ℤ)) δ = 2 * 1 := by
  simp [(by decide : Nat.Prime 23).divisors]

/-- The order condition at `∞`: `24 ∣ 1 + 23`. -/
theorem dvd_sum_divisor_mul_exponents :
    (24 : ℤ) ∣ ∑ δ ∈ Nat.divisors 23, (δ : ℤ) * (fun _ ↦ (1 : ℤ)) δ := by
  simp [(by decide : Nat.Prime 23).divisors]

/-- The order condition at `0`: `24 ∣ 23 + 1`. -/
theorem dvd_sum_codivisor_mul_exponents :
    (24 : ℤ) ∣ ∑ δ ∈ Nat.divisors 23, ((23 / δ : ℕ) : ℤ) * (fun _ ↦ (1 : ℤ)) δ := by
  simp [(by decide : Nat.Prime 23).divisors]

/-- `η(z) η(23z)` vanishes at every cusp. -/
theorem etaQuotientOrder_pos :
    ∀ d ∈ Nat.divisors 23, 0 < etaQuotientOrder 23 (fun _ ↦ 1) d := by
  simp only [(by decide : Nat.Prime 23).divisors, Finset.mem_insert, Finset.mem_singleton,
    etaQuotientOrder_def]
  rintro d (rfl | rfl) <;> norm_num [Finset.sum_pair]

/-- The eta product `η(z) η(23z)`, a cusp form of weight one on `Γ₁(23)`. -/
@[expose] noncomputable def etaTwentyThree : CuspForm ((Gamma1 23).map (mapGL ℝ)) 1 :=
  etaQuotientCuspForm 23 (fun _ ↦ 1) 1 sum_exponents dvd_sum_divisor_mul_exponents
    dvd_sum_codivisor_mul_exponents etaQuotientOrder_pos

/-- The `q`-expansion of `η(z) η(23z)` is `q P(q) P(q²³)`, with `P` the pentagonal series. -/
theorem qExpansion_etaTwentyThree :
    qExpansion 1 etaTwentyThree =
      X * (pentagonalSeries ℂ * expand 23 (by norm_num) (pentagonalSeries ℂ)) := by
  rw [etaTwentyThree, coe_etaQuotientCuspForm, qExpansion_etaQuotient_prime
    (by decide : Nat.Prime 23) (r := fun _ ↦ 1) (a := 1) (b := 1) (m := 1) rfl rfl (by norm_num)]
  simp only [pow_one]

/-- `η(z) η(23z) = q - q² - q³ + ⋯`. -/
theorem qExpansion_etaTwentyThree_coeff :
    (qExpansion 1 etaTwentyThree).coeff 0 = 0 ∧ (qExpansion 1 etaTwentyThree).coeff 1 = 1 ∧
      (qExpansion 1 etaTwentyThree).coeff 2 = -1 ∧ (qExpansion 1 etaTwentyThree).coeff 3 = -1 := by
  have h2 : coeff 2 (pentagonalSeries ℂ) = -1 := by
    simpa [(by norm_num [pentagonal_def] : pentagonal (-1) = 2)] using
      coeff_pentagonalSeries_pentagonal ℂ (-1)
  simp [qExpansion_etaTwentyThree, coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_expand,
    coeff_X, h2]

/-- The character of `η(z) η(23 z)` at the residue class of `d` is the Kronecker symbol
`(-23 / d)`. -/
theorem etaQuotientChar_twentythree_apply (u : (ZMod 23)ˣ) (d : ℤ) (hd : (d : ZMod 23) = u) :
    (etaQuotientChar 23 (fun _ ↦ 1) 1 (by decide) (by decide) (by decide) u : ℂ) =
      kroneckerSym (-23) d := by
  rw [etaQuotientChar_apply _ _ _ u hd, (by decide : Nat.Prime 23).divisors,
    Finset.prod_pair (by norm_num), ← neg_one_mul (23 : ℤ),
    kroneckerSym_mul_left (a := -1) (a' := 23) (by norm_num) (by norm_num)]
  simp [kroneckerSym_one_left]

/-- `η(z) η(23 z)`, with `r_δ = 1` at both divisors of `23`: both congruence sums are `24`, `k = 1`
and `m = 23`. The character is `d ↦ (-23 / d)`, which is odd, and the orders at the cusps `0` (of
width `23`) and `∞` (of width `1`) are both `1`, so the form lies in `S₁(23, (-23 / ·))`. -/
example : ∃ (hk : ∑ _ ∈ (23 : ℕ).divisors, (1 : ℤ) = 2 * 1)
    (h24 : (24 : ℤ) ∣ ∑ δ ∈ (23 : ℕ).divisors, (δ : ℤ) * 1)
    (h24' : (24 : ℤ) ∣ ∑ δ ∈ (23 : ℕ).divisors, ((23 / δ : ℕ) : ℤ) * 1)
    (hord : ∀ d ∈ (23 : ℕ).divisors, 0 < etaQuotientOrder 23 (fun _ ↦ 1) d),
    ∑ δ ∈ (23 : ℕ).divisors, (δ : ℤ) * 1 = 24 ∧
      ∑ δ ∈ (23 : ℕ).divisors, ((23 / δ : ℕ) : ℤ) * 1 = 24 ∧
      ∏ δ ∈ (23 : ℕ).divisors, (δ : ℤ) = 23 ∧
      (∀ (u : (ZMod 23)ˣ) (d : ℤ), (d : ZMod 23) = u →
        (etaQuotientChar 23 (fun _ ↦ 1) 1 hk h24 h24' u : ℂ) = kroneckerSym (-23) d) ∧
      (etaQuotientChar 23 (fun _ ↦ 1) 1 hk h24 h24' (-1) : ℂ) = -1 ∧
      etaQuotientCuspForm 23 (fun _ ↦ 1) 1 hk h24 h24' hord ∈
        cuspFormCharSpace 1 (etaQuotientChar 23 (fun _ ↦ 1) 1 hk h24 h24') ∧
      23 * etaQuotientOrder 23 (fun _ ↦ 1) 1 = 1 ∧ etaQuotientOrder 23 (fun _ ↦ 1) 23 = 1 := by
  have hdiv := (by decide : Nat.Prime 23).divisors
  have ho1 : etaQuotientOrder 23 (fun _ ↦ 1) 1 = 1 / 23 := by
    rw [etaQuotientOrder_def, hdiv, Finset.sum_pair (by norm_num)]; norm_num
  have ho23 : etaQuotientOrder 23 (fun _ ↦ 1) 23 = 1 := by
    rw [etaQuotientOrder_def, hdiv, Finset.sum_pair (by norm_num)]; norm_num
  refine ⟨sum_exponents, dvd_sum_divisor_mul_exponents, dvd_sum_codivisor_mul_exponents,
    etaQuotientOrder_pos, by decide, by decide, by decide, etaQuotientChar_twentythree_apply, ?_,
    etaQuotientCuspForm_mem_cuspFormCharSpace 23 _ 1 sum_exponents dvd_sum_divisor_mul_exponents
      dvd_sum_codivisor_mul_exponents etaQuotientOrder_pos, by rw [ho1]; norm_num, ho23⟩
  rw [etaQuotientChar_twentythree_apply (-1) (-1) (by simp), kroneckerSym_neg_one_right]
  norm_num

end TauCeti.Examples.EtaTwentyThree
