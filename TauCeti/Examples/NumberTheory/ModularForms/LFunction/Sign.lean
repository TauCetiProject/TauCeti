/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
public import TauCeti.NumberTheory.ModularForms.LFunction.Sign
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalizer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.Fricke.Operator

/-!
# Checks for the sign of the functional equation

The eta product `f = η(z)² η(11z)²` is a cusp form of weight `2` on `Γ₁(11)` with trivial
character. The inversion law `η(-1/τ)² = -iτ η(τ)²` at `τ` and at `11τ` gives `f ∣ W₁₁ = -f` for
the normalized Fricke operator `W₁₁`, an involution in even weight. The functional equation
`Λ(f, k - s) = i^k ε Λ(f, s)` of an eigenform with eigenvalue `ε`
(`TauCeti.CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul`) then has
sign `i² (-1) = +1`.
-/

public section

open Complex ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm
open scoped MatrixGroups

namespace TauCeti.Examples.FrickeSign

/-- The exponents of `η(z)² η(11z)²` sum to twice the weight `2`. -/
theorem sum_exponents : ∑ δ ∈ Nat.divisors 11, (fun _ ↦ (2 : ℤ)) δ = 2 * 2 := by
  simp [Nat.prime_eleven.divisors]

/-- The order condition at `∞`: `24 ∣ 1 · 2 + 11 · 2`. -/
theorem dvd_sum_divisor_mul_exponents :
    (24 : ℤ) ∣ ∑ δ ∈ Nat.divisors 11, (δ : ℤ) * (fun _ ↦ (2 : ℤ)) δ := by
  simp [Nat.prime_eleven.divisors]

/-- The order condition at `0`: `24 ∣ 11 · 2 + 1 · 2`. -/
theorem dvd_sum_codivisor_mul_exponents :
    (24 : ℤ) ∣ ∑ δ ∈ Nat.divisors 11, ((11 / δ : ℕ) : ℤ) * (fun _ ↦ (2 : ℤ)) δ := by
  simp [Nat.prime_eleven.divisors]

/-- `η(z)² η(11z)²` vanishes at every cusp. -/
theorem etaQuotientOrder_pos :
    ∀ d ∈ Nat.divisors 11, 0 < etaQuotientOrder 11 (fun _ ↦ 2) d := by
  simp only [Nat.prime_eleven.divisors, Finset.mem_insert, Finset.mem_singleton,
    etaQuotientOrder_def]
  rintro d (rfl | rfl) <;> norm_num [Finset.sum_pair]

/-- The eta product `η(z)² η(11z)²`, a cusp form of weight `2` on `Γ₁(11)`. -/
noncomputable def etaEleven : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2 :=
  etaQuotientCuspForm 11 (fun _ ↦ 2) 2 sum_exponents dvd_sum_divisor_mul_exponents
    dvd_sum_codivisor_mul_exponents
    etaQuotientOrder_pos

/-- The character of `η(z)² η(11z)²` is trivial: it is a product of squares of Kronecker
symbols. -/
theorem etaQuotientChar_eleven :
    etaQuotientChar 11 (fun _ ↦ 2) 2 sum_exponents dvd_sum_divisor_mul_exponents
    dvd_sum_codivisor_mul_exponents = 1 := by
  ext u
  set d : ℤ := ((u : ZMod 11).val : ℤ) with hd
  have h11 : Int.gcd 11 d = 1 := by
    rw [(Nat.cast_ofNat : ((11 : ℕ) : ℤ) = 11).symm, hd, Int.gcd_natCast_natCast]
    exact (ZMod.val_coe_unit_coprime u).symm
  rw [etaQuotientChar_apply sum_exponents dvd_sum_divisor_mul_exponents
    dvd_sum_codivisor_mul_exponents u (d := d) (by simp [hd]),
    Nat.prime_eleven.divisors, Finset.prod_pair (by norm_num)]
  simp only [zpow_ofNat, Nat.cast_one, Nat.cast_ofNat, sq_intCast_kroneckerSym_eq_one h11,
    sq_intCast_kroneckerSym_eq_one (by simp : Int.gcd (-1) d = 1),
    sq_intCast_kroneckerSym_eq_one (by simp : Int.gcd 1 d = 1)]
  simp

/-- `η(z)² η(11z)²` lies in `S₂(11)` with trivial character. -/
theorem etaEleven_mem_cuspFormCharSpace : etaEleven ∈ cuspFormCharSpace 2 1 :=
  etaQuotientChar_eleven ▸ etaQuotientCuspForm_mem_cuspFormCharSpace 11 _ 2 _ _ _ _

/-- `η(z)² η(11z)²` has Fricke eigenvalue `-1`: by the inversion law of `η`,
`f(-1/(11τ)) = -11 τ² f(τ)`. -/
theorem normalizedFrickeOperatorCusp_etaEleven :
    normalizedFrickeOperatorCusp (N := 11) 2 etaEleven = (-1 : ℂ) • etaEleven := by
  have hdet : 0 < (frickeGL ℝ 11 : Matrix (Fin 2) (Fin 2) ℝ).det := by simp
  ext τ
  have hden : UpperHalfPlane.denom (frickeGL ℝ 11) τ = 11 * τ := by
    simp [UpperHalfPlane.denom, coe_frickeGL]
  have h1 := eta_neg_one_div_sq (by simpa using τ.im_pos : 0 < ((11 : ℂ) * τ).im)
  have h2 := eta_neg_one_div_sq τ.im_pos
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h3 : (11 : ℂ) * (-1 / (11 * τ)) = -1 / τ := by field_simp
  simp only [coe_normalizedFrickeOperatorCusp, atkinLehnerNormalizer_weight_two, one_smul]
  rw [ModularForm.slash_apply_of_det_pos _ hdet]
  simp only [etaEleven, coe_etaQuotientCuspForm, smul_apply]
  rw [coe_frickeGL_smul]
  simp [etaQuotient_apply, Nat.prime_eleven.divisors, hden, h1, h2, h3]
  field_simp
  linear_combination (η τ ^ 2 * η (11 * τ) ^ 2) * I_sq

/-- `𝒲₁₁² = 1` in weight `2`. -/
example : Function.Involutive (normalizedFrickeOperatorCusp (N := 11) 2) :=
  normalizedFrickeOperatorCusp_involutive even_two

/-- The functional equation of `η(z)² η(11z)²` has sign `i² (-1) = +1`. -/
example (s : ℂ) :
    CuspForm.frickeCompletedL etaEleven (Nat.toPNat 11 (NeZero.pos 11)) (2 - s) =
      CuspForm.frickeCompletedL etaEleven (Nat.toPNat 11 (NeZero.pos 11)) s := by
  simpa using CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul etaEleven
    normalizedFrickeOperatorCusp_etaEleven s

end TauCeti.Examples.FrickeSign
