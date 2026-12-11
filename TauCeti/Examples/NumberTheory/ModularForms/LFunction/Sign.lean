/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
public import TauCeti.NumberTheory.ModularForms.LFunction.Sign
public import TauCeti.NumberTheory.ModularForms.Newforms.Newform
import TauCeti.Combinatorics.Enumerative.Pentagonal.PowerSeries
import TauCeti.Examples.NumberTheory.ModularForms.Newforms.Nebentypus
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalizer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.QExpansion
import TauCeti.NumberTheory.ModularForms.Fricke.Operator
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.AtkinLehner

/-!
# Checks for the sign of the functional equation

The eta product `f = η(z)² η(11z)²` is a cusp form of weight `2` on `Γ₁(11)` with trivial
character. The inversion law `η(-1/τ)² = -iτ η(τ)²` at `τ` and at `11τ` gives `f ∣ W₁₁ = -f` for
the normalized Fricke operator `W₁₁`, an involution in even weight. The functional equation
`Λ(f, k - s) = i^k ε Λ(f, s)` of an eigenform with eigenvalue `ε`
(`TauCeti.CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul`) then has
sign `i² (-1) = +1`.

As `S₂(11, 1) ≅ S₂(Γ₀(11))` has dimension `1`, a newform of level `11` and weight `2` with trivial
character is a multiple of `f`. So its Fricke sign is `-1`, and its coefficient at the bad prime
`11` is `a₁₁ = -(-1) = 1`
(`HeckeRing.GL2.Newform.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul`). There is such a
newform (`TauCeti.Examples.Nebentypus.card_newform_eleven`), and it is `f` itself
(`exists_newform_toCuspForm_eq_etaEleven`): as `f = q E(q)² E(q¹¹)²` for the Euler function `E`
(`TauCeti.ModularForm.qExpansion_etaQuotient_prime`), its first coefficient is `a₁ = 1`
(`qExpansion_etaEleven_coeff_one`), as for a newform.

At level one the Fricke matrix `!![0, -1; 1, 0]` is `S ∈ SL(2, ℤ)` and the normalizer is `1`, so
the normalized Fricke operator `𝒲₁` fixes every form
(`TauCeti.normalizedFrickeOperatorCusp_level_one`): `𝒲₁ Δ = Δ`. In weight `12` it squares to
`(-1)¹² = 1`, so `𝒲₁ (𝒲₁ Δ)` is `Δ`, not `-Δ`. With Fricke eigenvalue `+1` the functional
equation `Λ(Δ, 12 - s) = i¹² Λ(Δ, s)` has sign `i¹² · 1 = +1`.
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

/-- `η(z)² η(11z)²` is not zero. -/
theorem etaEleven_ne_zero : etaEleven ≠ 0 :=
  etaQuotientCuspForm_ne_zero _ _ _ _ _ _ _

section LevelEleven

open HeckeRing.GL2

/-- As `S₂(11, 1) ≅ S₂(Γ₀(11))` has dimension `1`, a newform of level `11` and weight `2` with
trivial character is a multiple of `η(z)² η(11z)²`. -/
theorem exists_smul_etaEleven_eq_toCuspForm (g : Newform 11 2) (hχ : g.χ = 1) :
    ∃ c : ℂ, c • etaEleven = g.toCuspForm := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
    (⟨etaEleven, etaEleven_mem_cuspFormCharSpace⟩ : cuspFormCharSpace (N := 11) 2 1)
    (by simpa using etaEleven_ne_zero)).mp Nebentypus.finrank_cuspFormCharSpace_one_eleven
    ⟨g.toCuspForm, hχ ▸ g.mem_charSpace⟩
  exact ⟨c, congr_arg Subtype.val hc⟩

/-- A newform of level `11` and weight `2` with trivial character is a multiple of
`η(z)² η(11z)²`. So its Fricke sign is `-1`, and `a₁₁ = 1`. -/
theorem qExpansion_coeff_eleven_eq_one_of_χ_eq_one (g : Newform 11 2) (hχ : g.χ = 1) :
    (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff 11 = 1 := by
  obtain ⟨c, hg⟩ := exists_smul_etaEleven_eq_toCuspForm g hχ
  have hW : normalizedFrickeOperatorCusp 2 g.toCuspForm = (-1 : ℂ) • g.toCuspForm := by
    rw [← hg, map_smul, normalizedFrickeOperatorCusp_etaEleven, smul_comm]
  have ha := g.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul hχ Nat.prime_eleven dvd_rfl
    (by norm_num)
  rw [g.atkinLehnerSign_self hχ,
    g.frickeSign_eq_of_normalizedFrickeOperatorCusp_eq_smul hχ hW] at ha
  simpa using ha

/-- `η(z)² η(11z)² = q + ⋯`: its first `q`-expansion coefficient is `1`. -/
theorem qExpansion_etaEleven_coeff_one : (UpperHalfPlane.qExpansion 1 etaEleven).coeff 1 = 1 := by
  rw [etaEleven, coe_etaQuotientCuspForm, qExpansion_etaQuotient_prime Nat.prime_eleven
    (r := fun _ ↦ 2) (a := 2) (b := 2) (m := 1) rfl rfl (by norm_num), pow_one,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

/-- **`η(z)² η(11z)²` is a newform**: the newform of level `11`, weight `2` and trivial character
exists, and its cusp form is `η(z)² η(11z)²`. -/
theorem exists_newform_toCuspForm_eq_etaEleven :
    ∃ g : Newform 11 2, g.χ = 1 ∧ g.toCuspForm = etaEleven := by
  obtain ⟨⟨g, hχ⟩⟩ := (Nat.card_pos_iff.1 (Nebentypus.card_newform_eleven ▸ one_pos)).1
  obtain ⟨c, hg⟩ := exists_smul_etaEleven_eq_toCuspForm g hχ
  have h₁ := g.qExpansion_coeff_one
  rw [← hg, FunLike.coe_smul,
    _root_.ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map 11),
    PowerSeries.coeff_smul, qExpansion_etaEleven_coeff_one, smul_eq_mul, mul_one] at h₁
  exact ⟨g, hχ, by rw [← hg, h₁, one_smul]⟩

end LevelEleven

section LevelOne

open HeckeRing.GL2

/-- At full level one `𝒲₁ Δ = Δ`. In weight `12`, `𝒲₁` is an involution, so `𝒲₁ (𝒲₁ Δ) ≠ -Δ`. -/
example : normalizedFrickeOperatorCusp (N := 1) 12 discriminantNewform.toCuspForm =
      discriminantNewform.toCuspForm ∧
    Function.Involutive (normalizedFrickeOperatorCusp (N := 1) 12) ∧
    normalizedFrickeOperatorCusp (N := 1) 12
      (normalizedFrickeOperatorCusp (N := 1) 12 discriminantNewform.toCuspForm) ≠
        -discriminantNewform.toCuspForm := by
  have hinv := normalizedFrickeOperatorCusp_involutive (N := 1) (k := 12) (by decide)
  refine ⟨normalizedFrickeOperatorCusp_level_one _, hinv, ?_⟩
  rw [hinv]
  intro h
  have h₁ := discriminantNewform.qExpansion_coeff_one
  have h₂ : (UpperHalfPlane.qExpansion 1 ⇑(-discriminantNewform.toCuspForm)).coeff 1 = -1 := by
    rw [FunLike.coe_neg, ModularForm.qExpansion_neg one_pos (one_mem_strictPeriods_Gamma1_map 1),
      map_neg, h₁]
  rw [← h, h₁] at h₂
  norm_num at h₂

/-- For `Δ`, weight `12` and Fricke eigenvalue `+1` give the sign `i¹² · 1 = +1`:
`Λ(Δ, 12 - s) = Λ(Δ, s)`. -/
example (s : ℂ) :
    CuspForm.frickeCompletedL discriminantNewform.toCuspForm (Nat.toPNat 1 (NeZero.pos 1))
        (12 - s) =
      CuspForm.frickeCompletedL discriminantNewform.toCuspForm (Nat.toPNat 1 (NeZero.pos 1)) s := by
  have h := CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul
    discriminantNewform.toCuspForm (ε := 1)
    (by rw [one_smul, normalizedFrickeOperatorCusp_level_one]) s
  have hI : I ^ (12 : ℤ) = 1 := by
    rw [show (12 : ℤ) = ((4 * 3 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul, I_pow_four, one_pow]
  simpa [hI] using h

end LevelOne

end TauCeti.Examples.FrickeSign
