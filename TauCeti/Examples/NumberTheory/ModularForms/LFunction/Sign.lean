/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
public import TauCeti.NumberTheory.ModularForms.LFunction.Sign
public import TauCeti.NumberTheory.ModularForms.Newforms.Newform
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Combinatorics.Enumerative.Pentagonal.EulerFunction
import TauCeti.Examples.NumberTheory.ModularForms.Newforms.Nebentypus
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalizer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.Fricke.Operator
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.AtkinLehner
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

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
newform (`TauCeti.Examples.Nebentypus.card_newform_eleven`), and it is `f` itself: as
`f = q E(q)² E(q¹¹)²` for the Euler function `E`, its first coefficient is `a₁ = 1`
(`qExpansion_etaEleven_coeff_one`), as for a newform (`exists_newform_toCuspForm_eq_etaEleven`).

At level one the Fricke matrix `!![0, -1; 1, 0]` is `S ∈ SL(2, ℤ)` and the normalizer is `1`, so
the normalized Fricke operator `𝒲₁` fixes every form: `𝒲₁ Δ = Δ`. In weight `12` it squares to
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

/-- `η(z)² η(11z)²` is not zero: an eta quotient does not vanish on the upper half-plane. -/
theorem etaEleven_ne_zero : etaEleven ≠ 0 := fun h ↦
  etaQuotient_ne_zero 11 (fun _ ↦ 2) UpperHalfPlane.I.im_pos <| by
    simpa [etaEleven] using DFunLike.congr_fun h UpperHalfPlane.I

section LevelEleven

open HeckeRing.GL2
open scoped Real Topology _root_.UpperHalfPlane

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

/-- `E(q)² E(q¹¹)²` for the Euler function `E`. -/
private noncomputable def eulerSqEleven : ℂ → ℂ :=
  (fun q ↦ eulerFunction q ^ 2) * fun q ↦ eulerFunction (q ^ 11) ^ 2

private theorem analyticAt_eulerSqEleven : AnalyticAt ℂ eulerSqEleven 0 :=
  (analyticAt_eulerFunction_zero.pow 2).mul ((analyticAt_eulerFunction_comp_pow 11).pow 2)

/-- `η(z)² η(11z)² = q E(q)² E(q¹¹)²` for `q = e^{2π i z}`. -/
private theorem etaEleven_eq_euler (τ : ℍ) :
    etaEleven τ = ((fun q : ℂ ↦ q) * eulerSqEleven) (Function.Periodic.qParam 1 τ) := by
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hq₁ : Function.Periodic.qParam 1 (τ : ℂ) = cexp (2 * π * I * τ) := by
    simp [Function.Periodic.qParam]
  have hpow : cexp (2 * π * I * ((11 : ℕ) * τ)) = cexp (2 * π * I * τ) ^ 11 := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hpre : (cexp (2 * π * I * τ / 24) * cexp (2 * π * I * ((11 : ℕ) * τ) / 24)) ^ 2 =
      cexp (2 * π * I * τ) := by
    rw [← Complex.exp_add, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [etaEleven, coe_etaQuotientCuspForm]
  dsimp only
  rw [etaQuotient_apply, Nat.prime_eleven.divisors, Finset.prod_pair (by norm_num),
    eta_eq_exp_mul_tprod, eta_eq_exp_mul_tprod]
  simp only [eulerSqEleven, Pi.mul_apply, zpow_ofNat, eulerFunction_eq_tprod hq,
    eulerFunction_eq_tprod (norm_pow_lt_one hq (by norm_num : 11 ≠ 0))]
  rw [hq₁, Nat.cast_one, one_mul, hpow, ← hpre]
  ring

private theorem cuspFunction_etaEleven_eventuallyEq :
    UpperHalfPlane.cuspFunction 1 etaEleven =ᶠ[𝓝 0] (fun q : ℂ ↦ q) * eulerSqEleven := by
  rw [show ⇑etaEleven = fun τ : ℍ ↦
      ((fun q : ℂ ↦ q) * eulerSqEleven) (Function.Periodic.qParam 1 τ)
    from funext etaEleven_eq_euler]
  exact TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq one_pos
    (analyticAt_id.mul analyticAt_eulerSqEleven).continuousAt

/-- `η(z)² η(11z)² = q + ⋯`: its first `q`-expansion coefficient is `1`. -/
theorem qExpansion_etaEleven_coeff_one : (UpperHalfPlane.qExpansion 1 etaEleven).coeff 1 = 1 := by
  have hid : AnalyticAt ℂ (fun q : ℂ ↦ q) 0 := analyticAt_id
  have h : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 etaEleven) 0 :=
    (hid.mul analyticAt_eulerSqEleven).congr cuspFunction_etaEleven_eventuallyEq.symm
  rw [TauCeti.UpperHalfPlane.qExpansion_eq_taylorSeries h,
    taylorSeries_congr cuspFunction_etaEleven_eventuallyEq,
    taylorSeries_mul hid analyticAt_eulerSqEleven, taylorSeries_id,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_taylorSeries]
  simp [eulerSqEleven]

/-- **`η(z)² η(11z)²` is a newform**: it is the newform of level `11` and weight `2` with trivial
character, which exists (`TauCeti.Examples.Nebentypus.card_newform_eleven`). Such a newform `g` is
`c η(z)² η(11z)²`, and comparing `a₁(g) = 1` with `a₁ = c` gives `c = 1`. -/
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

/-- At level one the normalized Fricke operator `𝒲₁` fixes every cusp form. -/
theorem normalizedFrickeOperatorCusp_level_one {k : ℤ}
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    normalizedFrickeOperatorCusp (N := 1) k f = f := by
  have hW : frickeGL ℝ 1 = mapGL ℝ ModularGroup.S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]
  apply DFunLike.coe_injective
  rw [coe_normalizedFrickeOperatorCusp, atkinLehnerNormalizer_one, one_smul, hW,
    SlashInvariantFormClass.slash_action_eq _ _ (Subgroup.mem_map_of_mem _ ((Gamma1_mem 1 _).mpr
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩))]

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
