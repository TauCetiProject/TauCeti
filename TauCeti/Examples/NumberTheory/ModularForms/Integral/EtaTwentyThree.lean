/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
import Mathlib.Tactic.NormNum.LegendreSymbol
import TauCeti.Combinatorics.Enumerative.Pentagonal.PowerSeries
import TauCeti.NumberTheory.ModularForms.DedekindEta.QExpansion

/-!
# The weight-one eta product at level 23

The eta product `η(z) η(23z)` has character `d ↦ (-23 / d)`, vanishes to order one at each
cusp of `Γ₀(23)`, and has Fourier expansion `q - q² - q³ + ⋯` at infinity. At the matrix with
rows `(14, 3)` and `(23, 5)`, its slash action multiplies the form by `-1`.
-/

public section

open Complex PowerSeries UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open TauCeti TauCeti.ModularForm
open scoped Real ModularForm MatrixGroups UpperHalfPlane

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
noncomputable def etaTwentyThree : CuspForm ((Gamma1 23).map (mapGL ℝ)) 1 :=
  etaQuotientCuspForm 23 (fun _ ↦ 1) 1 sum_exponents dvd_sum_divisor_mul_exponents
    dvd_sum_codivisor_mul_exponents etaQuotientOrder_pos

/-- The level-23 eta product belongs to the weight-one space with its eta character. -/
theorem etaTwentyThree_mem_cuspFormCharSpace :
    etaTwentyThree ∈ cuspFormCharSpace 1 (etaQuotientChar 23 (fun _ ↦ 1) 1 sum_exponents
      dvd_sum_divisor_mul_exponents dvd_sum_codivisor_mul_exponents) :=
  etaQuotientCuspForm_mem_cuspFormCharSpace 23 (fun _ ↦ 1) 1 sum_exponents
    dvd_sum_divisor_mul_exponents dvd_sum_codivisor_mul_exponents etaQuotientOrder_pos

/-- The level-23 eta product is nonzero. -/
theorem etaTwentyThree_ne_zero : etaTwentyThree ≠ 0 :=
  etaQuotientCuspForm_ne_zero 23 (fun _ ↦ 1) 1 sum_exponents dvd_sum_divisor_mul_exponents
    dvd_sum_codivisor_mul_exponents etaQuotientOrder_pos

/-- The width-one cusp function of the level-23 eta product is analytic at zero. -/
theorem analyticAt_cuspFunction_etaTwentyThree : AnalyticAt ℂ (cuspFunction 1 etaTwentyThree) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero etaTwentyThree one_pos
    (one_mem_strictPeriods_Gamma1_map 23)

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

/-- The Jacobi symbol `(5 / 23)` is `-1`. -/
private lemma kroneckerSym_five_twentythree : kroneckerSym 5 23 = -1 := by
  rw [kroneckerSym_of_odd 5 (by decide)]
  norm_num

/-- The Kronecker symbol `(-23 / 5)` is `-1`. -/
theorem kroneckerSym_neg_twentythree_five : kroneckerSym (-23) 5 = -1 := by
  rw [kroneckerSym_of_odd _ (by decide)]
  norm_num

/-- At `γ = (14 3; 23 5)` the Kronecker form gives `ε(γ) = (5 / 23) e(1/3)`. -/
private lemma etaMultiplier_eq_kroneckerSym_five_twentythree_mul {γ : SL(2, ℤ)}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![14, 3; 23, 5]) :
    etaMultiplier γ = kroneckerSym 5 23 * cexp (2 * π * I * (1 / 3)) := by
  have h00 : γ 0 0 = 14 := by simp [hγ]
  have h01 : γ 0 1 = 3 := by simp [hγ]
  have h10 : γ 1 0 = 23 := by simp [hγ]
  have h11 : γ 1 1 = 5 := by simp [hγ]
  have h8 : ((14 + 5) * 23 - 3 * 5 * (23 ^ 2 - 1) - 3 * 23 : ℤ) ≡ 8 [ZMOD 24] := by decide
  rw [etaMultiplier_eq_kroneckerSym_mul_of_c_pos_of_odd_c γ (by rw [h10]; norm_num)
    (by rw [h10]; decide), h00, h01, h10, h11, ← e24_def, e24_congr h8, e24_def]
  congr 2
  push_cast
  ring

/-- At `γ = (14 3; 23 5)` the Kronecker form gives `ε(γ) = (5 / 23) e(1/3) = -e(1/3) = e(-1/6)`,
where `e(x) = exp(2 π i x)`, and the Dedekind-sum form gives the same value
`exp(π i (19/276 - 7/46 - 1/4)) = e(-1/6)`, with `s(5, 23) = 7/46`. Dropping the symbol would give
`e(1/3)`: the sign sits in the Jacobi symbol. -/
example (γ : SL(2, ℤ)) (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![14, 3; 23, 5]) :
    etaMultiplier γ = kroneckerSym 5 23 * cexp (2 * π * I * (1 / 3)) ∧ kroneckerSym 5 23 = -1 ∧
      etaMultiplier γ = cexp (π * I * ((14 + 5) / (12 * 23) - dedekindSum 5 23 - 1 / 4)) ∧
      dedekindSum 5 23 = 7 / 46 ∧ etaMultiplier γ = cexp (2 * π * I * (-1 / 6)) ∧
      etaMultiplier γ ≠ cexp (2 * π * I * (1 / 3)) := by
  have h00 : γ 0 0 = 14 := by simp [hγ]
  have h10 : γ 1 0 = 23 := by simp [hγ]
  have h11 : γ 1 1 = 5 := by simp [hγ]
  -- `s(5, 3) = s(-1, 3) = -s(1, 3)`, then reciprocity gives `s(3, 5)` and `s(5, 23)`
  have h53 : dedekindSum 5 3 = -1 / 18 := by
    rw [show (5 : ℤ) = -1 + 2 * 3 by norm_num, dedekindSum_add_mul_self, dedekindSum_neg,
      dedekindSum_one_left (by norm_num)]
    norm_num
  have h35 : dedekindSum 3 5 = 0 := by
    have := dedekindSum_add_dedekindSum (h := 3) (c := 5) (by norm_num) (by norm_num)
      (Int.isCoprime_iff_gcd_eq_one.mpr rfl)
    rw [h53] at this
    norm_num at this
    linarith
  have hs : dedekindSum 5 23 = 7 / 46 := by
    have := dedekindSum_add_dedekindSum (h := 5) (c := 23) (by norm_num) (by norm_num)
      (Int.isCoprime_iff_gcd_eq_one.mpr rfl)
    rw [show (23 : ℤ) = 3 + 4 * 5 by norm_num, dedekindSum_add_mul_self, h35] at this
    norm_num at this ⊢
    linarith
  have hK := etaMultiplier_eq_kroneckerSym_five_twentythree_mul hγ
  have hD : etaMultiplier γ =
      cexp (π * I * ((14 + 5) / (12 * 23) - dedekindSum 5 23 - 1 / 4)) := by
    rw [etaMultiplier_of_c_pos γ (by rw [h10]; norm_num), h00, h10, h11]
    norm_num
  refine ⟨hK, kroneckerSym_five_twentythree, hD, hs, ?_, ?_⟩
  · rw [hD, hs]
    congr 1
    push_cast
    ring
  · rw [hK, kroneckerSym_five_twentythree, Int.cast_neg, Int.cast_one, neg_one_mul]
    exact fun h ↦ Complex.exp_ne_zero _ (CharZero.neg_eq_self_iff.mp h)

/-- For `f = η(z) η(23 z)` and `γ = (14 3; 23 5)` the matrices of the eta factors are `γ₁ = γ` and
`γ₂₃ = (14 69; 1 5)`, with `ε(γ₁) = -e(1/3)` and `ε(γ₂₃) = e(2/3)`. So `ε(γ₁) ε(γ₂₃) = -1`, which
is `(-23 / 5)`, and `f ∣₁ γ = -f`. For `γ' ∈ Γ₀(23)` with `d = 1` or `d = 2`, where
`(-23 / d) = 1`, the factor is `1` and `f ∣₁ γ' = f`. -/
example (γ γ₂₃ : SL(2, ℤ)) (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![14, 3; 23, 5])
    (hγ₂₃ : (γ₂₃ : Matrix (Fin 2) (Fin 2) ℤ) = !![14, 69; 1, 5]) :
    etaMultiplier γ = -cexp (2 * π * I * (1 / 3)) ∧
      etaMultiplier γ₂₃ = cexp (2 * π * I * (2 / 3)) ∧
      etaMultiplier γ * etaMultiplier γ₂₃ = kroneckerSym (-23) 5 ∧ kroneckerSym (-23) 5 = -1 ∧
      (fun τ : ℍ ↦ etaQuotient 23 (fun _ ↦ 1) τ) ∣[(1 : ℤ)] γ =
        -(fun τ : ℍ ↦ etaQuotient 23 (fun _ ↦ 1) τ) ∧
      ∀ γ' ∈ Gamma0 23, γ' 1 1 = 1 ∨ γ' 1 1 = 2 →
        (fun τ : ℍ ↦ etaQuotient 23 (fun _ ↦ 1) τ) ∣[(1 : ℤ)] γ' =
          fun τ : ℍ ↦ etaQuotient 23 (fun _ ↦ 1) τ := by
  have h10 : γ 1 0 = 23 := by simp [hγ]
  have h11 : γ 1 1 = 5 := by simp [hγ]
  have hε : etaMultiplier γ = -cexp (2 * π * I * (1 / 3)) := by
    rw [etaMultiplier_eq_kroneckerSym_five_twentythree_mul hγ, kroneckerSym_five_twentythree,
      Int.cast_neg, Int.cast_one, neg_one_mul]
  have hε₂₃ : etaMultiplier γ₂₃ = cexp (2 * π * I * (2 / 3)) := by
    have h00₂₃ : γ₂₃ 0 0 = 14 := by simp [hγ₂₃]
    have h11₂₃ : γ₂₃ 1 1 = 5 := by simp [hγ₂₃]
    rw [etaMultiplier_of_c_eq_one γ₂₃ (by simp [hγ₂₃]), h00₂₃, h11₂₃]
    congr 1
    push_cast
    ring
  have hdiv := (by decide : Nat.Prime 23).divisors
  have hk := sum_exponents
  have h24 := dvd_sum_divisor_mul_exponents
  have h24' := dvd_sum_codivisor_mul_exponents
  refine ⟨hε, hε₂₃, ?_, kroneckerSym_neg_twentythree_five, ?_, fun γ' hγ' hd ↦ ?_⟩
  · rw [hε, hε₂₃, kroneckerSym_neg_twentythree_five, neg_mul, ← Complex.exp_add,
      show (2 * π * I * (1 / 3) + 2 * π * I * (2 / 3) : ℂ) = 2 * π * I by ring,
      Complex.exp_two_pi_mul_I]
    norm_num
  · have h1 : kroneckerSym (-1) 5 = 1 := by rw [kroneckerSym_of_odd _ (by decide)]; norm_num
    have h23 : kroneckerSym 23 5 = -1 := by rw [kroneckerSym_of_odd _ (by decide)]; norm_num
    rw [etaQuotient_slash_eq_smul (r := fun _ ↦ 1) hk h24 h24'
      (by rw [Gamma0_mem, h10]; decide), h11, hdiv, Finset.prod_pair (by norm_num)]
    simp [h1, h23, kroneckerSym_one_left]
  · rw [etaQuotient_slash_eq_smul (r := fun _ ↦ 1) hk h24 h24' hγ', hdiv,
      Finset.prod_pair (by norm_num)]
    rcases hd with hd | hd <;> rw [hd]
    · simp [kroneckerSym_one_right]
    · have h1 : kroneckerSym (-1) 2 = 1 := by
        rw [kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight]; decide
      have h23 : kroneckerSym 23 2 = 1 := by
        rw [kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight]; decide
      simp [h1, h23]

end TauCeti.Examples.EtaTwentyThree
