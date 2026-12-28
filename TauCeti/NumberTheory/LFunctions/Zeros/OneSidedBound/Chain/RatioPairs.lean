/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.MainPair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction

import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Admissible

/-!
# Ramified pairs of quotients and products of lift characters

Let `D` be admissible data with `m = 2 ^ e` lifts, `r = 3 ^ e'`, `t = 5 r` and weight gap
`Δ = 2 r ^ 8`, let `υ₁` be the restriction to the norm-one ideles of the splitting character of Weil
data `W` of the host field, and `μ_j⁰ = χ₀ (υ₁ ^ (-Δ) χ_M) ^ j` the character of the `j`-th lift at
the trivial twist, of weight `-κ_j`. Two families of characters built from the `μ_j⁰` give critical
pairs at the chosen places with the point `t`, the cutoff `t` and the weight bound `4b`:

* the quotients `μ_{i+n}⁰ / μ_i⁰ = (υ₁ ^ (-Δ) χ_M) ^ n` for `1 ≤ n ≤ 2 m`, which do not depend
  on `i`, have weight `-n Δ` and tame part `ω ^ n`;
* the products `μ_i⁰ μ_j⁰` for `i, j ≤ 2 m`, `(i, j) ≠ (0, 0)`, which have weight `-(κ_i + κ_j)` and
  tame part `ω ^ (i + j)`.

Both are ramified, since `ω` has order `q₂ > 8 m` at every chosen place. They are the pairs whose
partial L-values, twisted by the powers of an `m`-fold twist, enter the moduli of the constants of
a chain of theta lifts (the quotients) and of the turns of a path in the grids (the products).

## Main definitions

* `AdmissibleData.quotientPair`: the critical pair `((υ₁ ^ (-Δ) χ_M) ^ n, t)`.
* `AdmissibleData.productPair`: the critical pair `(μ_i⁰ μ_j⁰, t)`.

## Main results

* `AdmissibleData.quotientPair_character_eq_div`: the character of the first pair is
  `μ_{i+n}⁰ / μ_i⁰` for every `i`.
* `AdmissibleData.negWeight_quotientPair`, `AdmissibleData.negWeight_productPair`: the weights.
* `AdmissibleData.isRamified_quotientPair`, `AdmissibleData.isRamified_productPair`: both pairs are
  ramified.

## References

Adapted from `New.Data.quotientPair`, `New.Data.quotientPair_character` and
`New.Data.isRamified_quotientPair` in `src/New/Determinant/Chain/Moduli.lean`, and from
`New.Data.squarePair` and `New.Data.isRamified_squarePair` in
`src/New/Determinant/AuxiliaryForms/Turns.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "s" => 22 * D.e

variable (W : WeilData (P.hostCMType (22 * D.e)))

/-! ### Quotients of lift characters -/

/-- The pair `((υ₁ ^ (-Δ) χ_M) ^ n, t)` for `1 ≤ n ≤ 2 m`. Its character is `μ_{i+n}⁰ / μ_i⁰` for
every `i` (`quotientPair_character_eq_div`), and its weight is `-n Δ`. -/
def quotientPair {n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ 2 * 2 ^ D.e) :
    CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces (5 * 3 ^ D.e') (4 * D.b) where
  character := (W.υ.normOneRestriction ^ (-(2 * (((3 ^ D.e') ^ 8 : ℕ) : ℤ))) * D.chiM) ^ n
  point := 5 * 3 ^ D.e'
  apply_principal y hy := by
    simp [pow_apply, D.chiM_apply_eq_one hy,
      W.υ.normOneRestriction_apply_of_mem_principalSubgroup y hy]
  point_pos := by positivity
  point_le := le_rfl
  exists_presentation := ⟨fun _ ↦ 2 * n * (3 ^ D.e') ^ 8, _, fun w ↦ by
      have hκ := D.liftWeight_le_two_mul_b hnm (P.hostPlaceEquiv s w)
      rw [liftWeight_def] at hκ
      have h8 := D.five_mul_rank_le_halfGap
      have hn' : (3 ^ D.e') ^ 8 ≤ 2 * n * (3 ^ D.e') ^ 8 := Nat.le_mul_of_pos_left _ (by omega)
      dsimp only; omega,
    D.hasWeightTamePart_zpow_mul_chiM_pow
      (W.isSplitting.hasWeightTamePart_normOneRestriction (Q := D.auxiliaryPrimePlaces)) n⟩

section Quotient

variable {n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ 2 * 2 ^ D.e)

/-- The point of `quotientPair` is `t`. -/
@[simp] theorem quotientPair_point : (D.quotientPair W hn hnm).point = 5 * 3 ^ D.e' := (rfl)

/-- The character of `quotientPair` is `(υ₁ ^ (-Δ) χ_M) ^ n`. -/
@[simp] theorem quotientPair_character : (D.quotientPair W hn hnm).character =
    (W.υ.normOneRestriction ^ (-(2 * (((3 ^ D.e') ^ 8 : ℕ) : ℤ))) * D.chiM) ^ n := (rfl)

/-- For every `i`, the character of `quotientPair` is the quotient `μ_{i+n}⁰ / μ_i⁰` of two lift
characters. -/
theorem quotientPair_character_eq_div (i : ℕ) : (D.quotientPair W hn hnm).character =
    D.untwistedLiftChar W.υ.normOneRestriction (i + n) /
      D.untwistedLiftChar W.υ.normOneRestriction i :=
  (D.untwistedLiftChar_add_div_untwistedLiftChar _ i n).symm

/-- The pair `quotientPair` has weight `-n Δ` at every place. -/
@[simp] theorem negWeight_quotientPair :
    (D.quotientPair W hn hnm).negWeight = fun _ ↦ 2 * n * (3 ^ D.e') ^ 8 :=
  CriticalPair.negWeight_eq_of_hasWeightTamePart _ (D.hasWeightTamePart_zpow_mul_chiM_pow
    (W.isSplitting.hasWeightTamePart_normOneRestriction (Q := D.auxiliaryPrimePlaces)) n)

/-- The pair of a quotient of two different lift characters is ramified. -/
theorem isRamified_quotientPair : (D.quotientPair W hn hnm).IsRamified := by
  have hq : 8 * 2 ^ D.e < P.q₂ s := P.eight_mul_two_pow_lt_q₂ (by omega)
  exact isRamified_of_hasWeightTamePart_pow (Nat.not_dvd_of_pos_of_lt hn (by omega))
    (D.hasWeightTamePart_zpow_mul_chiM_pow
      (W.isSplitting.hasWeightTamePart_normOneRestriction (Q := D.auxiliaryPrimePlaces)) n)

end Quotient

/-! ### Products of lift characters -/

/-- The pair `(μ_i⁰ μ_j⁰, t)` for `i, j ≤ 2 m`, of weight `-(κ_i + κ_j)`. -/
def productPair {i j : ℕ} (hi : i ≤ 2 * 2 ^ D.e) (hj : j ≤ 2 * 2 ^ D.e) :
    CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces (5 * 3 ^ D.e') (4 * D.b) where
  character := D.untwistedLiftChar W.υ.normOneRestriction i *
    D.untwistedLiftChar W.υ.normOneRestriction j
  point := 5 * 3 ^ D.e'
  apply_principal y hy := by
    have hυ := W.υ.normOneRestriction_apply_of_mem_principalSubgroup y hy
    rw [mul_apply, D.untwistedLiftChar_apply_eq_one_of_mem_principalSubgroup i hy hυ,
      D.untwistedLiftChar_apply_eq_one_of_mem_principalSubgroup j hy hυ, one_mul]
  point_pos := by positivity
  point_le := le_rfl
  exists_presentation := ⟨fun w ↦ D.liftWeight i (P.hostPlaceEquiv s w) +
      D.liftWeight j (P.hostPlaceEquiv s w), _, fun w ↦ by
      have := D.two_mul_sq_add_lt_liftWeight i (P.hostPlaceEquiv s w)
      have := D.liftWeight_le_two_mul_b hi (P.hostPlaceEquiv s w)
      have := D.liftWeight_le_two_mul_b hj (P.hostPlaceEquiv s w)
      dsimp only; omega,
    D.hasWeightTamePart_untwistedLiftChar_mul_untwistedLiftChar
      (W.isSplitting.hasWeightTamePart_normOneRestriction (Q := D.auxiliaryPrimePlaces)) i j⟩

section Product

variable {i j : ℕ} (hi : i ≤ 2 * 2 ^ D.e) (hj : j ≤ 2 * 2 ^ D.e)

/-- The point of `productPair` is `t`. -/
@[simp] theorem productPair_point : (D.productPair W hi hj).point = 5 * 3 ^ D.e' := (rfl)

/-- The character of `productPair` is `μ_i⁰ μ_j⁰`. -/
@[simp] theorem productPair_character : (D.productPair W hi hj).character =
    D.untwistedLiftChar W.υ.normOneRestriction i *
      D.untwistedLiftChar W.υ.normOneRestriction j := (rfl)

/-- The pair `productPair` has weight `-(κ_i + κ_j)`. -/
@[simp] theorem negWeight_productPair : (D.productPair W hi hj).negWeight =
    fun w ↦ D.liftWeight i (P.hostPlaceEquiv s w) + D.liftWeight j (P.hostPlaceEquiv s w) :=
  CriticalPair.negWeight_eq_of_hasWeightTamePart _
    (D.hasWeightTamePart_untwistedLiftChar_mul_untwistedLiftChar
      (W.isSplitting.hasWeightTamePart_normOneRestriction (Q := D.auxiliaryPrimePlaces)) i j)

/-- The pair of a product `μ_i⁰ μ_j⁰` with `i, j ≤ 2 m` not both `0` is ramified. -/
theorem isRamified_productPair (hij : 0 < i + j) : (D.productPair W hi hj).IsRamified := by
  have hq : 8 * 2 ^ D.e < P.q₂ s := P.eight_mul_two_pow_lt_q₂ (by omega)
  exact isRamified_of_hasWeightTamePart_pow (Nat.not_dvd_of_pos_of_lt hij (by omega))
    (D.hasWeightTamePart_untwistedLiftChar_mul_untwistedLiftChar
      (W.isSplitting.hasWeightTamePart_normOneRestriction (Q := D.auxiliaryPrimePlaces)) i j)

end Product

end TauCeti.OneSidedBound.AdmissibleData
