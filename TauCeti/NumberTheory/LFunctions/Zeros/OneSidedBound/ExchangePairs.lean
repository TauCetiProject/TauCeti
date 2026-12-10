/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LiftWeightCompatibility
public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeilData
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Row.Budget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Admissible

/-!
# The pairs of the three exchanges

Let `D` be admissible data with `m = 2 ^ e`, `r = 3 ^ e'`, `k = r + 1 - m`, `t = 5r`, and `υ₁` the
restriction to the norm-one ideles of the splitting character of Weil data `W` of the host field.
For `j ≤ m` the exchange pairs are critical pairs at the chosen places, with cutoff `t` and weight
bound `4b`: `p_* = (μ_j⁰ υ₁ ^ n, z_*)` with `z_* = 7 (m / 2) + ⌊k / 2⌋`,
`n = j + ⌊(t - 11m - 1) / 2⌋`, weight `-(κ_j - n)` and tame part `ω ^ j`; and
`p_± = (υ₁ ^ (-z_±) χ_M ^ (±j), z_±)` with `z₊ = m`, `z₋ = m / 2`, weight `-z_±` and tame part
`ω ^ (±j)`. The conditions follow from `m ≤ r`, `10 r ≤ r ^ 8` and `κ_j ≤ 2b`.

The product `Γ_j(ϑ)` of three values `L_*(𝒞 ∪ Q(ϑ), ·, z)` waits for `L_*(S, ν, e)` (roadmap
Conventions): the base change `x ↦ ν(x / x̄)` of a character of the norm-one torus presented as a
`TauCeti.LFunctions.Grossencharacter` at a modulus omitting exactly `S` and its conjugate, so that
`Grossencharacter.lValueProd` applies. That presentation is not yet available.

## Main definitions

* `AdmissibleData.signPoint`, `AdmissibleData.mainPairPoint`, `AdmissibleData.mainPairShift`:
  `z_±`, `z_*` and `n`.
* `AdmissibleData.mainExchangePair`, `AdmissibleData.signExchangePair`: the pairs `p_*`, `p_±`,
  with weights `negWeight_mainExchangePair`, `negWeight_signExchangePair`.

## Attribution

Adapts `New.Data.signPoint`, `New.Data.mainPairPoint` and `New.Data.exchangePair` (and states the
gap for `New.Data.heckeValueProd`) in `grh/src/New/OneLift/ComparisonOperator/ThreeExchanges.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC). The proofs
were written independently.
-/

public noncomputable section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "s" => 22 * D.e

/-- The points `z₊ = m` (for `true`) and `z₋ = m / 2` (for `false`). -/
def signPoint (plus : Bool) : ℕ := if plus then 2 ^ D.e else 2 ^ D.e / 2

/-- The point `z_* = 7 (m / 2) + ⌊k / 2⌋`. -/
def mainPairPoint : ℕ := 7 * (2 ^ D.e / 2) + (3 ^ D.e' + 1 - 2 ^ D.e) / 2

/-- The exponent `n = j + ⌊(t - 11m - 1) / 2⌋` of `υ₁` in the pair `p_*`. -/
def mainPairShift (j : ℕ) : ℕ := j + (5 * 3 ^ D.e' - 11 * 2 ^ D.e - 1) / 2

/-- The sign `±j` of the power of `χ_M` in `p_±`. -/
def signExponent (plus : Bool) (j : ℕ) : ℤ := if plus then j else -j

private theorem ten_mul_rank_le_halfGap : 10 * 3 ^ D.e' ≤ ((3 : ℕ) ^ D.e') ^ 8 := by
  have h10 : 10 ≤ 3 ^ D.e' := ((by decide : 10 ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff).trans
    ((Nat.le_self_pow (by decide) x).trans D.rank_mem.1)
  have h28 : (3 ^ D.e') ^ 2 ≤ ((3 : ℕ) ^ D.e') ^ 8 :=
    Nat.pow_le_pow_right (by positivity) (by decide)
  exact (Nat.mul_le_mul_right _ h10).trans ((sq _).symm.le.trans h28)

/-- `1 ≤ z_± ≤ m`. -/
theorem signPoint_mem_Icc (plus : Bool) : D.signPoint plus ∈ Set.Icc 1 (2 ^ D.e) := by
  have h : 2 ≤ 2 ^ D.e := Nat.le_self_pow D.e_pos.ne' 2
  cases plus
  exacts [⟨Nat.div_pos h two_pos, Nat.div_le_self _ _⟩, ⟨one_le_two.trans h, le_rfl⟩]

/-- `1 ≤ z_* ≤ t`. -/
theorem mainPairPoint_mem_Icc : D.mainPairPoint ∈ Set.Icc 1 (5 * 3 ^ D.e') := by
  have : 2 ≤ 2 ^ D.e := Nat.le_self_pow D.e_pos.ne' 2
  have := D.chainLength_le_rank
  simp only [mainPairPoint, Set.mem_Icc]
  generalize 2 ^ D.e = m at *
  generalize 3 ^ D.e' = r at *
  omega

/-- `κ_j ≤ 2b` for `j ≤ m`. -/
theorem liftWeight_le_two_mul_b {j : ℕ} (hj : j ≤ 2 ^ D.e) (v : (ZMod (P.q₁ s))ˣ) :
    D.liftWeight j v ≤ 2 * D.b := by
  have hbase : (if v ∈ D.bPlaces then D.b else x * D.b / D.x₁) ≤ D.b := by
    have hx₁ : x ≤ D.x₁ := by simpa using D.pow_x_le_x₁_of_le (n := 1) (by decide)
    split_ifs
    exacts [le_rfl, Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hx₁)]
  have h := D.shiftedWeight_le_two_mul hbase (i := 2 * j) (by omega)
  rw [liftWeight, initialLiftWeight_def]
  linarith

/-- `n + z_* ≤ κ_j` for `j ≤ m`. -/
theorem mainPairShift_add_mainPairPoint_le {j : ℕ} (hj : j ≤ 2 ^ D.e) (v : (ZMod (P.q₁ s))ˣ) :
    D.mainPairShift j + D.mainPairPoint ≤ D.liftWeight j v := by
  have hm := D.chainLength_le_rank
  have hsum : D.mainPairShift j + D.mainPairPoint ≤ 10 * 3 ^ D.e' := by
    simp only [mainPairShift, mainPairPoint]
    generalize 2 ^ D.e = m at *
    generalize 3 ^ D.e' = r at *
    omega
  rw [liftWeight, initialLiftWeight_def]
  calc _ ≤ 10 * 3 ^ D.e' := hsum
    _ ≤ ((3 : ℕ) ^ D.e') ^ 8 := ten_mul_rank_le_halfGap D
    _ ≤ _ := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

variable (W : WeilData (P.hostCMType (22 * D.e)))

/-- The character `μ_j⁰ υ₁ ^ n` of `p_*` has weight `-(κ_j - n)` and tame part `ω ^ j`. -/
theorem hasWeightTamePart_mainExchangePair {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    (P.hostCMType s).HasWeightTamePart
      (fun w ↦ -((D.liftWeight j (P.hostPlaceEquiv s w) - D.mainPairShift j : ℕ) : ℤ))
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ j)
      (D.liftCharZero W.υ.kerNormOneRestriction j *
        W.υ.kerNormOneRestriction ^ D.mainPairShift j) := by
  have hυ := W.isSplitting.hasWeightTamePart_kerNormOneRestriction (Q := D.auxiliaryPrimePlaces)
  convert (D.hasWeightTamePart_liftCharZero hυ j).mul (hυ.pow (D.mainPairShift j)) using 1
  · funext w
    have := D.mainPairShift_add_mainPairPoint_le hj (P.hostPlaceEquiv s w)
    simp [Nat.cast_sub (by omega : D.mainPairShift j ≤ D.liftWeight j (P.hostPlaceEquiv s w))]
    ring
  · funext w; simp

/-- The pair `p_* = (μ_j⁰ υ₁ ^ n, z_*)` of the third exchange, for `j ≤ m`; its weight and tame
part are given by `hasWeightTamePart_mainExchangePair`. -/
def mainExchangePair {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces (5 * 3 ^ D.e') (4 * D.b) where
  character := D.liftCharZero W.υ.kerNormOneRestriction j *
    W.υ.kerNormOneRestriction ^ D.mainPairShift j
  point := D.mainPairPoint
  apply_principal y hy := by
    simp [liftCharZero, ContinuousMonoidHom.pow_apply, ContinuousMonoidHom.zpow_apply,
      D.chiZero_apply_eq_one hy, D.chiM_apply_eq_one hy,
      W.υ.kerNormOneRestriction_apply_of_mem_principalSubgroup y hy]
  point_pos := D.mainPairPoint_mem_Icc.1
  point_le := D.mainPairPoint_mem_Icc.2
  exists_presentation := ⟨fun w ↦ D.liftWeight j (P.hostPlaceEquiv s w) - D.mainPairShift j,
    fun w ↦ D.completedAuxiliaryResidueChar w ^ j, fun w ↦ by
      have := D.mainPairShift_add_mainPairPoint_le hj (P.hostPlaceEquiv s w)
      have := D.liftWeight_le_two_mul_b hj (P.hostPlaceEquiv s w); dsimp only; omega,
    D.hasWeightTamePart_mainExchangePair W hj⟩

/-- The pair `p_*` has weight `-(κ_j - n)`. -/
theorem negWeight_mainExchangePair {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    (D.mainExchangePair W hj).negWeight =
      fun w ↦ D.liftWeight j (P.hostPlaceEquiv s w) - D.mainPairShift j :=
  CriticalPair.negWeight_eq_of_hasWeightTamePart _ (D.hasWeightTamePart_mainExchangePair W hj)

/-- The character `υ₁ ^ (-z_±) χ_M ^ (±j)` of `p_±` has weight `-z_±` and tame part
`ω ^ (±j)`. -/
theorem hasWeightTamePart_signExchangePair (plus : Bool) (j : ℕ) :
    (P.hostCMType s).HasWeightTamePart (fun _ ↦ -(D.signPoint plus : ℤ))
      (fun w : D.auxiliaryPrimePlaces ↦
        D.completedAuxiliaryResidueChar w ^ signExponent plus j)
      (W.υ.kerNormOneRestriction ^ (-(D.signPoint plus : ℤ)) *
        D.chiM ^ signExponent plus j) := by
  have hυ := W.isSplitting.hasWeightTamePart_kerNormOneRestriction (Q := D.auxiliaryPrimePlaces)
  convert (hυ.zpow (-(D.signPoint plus : ℤ))).mul
    (D.hasWeightTamePart_chiM.zpow (signExponent plus j)) using 1 <;> funext w <;> simp

/-- The pair `p_± = (υ₁ ^ (-z_±) χ_M ^ (±j), z_±)` of the first two exchanges, with `p₊` for
`true` and `p₋` for `false`; see `hasWeightTamePart_signExchangePair`. -/
def signExchangePair (plus : Bool) (j : ℕ) :
    CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces (5 * 3 ^ D.e') (4 * D.b) where
  character := W.υ.kerNormOneRestriction ^ (-(D.signPoint plus : ℤ)) *
    D.chiM ^ signExponent plus j
  point := D.signPoint plus
  apply_principal y hy := by
    simp [ContinuousMonoidHom.zpow_apply, D.chiM_apply_eq_one hy,
      W.υ.kerNormOneRestriction_apply_of_mem_principalSubgroup y hy]
  point_pos := (D.signPoint_mem_Icc plus).1
  point_le := (D.signPoint_mem_Icc plus).2.trans
    (D.chainLength_le_rank.trans (Nat.le_mul_of_pos_left _ (by decide)))
  exists_presentation := ⟨fun _ ↦ D.signPoint plus,
    fun w ↦ D.completedAuxiliaryResidueChar w ^ signExponent plus j, fun _ ↦ by
      have := (D.signPoint_mem_Icc plus).2
      have := D.chainLength_le_cutoff.trans (by simpa using D.pow_x_le_b (n := 1) (by decide))
      dsimp only; omega, by simpa using D.hasWeightTamePart_signExchangePair W plus j⟩

/-- The pair `p_±` has weight `-z_±` at every place. -/
theorem negWeight_signExchangePair (plus : Bool) (j : ℕ) :
    (D.signExchangePair W plus j).negWeight = fun _ ↦ D.signPoint plus :=
  CriticalPair.negWeight_eq_of_hasWeightTamePart _ (D.hasWeightTamePart_signExchangePair W plus j)

end TauCeti.OneSidedBound.AdmissibleData
