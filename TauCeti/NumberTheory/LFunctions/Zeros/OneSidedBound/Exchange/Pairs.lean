/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LiftWeightCompatibility
public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction

/-!
# The pairs of the three exchanges

Let `D` be admissible data with `m = 2 ^ e`, `r = 3 ^ e'`, `k = r + 1 - m`, `t = 5r`, and `υ₁` the
restriction to the norm-one ideles of the splitting character of Weil data `W` of the host field.
For `j ≤ m` the exchange pairs are critical pairs at the chosen places, with cutoff `t` and weight
bound `4b`: `p_* = (μ_j⁰ υ₁ ^ n, z_*)` with `z_* = 7 (m / 2) + ⌊k / 2⌋`,
`n = j + ⌊(t - 11m - 1) / 2⌋`, weight `-(κ_j - n)` and tame part `ω ^ j`; and
`p_± = (υ₁ ^ (-z_±) χ_M ^ (±j), z_±)` with `z₊ = m`, `z₋ = m / 2`, weight `-z_±` and tame part
`ω ^ (±j)`. The conditions follow from `m ≤ r`, `10 r ≤ r ^ 8` and `κ_j ≤ 2b`.
`AdmissibleData.exists_emptyRow` gives the empty-row pair at half an even rank between `2` and `t`.

## Main definitions

* `AdmissibleData.signPoint`, `AdmissibleData.mainPairPoint`, `AdmissibleData.mainPairShift`:
  `z_±`, `z_*` and `n`.
* `AdmissibleData.mainExchangePair`, `AdmissibleData.signExchangePair`: the pairs `p_*`, `p_±`,
  with weights `negWeight_mainExchangePair`, `negWeight_signExchangePair`.

## References

`AdmissibleData.exists_emptyRow` follows `New.Data.exists_hasEmptyRow` in
`grh/src/New/OneLift/HeckeValues/AlgebraicPartSize.lean` at the revision below.
Adapts `New.Data.signPoint`, `New.Data.mainPairPoint` and `New.Data.exchangePair` in
`grh/src/New/OneLift/ComparisonOperator/ThreeExchanges.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC). The proofs
were written independently.
-/

public noncomputable section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "s" => 22 * D.e
local notation "E" => P.hostField s
local notation "U" => normOneIdeles (maximalRealSubfield E) E

/-- The points `z₊ = m` (for `true`) and `z₋ = m / 2` (for `false`). -/
def signPoint (plus : Bool) : ℕ := if plus then 2 ^ D.e else 2 ^ D.e / 2

/-- The point `z_* = 7 (m / 2) + ⌊k / 2⌋`. -/
def mainPairPoint : ℕ := 7 * (2 ^ D.e / 2) + (3 ^ D.e' + 1 - 2 ^ D.e) / 2

/-- The exponent `n = j + ⌊(t - 11m - 1) / 2⌋` of `υ₁` in the pair `p_*`. The natural subtraction
does not truncate: `m ≤ x` (`chainLength_le_cutoff`) and `r ≥ x ^ 5` (`rank_mem`). -/
def mainPairShift (j : ℕ) : ℕ := j + (5 * 3 ^ D.e' - 11 * 2 ^ D.e - 1) / 2

/-- `z₊ = m`. -/
@[simp] theorem signPoint_true : D.signPoint true = 2 ^ D.e := (rfl)

/-- `z₋ = m / 2`. -/
@[simp] theorem signPoint_false : D.signPoint false = 2 ^ D.e / 2 := (rfl)

/-- The defining formula of `z_*`. -/
theorem mainPairPoint_def : D.mainPairPoint = 7 * (2 ^ D.e / 2) + (3 ^ D.e' + 1 - 2 ^ D.e) / 2 :=
  (rfl)

/-- The defining formula of `n`. -/
theorem mainPairShift_def (j : ℕ) :
    D.mainPairShift j = j + (5 * 3 ^ D.e' - 11 * 2 ^ D.e - 1) / 2 := (rfl)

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

/-- `n + z_* ≤ κ_j`. -/
theorem mainPairShift_add_mainPairPoint_le (j : ℕ) (v : (ZMod (P.q₁ s))ˣ) :
    D.mainPairShift j + D.mainPairPoint ≤ D.liftWeight j v := by
  have hm := D.chainLength_le_rank
  have hsum : D.mainPairShift j + D.mainPairPoint ≤ 10 * 3 ^ D.e' + j := by
    simp only [mainPairShift, mainPairPoint]
    generalize 2 ^ D.e = m at *
    generalize 3 ^ D.e' = r at *
    omega
  have h10 : 10 ≤ 3 ^ D.e' := ((by decide : 10 ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff).trans
    ((Nat.le_self_pow (by decide) x).trans D.rank_mem.1)
  have h8 : 10 * 3 ^ D.e' ≤ ((3 : ℕ) ^ D.e') ^ 8 := by
    nlinarith [Nat.pow_le_pow_right (by positivity : 0 < 3 ^ D.e') (by decide : 2 ≤ 8)]
  have hj : j ≤ 2 * j * ((3 : ℕ) ^ D.e') ^ 8 :=
    (Nat.le_mul_of_pos_left j two_pos).trans (Nat.le_mul_of_pos_right _ (by positivity))
  rw [liftWeight_def, initialLiftWeight_def]
  exact (hsum.trans (Nat.add_le_add h8 hj)).trans (Nat.add_le_add_right (Nat.le_add_left _ _) _)

variable (W : WeilData (P.hostCMType (22 * D.e)))

/-- The character `μ_j⁰ υ₁ ^ n` of `p_*` has weight `-(κ_j - n)` and tame part `ω ^ j`. -/
theorem hasWeightTamePart_untwistedLiftChar_mul_pow (j : ℕ) :
    (P.hostCMType s).HasWeightTamePart
      (fun w ↦ -((D.liftWeight j (P.hostPlaceEquiv s w) - D.mainPairShift j : ℕ) : ℤ))
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ j)
      (D.untwistedLiftChar W.υ.normOneRestriction j *
        W.υ.normOneRestriction ^ D.mainPairShift j) := by
  have hυ := W.isSplitting.hasWeightTamePart_normOneRestriction (Q := D.auxiliaryPrimePlaces)
  convert (D.hasWeightTamePart_untwistedLiftChar hυ j).mul (hυ.pow (D.mainPairShift j))
    using 1
  · funext w
    simp [Nat.cast_sub ((Nat.le_add_right _ _).trans (D.mainPairShift_add_mainPairPoint_le j _))]
    ring
  · funext w; simp

/-- The pair `p_* = (μ_j⁰ υ₁ ^ n, z_*)` of the third exchange, for `j ≤ m`. -/
def mainExchangePair {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces (5 * 3 ^ D.e') (4 * D.b) where
  character := D.untwistedLiftChar W.υ.normOneRestriction j *
    W.υ.normOneRestriction ^ D.mainPairShift j
  point := D.mainPairPoint
  apply_principal y hy := by
    have hυ := W.υ.normOneRestriction_apply_of_mem_principalSubgroup y hy
    rw [mul_apply, pow_apply, D.untwistedLiftChar_apply_eq_one_of_mem_principalSubgroup j hy hυ,
      hυ, one_pow, one_mul]
  point_pos := D.mainPairPoint_mem_Icc.1
  point_le := D.mainPairPoint_mem_Icc.2
  exists_presentation := ⟨fun w ↦ D.liftWeight j (P.hostPlaceEquiv s w) - D.mainPairShift j,
    fun w ↦ D.completedAuxiliaryResidueChar w ^ j, fun w ↦ by
      have := D.mainPairShift_add_mainPairPoint_le j (P.hostPlaceEquiv s w)
      have := D.liftWeight_le_two_mul_b (by omega : j ≤ 2 * 2 ^ D.e) (P.hostPlaceEquiv s w)
      dsimp only; omega,
    D.hasWeightTamePart_untwistedLiftChar_mul_pow W j⟩

/-- The point of `p_*` is `z_*`. -/
@[simp] theorem mainExchangePair_point {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    (D.mainExchangePair W hj).point = D.mainPairPoint := (rfl)

/-- The character of `p_*` is `μ_j⁰ υ₁ ^ n`. -/
@[simp] theorem mainExchangePair_character {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    (D.mainExchangePair W hj).character = D.untwistedLiftChar W.υ.normOneRestriction j *
      W.υ.normOneRestriction ^ D.mainPairShift j := (rfl)

/-- The pair `p_*` has weight `-(κ_j - n)`. -/
theorem negWeight_mainExchangePair {j : ℕ} (hj : j ≤ 2 ^ D.e) :
    (D.mainExchangePair W hj).negWeight =
      fun w ↦ D.liftWeight j (P.hostPlaceEquiv s w) - D.mainPairShift j :=
  CriticalPair.negWeight_eq_of_hasWeightTamePart _
    (D.hasWeightTamePart_untwistedLiftChar_mul_pow W j)

/-- The character `υ₁ ^ (-z_±) χ_M ^ (±j)` of `p_±` has weight `-z_±` and tame part
`ω ^ (±j)`. -/
theorem hasWeightTamePart_zpow_mul_chiM_zpow (plus : Bool) (j : ℕ) :
    (P.hostCMType s).HasWeightTamePart (fun _ ↦ -(D.signPoint plus : ℤ))
      (fun w : D.auxiliaryPrimePlaces ↦
        D.completedAuxiliaryResidueChar w ^ (if plus then (j : ℤ) else -j))
      (W.υ.normOneRestriction ^ (-(D.signPoint plus : ℤ)) *
        D.chiM ^ (if plus then (j : ℤ) else -j)) := by
  have hυ := W.isSplitting.hasWeightTamePart_normOneRestriction (Q := D.auxiliaryPrimePlaces)
  convert hυ.zpow_mul_of_weight_one
    (D.hasWeightTamePart_chiM.zpow (if plus then (j : ℤ) else -j)) (-(D.signPoint plus : ℤ)) using 1
  funext w
  cases plus <;> simp

private theorem zpow_mul_apply_one {υ μ : U →ₜ* Circle} (k : ℤ) {y : U}
    (hυ : υ y = 1) (hμ : μ y = 1) : (υ ^ k * μ) y = 1 := by
  rw [mul_apply, ContinuousMonoidHom.zpow_apply, hυ, hμ, one_zpow, mul_one]

/-- The pair `p_± = (υ₁ ^ (-z_±) χ_M ^ (±j), z_±)` of the first two exchanges, with `p₊` for
`true` and `p₋` for `false`; see `hasWeightTamePart_zpow_mul_chiM_zpow`. -/
def signExchangePair (plus : Bool) (j : ℕ) :
    CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces (5 * 3 ^ D.e') (4 * D.b) := by
  let k : ℤ := if plus then (j : ℤ) else -j
  have hψ := funext fun w : D.auxiliaryPrimePlaces ↦ map_zpow (Pi.evalMonoidHom _ w)
    (fun u : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar u) k
  simp only [Pi.evalMonoidHom_apply] at hψ
  have hχ : (P.hostCMType s).HasWeightTamePart 0
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ k) (D.chiM ^ k) := by
    simpa only [← Pi.zero_def, smul_zero, hψ] using D.hasWeightTamePart_chiM.zpow k
  have hz := D.signPoint_mem_Icc plus
  refine CriticalPair.ofWeightZero W.isSplitting.hasWeightTamePart_normOneRestriction hχ ?_
    (Nat.succ_le_iff.mp hz.1) (hz.2.trans (D.chainLength_le_rank.trans (by omega))) ?_
  · intro y hy
    refine D.zpow_mul_apply_one _ (W.υ.normOneRestriction_apply_of_mem_principalSubgroup y hy) ?_
    rw [ContinuousMonoidHom.zpow_apply, D.chiM_apply_eq_one hy, one_zpow]
  · have hb : x ≤ D.b := by simpa only [pow_one] using D.pow_x_le_b (n := 1) (by decide)
    exact hz.2.trans (D.chainLength_le_cutoff.trans (hb.trans (by omega)))

/-- The point of `p_±` is `z_±`. -/
@[simp] theorem signExchangePair_point (plus : Bool) (j : ℕ) :
    (D.signExchangePair W plus j).point = D.signPoint plus := by
  simp only [signExchangePair, CriticalPair.ofWeightZero_projections]

/-- The character of `p_±` is `υ₁ ^ (-z_±) χ_M ^ (±j)`. -/
@[simp] theorem signExchangePair_character (plus : Bool) (j : ℕ) :
    (D.signExchangePair W plus j).character =
      W.υ.normOneRestriction ^ (-(D.signPoint plus : ℤ)) *
        D.chiM ^ (if plus then (j : ℤ) else -j) := by
  simp only [signExchangePair, CriticalPair.ofWeightZero_projections]

/-- The pair `p_±` has weight `-z_±` at every place. -/
theorem negWeight_signExchangePair (plus : Bool) (j : ℕ) :
    (D.signExchangePair W plus j).negWeight = fun _ ↦ D.signPoint plus :=
  by rw [signExchangePair, CriticalPair.ofWeightZero_negWeight]

/-- At every even rank `n` between `2` and `t`, an automorphic character `μ` of weight zero and
chosen tame part `ψ` gives a critical pair with point `n / 2`, constant negative weight `n / 2`,
and tame part `ψ`. Twisting back by the restriction of the Weil splitting character recovers `μ`. -/
theorem exists_emptyRow {n : ℕ} (hn : Even n) (htwo : 2 ≤ n) (hnt : n ≤ 5 * 3 ^ D.e')
    {μ : U →ₜ* Circle}
    {ψ : (v : D.auxiliaryPrimePlaces) → (IsLocalRing.ResidueField
      (v.val.adicCompletionIntegers E))ˣ →* Circle}
    (hμ : (P.hostCMType s).HasWeightTamePart 0 ψ μ)
    (hauto : ∀ y : U, y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ y = 1) :
    ∃ p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces (5 * 3 ^ D.e') (4 * D.b),
      2 * p.point = n ∧ p.negWeight = (fun _ ↦ n / 2) ∧
        (P.hostCMType s).HasWeightTamePart (fun _ ↦ -((n / 2 : ℕ) : ℤ)) ψ p.character ∧
        p.character * W.υ.normOneRestriction ^ (n / 2) = μ := by
  have hr : 3 ^ D.e' ≤ D.b := calc
    _ ≤ 3 * x ^ 5 := D.rank_mem.2
    _ ≤ x ^ 6 := by simpa only [pow_succ' x 5] using
      Nat.mul_le_mul_right (x ^ 5) ((by decide : 3 ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff)
    _ ≤ D.b := D.pow_x_le_b (by decide)
  have hυ := W.isSplitting.hasWeightTamePart_normOneRestriction (Q := D.auxiliaryPrimePlaces)
  have hp (y : U) (hy : y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) :
      ((W.υ.normOneRestriction : U →ₜ* Circle) ^ (-((n / 2 : ℕ) : ℤ)) * μ) y = 1 :=
    D.zpow_mul_apply_one _ (W.υ.normOneRestriction_apply_of_mem_principalSubgroup y hy) (hauto y hy)
  have hz : 0 < n / 2 := by omega
  have ht : n / 2 ≤ 5 * 3 ^ D.e' := by omega
  have hB : n / 2 ≤ 4 * D.b := by omega
  refine ⟨CriticalPair.ofWeightZero hυ hμ hp hz ht hB, ?_,
    CriticalPair.ofWeightZero_negWeight hυ hμ hp hz ht hB,
    CriticalPair.ofWeightZero_hasWeightTamePart hυ hμ hp hz ht hB, ?_⟩
  · obtain ⟨m, hm⟩ := hn
    simp only [CriticalPair.ofWeightZero_projections]
    omega
  · simp only [CriticalPair.ofWeightZero_projections, zpow_neg, zpow_natCast, inv_mul_cancel_comm]

end TauCeti.OneSidedBound.AdmissibleData
