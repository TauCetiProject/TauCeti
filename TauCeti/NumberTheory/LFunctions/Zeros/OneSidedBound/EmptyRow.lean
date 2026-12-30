/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Level
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction

/-!
# Critical pairs with empty row

A critical pair has empty row when its negative weight equals its point at every infinite
place. At an even rank `n` between `2` and the cutoff `5 * 3 ^ D.e'`, an automorphic
weight-zero character with tame part at the auxiliary places gives such a pair at `n / 2`.
The twist by the Weil splitting character preserves the tame part.

## References

`AdmissibleData.exists_emptyRow` follows `New.Data.exists_hasEmptyRow` in
`grh/src/New/OneLift/HeckeValues/AlgebraicPartSize.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "s" => 22 * D.e
local notation "E" => P.hostField s
local notation "U" => normOneIdeles (maximalRealSubfield E) E

variable (W : WeilData (P.hostCMType (22 * D.e)))

/-- At every even rank `n` between `2` and `t`, an automorphic character `μ` of weight zero and
chosen tame part `ψ` gives a critical pair with point `n / 2`, negative weight `n / 2` at every
infinite place, and tame part `ψ`. Twisting back by the restriction of the Weil splitting
character recovers `μ`. -/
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
      ((W.υ.normOneRestriction : U →ₜ* Circle) ^ (-((n / 2 : ℕ) : ℤ)) * μ) y = 1 := by
    simp only [mul_apply, ContinuousMonoidHom.zpow_apply,
      W.υ.normOneRestriction_apply_of_mem_principalSubgroup y hy, hauto y hy, one_zpow, mul_one]
  have hz : 0 < n / 2 := by omega
  have ht : n / 2 ≤ 5 * 3 ^ D.e' := by omega
  have hB : n / 2 ≤ 4 * D.b := by omega
  refine ⟨CriticalPair.ofWeightZero hυ hμ hp hz ht hB, ?_,
    CriticalPair.ofWeightZero_negWeight hυ hμ hp hz ht hB,
    CriticalPair.ofWeightZero_hasWeightTamePart hυ hμ hp hz ht hB, ?_⟩
  · obtain ⟨m, hm⟩ := hn
    simp only [CriticalPair.ofWeightZero_point]
    omega
  · simp only [CriticalPair.ofWeightZero_character, zpow_neg, zpow_natCast, inv_mul_cancel_comm]

end TauCeti.OneSidedBound.AdmissibleData
