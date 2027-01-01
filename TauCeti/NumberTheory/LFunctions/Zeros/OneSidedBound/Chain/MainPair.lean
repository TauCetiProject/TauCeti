/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TwistModulus
public import TauCeti.NumberTheory.ModularForms.ThetaLift.LValueData

import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder

/-!
# Main pairs are ramified

Let `D` be admissible data, with `m = 2 ^ D.e` lifts, `r = 3 ^ D.e'` the rank of the spaces of
the chain and cutoff `5 r`, and let `κ_j = D.liftWeight j` be the lift-weight parameter of the
`j`-th lift, so that the character of the `j`-th lift has weight `-κ_j`. The
critical pairs of `D` have tame support the set of chosen places `D.auxiliaryPrimePlaces`; their
cutoff `t` and weight bound `B` are arbitrary here, and the cutoff `5 r` of the data enters only
through the lower weight bound. A critical pair `p = (ν, z)` of `D` is a *main pair* for `j`
(`AdmissibleData.IsMainPair`) if `1 ≤ j ≤ m`, `m < z ≤ r`, `ν` has tame part `ω ^ j`
for the residue characters `ω` of the chosen places, and the weight `-c` of `ν` satisfies
`κ_j + r - 5 r ≤ c ≤ κ_j` at every infinite place.

The bound `10 ≤ z` follows from `m < z` (`AdmissibleData.IsMainPair.ten_le_point`), and lowering
the point of a main pair to any `z` with `m < z` gives a main pair
(`AdmissibleData.IsMainPair.lowerPoint`).

Since `ω` has order `q₂ > m` at every chosen place, `ω ^ j` is nontrivial there for `1 ≤ j ≤ m`,
and no chosen place is conjugate to a chosen place, so a main pair is ramified
(`AdmissibleData.IsMainPair.isRamified`, for `TauCeti.CriticalPair.IsRamified`). Ramification
makes the character tame for the moduli built from the chosen places, which is what lets the
L-value product identity for twists of ramified pairs apply to the critical pairs of the
individual lifts.

## Main definitions

* `AdmissibleData.IsMainPair`: main pairs for `j`.
* `AdmissibleData.IsMainPair.lValueData`: the rank-one lift data (`TauCeti.ThetaLift.LValueData`)
  of rank `2 z` attached to a main pair `p = (ν, z)` and an `ℓ`-fold twist `ξ` (here `ℓ` is an
  arbitrary twist multiplicity, not the lift count `m = 2 ^ D.e`).

## Main results

* `AdmissibleData.isRamified_of_hasWeightTamePart_zpow`: a critical pair with tame part `ω ^ n`,
  `n ∈ ℤ`, `q₂ ∤ |n|`, is ramified; `isRamified_of_hasWeightTamePart_pow` is the case `n ∈ ℕ`.
* `AdmissibleData.IsMainPair.isRamified`: a main pair is ramified.
* `AdmissibleData.IsMainPair.ten_le_point`, `AdmissibleData.IsMainPair.lowerPoint`: the point
  bound, and lowering the point.
* `AdmissibleData.IsMainPair.negWeight_sub_point_mem_Icc`: at every infinite place, the row
  length `p.negWeight w - p.point` lies in `[cutoffWeight w, cutoffWeight w + x ^ 42]`.

## Provenance

`New.Data.CriticalPair.IsMainPair` and `New.Data.CriticalPair.IsMainPair.isRamified` in
[`New/Determinant/Twist/FitTwists.lean`][fit-twists] of grh-lean (Apache 2.0, Copyright 2026
Anthropic PBC), with the order argument of `New.Data.chiMLocal_zpow_ne_one_iff_isChosen` in
[`New/UpperBound/Objects/LiftChains.lean`][lift-chains], and
`New.Data.CriticalPair.IsMainPair.negWeight_sub_z_mem_Icc` in
[`New/OneLift/HeckeValues/AlgebraicPartSize.lean`][alg-part-size]. There a pair carries its tame
part as data and the point condition `10 ≤ z` is `HasLiftRank (RankOneIndex z)`; here the bound
is derived from `m < z`, the tame part is given by a presentation as in `TauCeti.CriticalPair`,
and the row-length interval is stated in `ℕ`.

[fit-twists]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/FitTwists.lean
[lift-chains]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean
[alg-part-size]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/HeckeValues/AlgebraicPartSize.lean
-/

public section

open NumberField IsDedekindDomain
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
  {t B : ℕ}

local notation "s" => 22 * D.e
local notation "E" => P.hostField s

/-- A critical pair `p = (ν, z)` of `D` is a **main pair** for `j`: with `m = 2 ^ D.e` and
`r = 3 ^ D.e'`, we have `1 ≤ j ≤ m`, `m < z ≤ r`, `ν` has tame part `ω ^ j` for the
residue characters `ω` of the chosen places, and the weight `-c` of `ν` satisfies
`κ_j + r - 5 r ≤ c ≤ κ_j` at every infinite place, `κ_j = D.liftWeight j`. -/
structure IsMainPair (p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B) (j : ℕ) :
    Prop where
  /-- The index satisfies `1 ≤ j`. -/
  one_le_index : 1 ≤ j
  /-- The index satisfies `j ≤ m`. -/
  index_le_two_pow : j ≤ 2 ^ D.e
  /-- The point satisfies `m < z`. -/
  two_pow_lt_point : 2 ^ D.e < p.point
  /-- The point satisfies `z ≤ r`. -/
  point_le_three_pow : p.point ≤ 3 ^ D.e'
  /-- `ν` has tame part `ω ^ j`. -/
  hasWeightTamePart : (P.hostCMType s).HasWeightTamePart (fun w ↦ -(p.negWeight w : ℤ))
    (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ j) p.character
  /-- The upper bound `c ≤ κ_j` at each infinite place. -/
  negWeight_le (w : InfinitePlace E) : p.negWeight w ≤ D.liftWeight j (P.hostPlaceEquiv s w)
  /-- The lower bound `κ_j + r - 5 r ≤ c` at each infinite place, written without subtraction. -/
  le_negWeight (w : InfinitePlace E) :
    D.liftWeight j (P.hostPlaceEquiv s w) + 3 ^ D.e' ≤ p.negWeight w + 5 * 3 ^ D.e'

variable {D} in
/-- The point of a main pair satisfies `10 ≤ z`: `m ^ 2 ≥ x ≥ 3 ^ 8`, so `m ≥ 81`. -/
theorem IsMainPair.ten_le_point {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B}
    {j : ℕ} (hp : D.IsMainPair p j) : 10 ≤ p.point := by
  have hx : x ≤ (2 ^ D.e) ^ 2 := D.chainLength_sq_mem.1
  have h8 : 6561 ≤ x := by simpa using D.three_pow_eight_le_cutoff
  have hz := hp.two_pow_lt_point
  by_contra h
  have hm : 2 ^ D.e ≤ 9 := by omega
  have h9 : (2 ^ D.e) ^ 2 ≤ 9 ^ 2 := Nat.pow_le_pow_left hm 2
  omega

variable {D} in
/-- At every infinite place `w`, the row length `p.negWeight w - p.point` of a main pair
`p = (ν, z)` for `j` lies between the cutoff weight `κ(w)` and `κ(w) + x ^ 42`. -/
theorem IsMainPair.negWeight_sub_point_mem_Icc
    {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B} {j : ℕ}
    (hp : D.IsMainPair p j) (w : InfinitePlace E) :
    p.negWeight w - p.point ∈
      Set.Icc (D.cutoffWeight (P.hostPlaceEquiv s w))
        (D.cutoffWeight (P.hostPlaceEquiv s w) + x ^ 42) := by
  have hgap := D.cutoffWeight_add_five_mul_rank_le_liftWeight j (P.hostPlaceEquiv s w)
  have hle := hp.le_negWeight w
  have hge := hp.negWeight_le w
  have hz := hp.point_le_three_pow
  have hup := D.liftWeight_le_cutoffWeight_add_pow (j := j)
    (hp.index_le_two_pow.trans (Nat.le_mul_of_pos_left _ (by decide))) (P.hostPlaceEquiv s w)
  exact ⟨by omega, by omega⟩

variable {D} in
/-- Lowering the point of a main pair for `j` to any `z` with `m < z` gives a main pair for `j`. -/
theorem IsMainPair.lowerPoint {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B}
    {j : ℕ} (hp : D.IsMainPair p j) {z : ℕ} (hz : 0 < z)
    (hzp : z ≤ p.point) (hmz : 2 ^ D.e < z) : D.IsMainPair (p.lowerPoint z hz hzp) j where
  one_le_index := hp.one_le_index
  index_le_two_pow := hp.index_le_two_pow
  two_pow_lt_point := by rw [CriticalPair.lowerPoint_point]; exact hmz
  point_le_three_pow := by
    rw [CriticalPair.lowerPoint_point]; exact hzp.trans hp.point_le_three_pow
  hasWeightTamePart := by simpa using hp.hasWeightTamePart
  negWeight_le w := by simpa using hp.negWeight_le w
  le_negWeight w := by simpa using hp.le_negWeight w

variable {D} in
/-- A critical pair whose character has tame part `ω ^ n` for an integer `n` with `q₂ ∤ |n|` is
ramified: no chosen place is conjugate to a chosen place, and `ω` has order `q₂` at every chosen
place. -/
theorem isRamified_of_hasWeightTamePart_zpow
    {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B} {c : InfinitePlace E → ℕ} {n : ℤ}
    (hn : ¬ P.q₂ s ∣ n.natAbs)
    (h : (P.hostCMType s).HasWeightTamePart (fun w ↦ -(c w : ℤ))
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ n) p.character) :
    p.IsRamified := by
  obtain rfl := p.negWeight_eq_of_hasWeightTamePart h
  refine p.isRamified_iff.2
    ⟨fun w hw ↦ D.conjPlace_notMem_auxiliaryPrimePlaces hw, _, h, fun w ↦ ?_⟩
  have h_ne := (D.completedAuxiliaryResidueChar_pow_ne_one_iff w n.natAbs).2 ⟨w.property, hn⟩
  rcases Int.natAbs_eq n with h_eq | h_eq <;> rw [h_eq] <;> simpa using h_ne

variable {D} in
/-- A critical pair whose character has tame part `ω ^ n` with `q₂ ∤ n` is ramified. -/
theorem isRamified_of_hasWeightTamePart_pow
    {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B} {c : InfinitePlace E → ℕ} {n : ℕ}
    (hn : ¬ P.q₂ s ∣ n)
    (h : (P.hostCMType s).HasWeightTamePart (fun w ↦ -(c w : ℤ))
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ n) p.character) :
    p.IsRamified :=
  isRamified_of_hasWeightTamePart_zpow (n := n) (by simpa using hn) (by simpa using h)

variable {D} in
/-- **A main pair is ramified.** Its tame part is `ω ^ j`, and `1 ≤ j ≤ m < q₂`. -/
theorem IsMainPair.isRamified {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B}
    {j : ℕ} (hp : D.IsMainPair p j) : p.IsRamified := by
  have hq : 8 * 2 ^ D.e < P.q₂ s := P.eight_mul_two_pow_lt_q₂ (by omega)
  have hj := hp.index_le_two_pow
  exact isRamified_of_hasWeightTamePart_pow
    (Nat.not_dvd_of_pos_of_lt hp.one_le_index (by omega)) hp.hasWeightTamePart

variable {D} in
/-- The rank-one lift data (`TauCeti.ThetaLift.LValueData`) of target rank `2 z` attached to a
main pair `p = (ν, z)` for `j` and an `ℓ`-fold twist `ξ` at level `p₀ p₁ N` (here `ℓ` is an
arbitrary twist multiplicity, not the lift count `m = 2 ^ D.e`). -/
noncomputable def IsMainPair.lValueData
    {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B} {j : ℕ} (hp : D.IsMainPair p j)
    {ℓ : ℕ} (ξ : GlobalNumberFields.MFoldTwist E (D.p₀ * D.p₁ * D.N) ℓ) :
    ThetaLift.LValueData (P.hostCMType s) (2 * p.point) :=
  ThetaLift.LValueData.ofCriticalPair p
    (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ j)
    hp.hasWeightTamePart ξ.toTameCharacter
    (D.disjoint_auxiliaryPrimePlaces_modulus ξ)
    (fun _ hw ↦ D.conjPlace_notMem_disjUnion ξ hw)

variable {D} in
/-- `IsMainPair.lValueData` is the specialization of `LValueData.ofCriticalPair` to `p`, `ω ^ j`,
and `ξ`. -/
theorem IsMainPair.lValueData_def
    {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B} {j : ℕ} (hp : D.IsMainPair p j)
    {ℓ : ℕ} (ξ : GlobalNumberFields.MFoldTwist E (D.p₀ * D.p₁ * D.N) ℓ) :
    hp.lValueData ξ =
      ThetaLift.LValueData.ofCriticalPair p
        (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ j)
        hp.hasWeightTamePart ξ.toTameCharacter
        (D.disjoint_auxiliaryPrimePlaces_modulus ξ)
        (fun _ hw ↦ D.conjPlace_notMem_disjUnion ξ hw) :=
  (rfl)

variable {D} in
@[simp]
theorem IsMainPair.lValueData_chosen
    {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B} {j : ℕ} (hp : D.IsMainPair p j)
    {ℓ : ℕ} (ξ : GlobalNumberFields.MFoldTwist E (D.p₀ * D.p₁ * D.N) ℓ) :
    (hp.lValueData ξ).chosen = D.auxiliaryPrimePlaces :=
  ThetaLift.LValueData.ofCriticalPair_chosen ..

variable {D} in
@[simp]
theorem IsMainPair.lValueData_twist
    {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B} {j : ℕ} (hp : D.IsMainPair p j)
    {ℓ : ℕ} (ξ : GlobalNumberFields.MFoldTwist E (D.p₀ * D.p₁ * D.N) ℓ) :
    (hp.lValueData ξ).twist = ξ.modulus :=
  ThetaLift.LValueData.ofCriticalPair_twist ..

variable {D} in
@[simp]
theorem IsMainPair.lValueData_rowLength
    {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B} {j : ℕ} (hp : D.IsMainPair p j)
    {ℓ : ℕ} (ξ : GlobalNumberFields.MFoldTwist E (D.p₀ * D.p₁ * D.N) ℓ) (τ : InfinitePlace E) :
    (hp.lValueData ξ).rowLength τ = p.negWeight τ - p.point :=
  ThetaLift.LValueData.ofCriticalPair_rowLength ..

variable {D} in
@[simp]
theorem IsMainPair.lValueData_character
    {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B} {j : ℕ} (hp : D.IsMainPair p j)
    {ℓ : ℕ} (ξ : GlobalNumberFields.MFoldTwist E (D.p₀ * D.p₁ * D.N) ℓ) :
    (hp.lValueData ξ).character = p.character * ξ.toTameCharacter.toContinuousMonoidHom :=
  ThetaLift.LValueData.ofCriticalPair_character ..

variable {D} in
@[simp]
theorem IsMainPair.lValueData_tamePart
    {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B} {j : ℕ} (hp : D.IsMainPair p j)
    {ℓ : ℕ} (ξ : GlobalNumberFields.MFoldTwist E (D.p₀ * D.p₁ * D.N) ℓ) :
    (hp.lValueData ξ).tamePart =
      CMType.extendTamePart
          (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ j) *
        CMType.extendTamePart ξ.toTameCharacter.residueCharacter :=
  ThetaLift.LValueData.ofCriticalPair_tamePart ..

variable {D} in
/-- The tame part of `hp.lValueData ξ` at a level place `w` is `ω_w ^ j` times the residue
character of `ξ` at `w`; the first factor is trivial off the chosen places and the second off the
modulus of `ξ`. -/
theorem IsMainPair.lValueData_tamePart_apply
    {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B} {j : ℕ} (hp : D.IsMainPair p j)
    {ℓ : ℕ} (ξ : GlobalNumberFields.MFoldTwist E (D.p₀ * D.p₁ * D.N) ℓ)
    (w : (hp.lValueData ξ).chosen.disjUnion (hp.lValueData ξ).twist (hp.lValueData ξ).disjoint) :
    (hp.lValueData ξ).tamePart w =
      D.completedAuxiliaryResidueChar w.val ^ j * ξ.toTameCharacter.residueCharacterAt w.val := by
  rw [lValueData_tamePart, extendTamePart_mul_extendTamePart_apply]

end TauCeti.OneSidedBound.AdmissibleData
