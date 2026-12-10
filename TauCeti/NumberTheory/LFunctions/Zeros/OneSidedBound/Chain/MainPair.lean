/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LiftWeightCompatibility
public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair

/-!
# Main pairs are ramified

Let `D` be admissible data, with `m = 2 ^ D.e` lifts of rank `r = 3 ^ D.e'` and cutoff
`5 r`, and let `κ_j = D.liftWeight j` be the weight of the character of the `j`-th lift. The
critical pairs of `D` have tame support the set of chosen places `D.auxiliaryPrimePlaces`; their
cutoff `t` and weight bound `B` are arbitrary here, and the cutoff `5 r` of the data enters only
through the lower weight bound. A critical pair `p = (ν, z)` of `D` is a *main pair* for `j`
(`AdmissibleData.IsMainPair`) if `1 ≤ j ≤ m`, `10 ≤ z`, `m < z ≤ r`, `ν` has tame part `ω ^ j`
for the residue characters `ω` of the chosen places, and the weight `-c` of `ν` satisfies
`κ_j + r - 5 r ≤ c ≤ κ_j` at every infinite place.

Since `ω` has order `q₂ > m` at every chosen place, `ω ^ j` is nontrivial there for `1 ≤ j ≤ m`,
so `ν` has a tame part, with the pair's weight, that is nontrivial exactly at the chosen places: a
main pair is ramified (`AdmissibleData.IsMainPair.isRamified`, for
`TauCeti.CriticalPair.IsRamified`).

## Main definitions

* `AdmissibleData.IsMainPair`: main pairs for `j`.

## Main results

* `AdmissibleData.IsMainPair.isRamified`: a main pair is ramified.

## Provenance

`New.Data.CriticalPair.IsMainPair` and `New.Data.CriticalPair.IsMainPair.isRamified` in
[`New/Determinant/Twist/FitTwists.lean`][fit-twists] of grh-lean (Apache 2.0, Copyright 2026
Anthropic PBC), with the order argument of `New.Data.chiMLocal_zpow_ne_one_iff_isChosen` in
[`New/Derivatives/Field/ChosenPlaces.lean`][chosen-places]. There a pair carries its tame part as
data and the point condition `10 ≤ z` is `HasLiftRank (RankOneIndex z)`; here the tame part is
given by a presentation, as in `TauCeti.CriticalPair`.

[fit-twists]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/FitTwists.lean
[chosen-places]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/ChosenPlaces.lean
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
`r = 3 ^ D.e'`, we have `1 ≤ j ≤ m`, `10 ≤ z`, `m < z ≤ r`, `ν` has tame part `ω ^ j` for the
residue characters `ω` of the chosen places, and the weight `-c` of `ν` satisfies
`κ_j + r - 5 r ≤ c ≤ κ_j` at every infinite place, `κ_j = D.liftWeight j`. -/
structure IsMainPair (p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B) (j : ℕ) :
    Prop where
  /-- The index satisfies `1 ≤ j`. -/
  one_le_index : 1 ≤ j
  /-- The index satisfies `j ≤ m`. -/
  index_le_two_pow : j ≤ 2 ^ D.e
  /-- The point satisfies `10 ≤ z`. -/
  ten_le_point : 10 ≤ p.point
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
/-- **A main pair is ramified.** Its tame part `ω ^ j` is nontrivial at every chosen place, since
`ω` has order `q₂` there and `1 ≤ j ≤ m < q₂`. -/
theorem IsMainPair.isRamified {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B}
    {j : ℕ} (hp : D.IsMainPair p j) : p.IsRamified := by
  -- `j ≤ 2 ^ e < 8 * 2 ^ e < q₂`
  have hq : 8 * 2 ^ D.e < P.q₂ s := P.eight_mul_two_pow_lt_q₂ (by omega)
  have hj : j < P.q₂ s := by have := hp.index_le_two_pow; omega
  exact p.isRamified_iff.2 ⟨_, hp.hasWeightTamePart, fun w ↦
    D.completedAuxiliaryResidueChar_pow_ne_one w.property hp.one_le_index hj⟩

end TauCeti.OneSidedBound.AdmissibleData
