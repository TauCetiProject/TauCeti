/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Descent.Space
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TwistModulus
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction

/-!
# The descent pairs of admissible data

Let `D` be admissible data with chain length `m = 2 ^ e`, target rank `r = 3 ^ e'`, source rank
`k = r + 1 - m` and `t = 5 r`, and let `E` be its host field with CM type `Φ`. Fix Weil data `W` of
`Φ`, with splitting character `υ` and its restriction `υ₁` to the norm-one ideles, and let `ξ` be a
twist of `E` at level `p₀ p₁ N`. For `j` this file defines the `j`-th descent pair
`D.descentPair ξ W j`: the space `W_j = D.descentSpace j` of rank `r`, embedded in `V = I_{r + t}`
as the first `r` coordinates; the level places, the auxiliary places of `D` (chosen) and the places
of the modulus of `ξ` (twist); the character `μ_j⁰ ξ` of weight `-κ_j`, `κ_j = D.liftWeight j`,
with tame part `ω ^ j` at the auxiliary places times the residue characters of `ξ`
(`D.liftChar`, in `TwistModulus.lean`); and the column
counts read off from the target row `ς_τ = D.targetRow τ`:

* `k⁺(τ, i) = max(0, ς_τ(i - 1) - max(ς_τ(i), (t - 1) / 2 - κ_j(τ)) - 1)`,
* `k⁻(τ, i) = max(0, min(ς_τ(r - i - 1), -κ_j(τ) - (t - 1) / 2) - ς_τ(r - i) - 1)`,

for `0 < i < r + t`, and `0` otherwise, with natural subtraction in the indices of `ς_τ`. For
`r ≤ i` the second formula is `0` already. The value `0` at the height `0` is what
`TauCeti.ThetaLift.DescentPair` requires; columns of height `0` do not enter its weight.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.targetRow`: the target row parameter of `D` at an
  infinite place, `TauCeti.OneSidedBound.targetParameter` with source rank `k`, base weight the
  cutoff weight and half-gap `r ^ 8`.
* `TauCeti.OneSidedBound.AdmissibleData.colsPlusAt`, `colsMinusAt`: the column counts `k⁺`, `k⁻`.
* `TauCeti.OneSidedBound.AdmissibleData.descentPair`: the `j`-th descent pair for the twist `ξ`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.descentPair_colsPlus`,
  `TauCeti.OneSidedBound.AdmissibleData.descentPair_colsMinus`: the column counts at the heights
  `0 < i < r + t`.
* `TauCeti.OneSidedBound.AdmissibleData.descentPair_tamePart_apply`: the tame part of the `j`-th
  descent pair at a level place `w` (chosen or twist) is `ω_w ^ j · ψ_ξ(w)`.

## Attribution

The pair follows `New.Data.descentPair` and the level places `New.Data.levelPlaces` in
`src/New/UpperBound/Objects/Rows.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
twist is a tame character whose modulus avoids `p₀ p₁ N`; here it is an `m`-fold twist
(`TauCeti.GlobalNumberFields.MFoldTwist`) at level `p₀ p₁ N`, the index type of `W_j` is
`Fin r`, and the column counts are cut off outside the heights `0 < i < r + t`, as
`TauCeti.ThetaLift.DescentPair` requires.
-/

public noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped NNReal Pointwise

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "s" => 22 * D.e

local notation "E" => P.hostField (22 * D.e)

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

/-! ### The target row -/

/-- The target row `ς_τ` of `D` at the infinite place `τ`: the row
`TauCeti.OneSidedBound.targetParameter` of source rank `k = r + 1 - m`, base weight the cutoff
weight of `τ` and half-gap `r ^ 8`. -/
def targetRow (τ : InfinitePlace E) (i : ℕ) : ℤ :=
  targetParameter (3 ^ D.e' + 1 - 2 ^ D.e) (D.cutoffWeight (P.hostPlaceEquiv s τ))
    ((3 ^ D.e') ^ 8) i

/-- The defining formula of `targetRow`. -/
theorem targetRow_def (τ : InfinitePlace E) (i : ℕ) :
    D.targetRow τ i = targetParameter (3 ^ D.e' + 1 - 2 ^ D.e)
      (D.cutoffWeight (P.hostPlaceEquiv s τ)) ((3 ^ D.e') ^ 8) i := (rfl)

/-! ### The column counts -/

/-- The number `k⁺(τ, i)` of columns of height `i` at `τ` for the sign `1` of the `j`-th descent
pair, for `0 < i < r + t`. -/
def colsPlusAt (j : ℕ) (τ : InfinitePlace E) (i : ℕ) : ℕ :=
  (D.targetRow τ (i - 1) -
      max (D.targetRow τ i) (((5 * 3 ^ D.e' - 1) / 2 : ℕ) - D.liftWeight j (P.hostPlaceEquiv s τ)) -
      1).toNat

/-- The defining formula of `colsPlusAt`. -/
theorem colsPlusAt_def (j : ℕ) (τ : InfinitePlace E) (i : ℕ) :
    D.colsPlusAt j τ i = (D.targetRow τ (i - 1) -
      max (D.targetRow τ i) (((5 * 3 ^ D.e' - 1) / 2 : ℕ) - D.liftWeight j (P.hostPlaceEquiv s τ)) -
      1).toNat :=
  (rfl)

/-- The number `k⁻(τ, i)` of columns of height `i` at `τ` for the sign `-1` of the `j`-th descent
pair, for `0 < i < r + t`. -/
def colsMinusAt (j : ℕ) (τ : InfinitePlace E) (i : ℕ) : ℕ :=
  (min (D.targetRow τ (3 ^ D.e' - i - 1))
        (-(D.liftWeight j (P.hostPlaceEquiv s τ) : ℤ) - ((5 * 3 ^ D.e' - 1) / 2 : ℕ)) -
      D.targetRow τ (3 ^ D.e' - i) - 1).toNat

/-- The defining formula of `colsMinusAt`. -/
theorem colsMinusAt_def (j : ℕ) (τ : InfinitePlace E) (i : ℕ) :
    D.colsMinusAt j τ i = (min (D.targetRow τ (3 ^ D.e' - i - 1))
        (-(D.liftWeight j (P.hostPlaceEquiv s τ) : ℤ) - ((5 * 3 ^ D.e' - 1) / 2 : ℕ)) -
      D.targetRow τ (3 ^ D.e' - i) - 1).toNat :=
  (rfl)

/-! ### The descent pair -/

variable [IsCMField (P.hostField (22 * D.e))]
variable {m : ℕ} (ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) m)

open scoped Classical in
/-- The `j`-th descent pair of `D` for the twist `ξ`, with the Weil data `W`: the space
`W_j = D.descentSpace j` of rank `r` in `V = I_{r + t}`, the auxiliary places as chosen places and
the modulus of `ξ` as twist places, the character `μ_j⁰ ξ = D.liftChar ξ υ₁ j` of weight `-κ_j`,
and the column counts `D.colsPlusAt j`, `D.colsMinusAt j` at the heights `0 < i < r + t`. The
basis vectors of sign `1` are numbered in order, those of sign `-1` in the reverse order. -/
@[expose] def descentPair (W : WeilData (P.hostCMType s)) (j : ℕ) :
    ThetaLift.DescentPair (P.hostCMType s) (Fin (3 ^ D.e')) (3 ^ D.e' + 5 * 3 ^ D.e') where
  chosen := D.auxiliaryPrimePlaces
  twist := ξ.modulus
  disjoint := D.disjoint_auxiliaryPrimePlaces_modulus ξ
  conjPlace_notMem w hw := by
    have h := HeightOneSpectrum.conjPlace_notMem_of_disjoint
      (D.disjoint_union_complexConj_auxiliaryPrimePlaces ξ) (w := w) (by simpa using hw)
    simpa using h
  signs i := descentCutSign ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) i
  space := D.descentSpace j
  numbering c := if descentCutSign ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) c = 1 then c
    else 3 ^ D.e' - 1 - c
  embedding := Fin.castLEEmb (Nat.le_add_right _ _)
  card_lt := by simp [Nat.pos_of_ne_zero (NeZero.ne _)]
  colsPlus τ i := if i ∈ Set.Ioo 0 (3 ^ D.e' + 5 * 3 ^ D.e') then D.colsPlusAt j τ i else 0
  colsMinus τ i := if i ∈ Set.Ioo 0 (3 ^ D.e' + 5 * 3 ^ D.e') then D.colsMinusAt j τ i else 0
  colsPlus_eq_zero_of_notMem τ i hi := by simp [hi]
  colsMinus_eq_zero_of_notMem τ i hi := by simp [hi]
  character := D.liftChar ξ W.υ.normOneRestriction j
  apply_principal y hy := by
    rw [liftChar_def, mul_apply,
      D.untwistedLiftChar_apply_eq_one_of_mem_principalSubgroup j hy
        (W.υ.normOneRestriction_apply_of_mem_principalSubgroup y hy),
      ξ.toTameCharacter.apply_principal y hy, one_mul]
  weight w := -(D.liftWeight j (P.hostPlaceEquiv s w) : ℤ)
  tamePart := CMType.extendTamePart
      (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ j) *
    CMType.extendTamePart ξ.toTameCharacter.residueCharacter
  hasWeightTamePart := D.hasWeightTamePart_liftChar ξ
    (W.isSplitting.hasWeightTamePart_normOneRestriction (Q := D.auxiliaryPrimePlaces)) j
    (fun _ h ↦ Finset.mem_disjUnion.2 (.inl h)) (fun _ h ↦ Finset.mem_disjUnion.2 (.inr h))

/-- The chosen places of the `j`-th descent pair are the auxiliary places of `D`. -/
@[simp] theorem descentPair_chosen (W : WeilData (P.hostCMType s)) (j : ℕ) :
    (D.descentPair ξ W j).chosen = D.auxiliaryPrimePlaces :=
  (rfl)

/-- The twist places of the `j`-th descent pair are the places of the modulus of `ξ`. -/
@[simp] theorem descentPair_twist (W : WeilData (P.hostCMType s)) (j : ℕ) :
    (D.descentPair ξ W j).twist = ξ.modulus := (rfl)

/-- The signs of the `j`-th descent pair are those of `W_j`: `1` before the cut `k + j - 1`,
`-1` from it on. -/
@[simp] theorem descentPair_signs (W : WeilData (P.hostCMType s)) (j : ℕ) :
    (D.descentPair ξ W j).signs =
      fun i : Fin (3 ^ D.e') ↦ descentCutSign ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) i :=
  (rfl)

/-- The hermitian space of the `j`-th descent pair is `W_j = D.descentSpace j`. -/
@[simp] theorem descentPair_space (W : WeilData (P.hostCMType s)) (j : ℕ) :
    (D.descentPair ξ W j).space = D.descentSpace j := (rfl)

/-- The basis vectors of sign `1` of the `j`-th descent pair are numbered in order, those of sign
`-1` in the reverse order. -/
@[simp] theorem descentPair_numbering (W : WeilData (P.hostCMType s)) (j : ℕ) (c : Fin (3 ^ D.e')) :
    (D.descentPair ξ W j).numbering c =
      if descentCutSign ((3 ^ D.e' + 1 - 2 ^ D.e) + j - 1) c = 1 then (c : ℕ)
      else 3 ^ D.e' - 1 - (c : ℕ) :=
  (rfl)

/-- The `j`-th descent pair embeds `W_j` as the first `r` coordinates of `I_{r + t}`. -/
@[simp] theorem descentPair_embedding (W : WeilData (P.hostCMType s)) (j : ℕ) :
    (D.descentPair ξ W j).embedding = Fin.castLEEmb (Nat.le_add_right _ _) :=
  (rfl)

/-- The tame part of the `j`-th descent pair is `ω ^ j` at the auxiliary places times the residue
characters of `ξ`. -/
@[simp] theorem descentPair_tamePart (W : WeilData (P.hostCMType s)) (j : ℕ) :
    (D.descentPair ξ W j).tamePart =
      CMType.extendTamePart
          (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ j) *
        CMType.extendTamePart ξ.toTameCharacter.residueCharacter :=
  (rfl)

/-- The tame part of the `j`-th descent pair at a level place `w` (chosen or twist) is `ω_w ^ j`
times the residue character `ψ_ξ(w)` of `ξ` at `w`; here `ω_w = 1` off the auxiliary places and
`ψ_ξ(w) = 1` off the modulus of `ξ`. -/
theorem descentPair_tamePart_apply (W : WeilData (P.hostCMType s)) (j : ℕ)
    (w : (D.descentPair ξ W j).chosen.disjUnion (D.descentPair ξ W j).twist
      (D.descentPair ξ W j).disjoint) :
    (D.descentPair ξ W j).tamePart w =
      D.completedAuxiliaryResidueChar w.val ^ j * ξ.toTameCharacter.residueCharacterAt w.val := by
  rw [descentPair_tamePart, Pi.mul_apply]
  by_cases ha : w.val ∈ D.auxiliaryPrimePlaces
  · have hq : w.val ∉ ξ.modulus :=
      Finset.disjoint_left.1 (D.disjoint_auxiliaryPrimePlaces_modulus ξ) ha
    rw [CMType.extendTamePart_of_mem _ ha, CMType.extendTamePart_of_notMem _ hq,
      ξ.toTameCharacter.residueCharacterAt_of_notMem hq]
  · rw [CMType.extendTamePart_of_notMem _ ha, D.completedAuxiliaryResidueChar_of_notMem ha,
      one_pow, one_mul, one_mul]
    by_cases hq : w.val ∈ ξ.modulus
    · rw [CMType.extendTamePart_of_mem _ hq, ξ.toTameCharacter.residueCharacterAt_of_mem hq]
    · rw [CMType.extendTamePart_of_notMem _ hq,
        ξ.toTameCharacter.residueCharacterAt_of_notMem hq]

/-- The character of the `j`-th descent pair is `μ_j⁰ ξ`. -/
@[simp] theorem descentPair_character (W : WeilData (P.hostCMType s)) (j : ℕ) :
    (D.descentPair ξ W j).character = D.liftChar ξ W.υ.normOneRestriction j := (rfl)

/-- The weight of the `j`-th descent pair is `-κ_j`. -/
@[simp] theorem descentPair_weight (W : WeilData (P.hostCMType s)) (j : ℕ) (w : InfinitePlace E) :
    (D.descentPair ξ W j).weight w = -(D.liftWeight j (P.hostPlaceEquiv s w) : ℤ) := (rfl)

/-- At the heights `0 < i < r + t` the column count `k⁺` of the `j`-th descent pair is
`D.colsPlusAt j`. -/
theorem descentPair_colsPlus (W : WeilData (P.hostCMType s)) (j : ℕ) {i : ℕ}
    (hi : i ∈ Set.Ioo 0 (3 ^ D.e' + 5 * 3 ^ D.e'))
    (τ : InfinitePlace E) : (D.descentPair ξ W j).colsPlus τ i = D.colsPlusAt j τ i := by
  simp [descentPair, hi.1, hi.2]

/-- At the heights `0 < i < r + t` the column count `k⁻` of the `j`-th descent pair is
`D.colsMinusAt j`. -/
theorem descentPair_colsMinus (W : WeilData (P.hostCMType s)) (j : ℕ) {i : ℕ}
    (hi : i ∈ Set.Ioo 0 (3 ^ D.e' + 5 * 3 ^ D.e'))
    (τ : InfinitePlace E) : (D.descentPair ξ W j).colsMinus τ i = D.colsMinusAt j τ i := by
  simp [descentPair, hi.1, hi.2]

end TauCeti.OneSidedBound.AdmissibleData
