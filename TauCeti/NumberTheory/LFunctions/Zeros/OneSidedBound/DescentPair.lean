/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.DescentSpace
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LiftWeightCompatibility
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TwistModulus
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.AutomorphicOfTame
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder

/-!
# The descent pairs of admissible data

Let `D` be admissible data with chain length `m = 2 ^ e`, target rank `r = 3 ^ e'`, source rank
`k = r + 1 - m` and `t = 5 r`, and let `E` be its host field with CM type `Φ`. Fix Weil data `W` of
`Φ`, with splitting character `υ` and its restriction `υ₁` to the norm-one ideles, and let `ξ` be a
twist of `E` at level `p₀ p₁ N`. For `j` this file defines the `j`-th descent pair
`D.descentPair W ξ j`: the space `W_j = D.descentSpace j` of rank `r`, embedded in `V = I_{r + t}`
as the first `r` coordinates; the level places, the auxiliary places of `D` (chosen) and the places
of the modulus of `ξ` (twist); the character `μ_j⁰ ξ` of weight `-κ_j`, `κ_j = D.liftWeight j`,
with tame part `ω ^ j` at the auxiliary places times the residue characters of `ξ`; and the column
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
* `TauCeti.OneSidedBound.AdmissibleData.liftChar`: the character `μ_j⁰ ξ`.
* `TauCeti.OneSidedBound.AdmissibleData.descentPair`: the `j`-th descent pair for the twist `ξ`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.hasWeightTamePart_liftChar`: `μ_j⁰ ξ` has weight `-κ_j`
  and tame part `ω ^ j` times the residue characters of `ξ`.
* `TauCeti.OneSidedBound.AdmissibleData.disjoint_union_complexConj_auxiliaryPrimePlaces`: the
  auxiliary places together with the places of a twist contain no conjugate pair and no place
  fixed by conjugation.
* `TauCeti.OneSidedBound.AdmissibleData.descentPair_colsPlus`,
  `TauCeti.OneSidedBound.AdmissibleData.descentPair_colsMinus`: the column counts at the heights
  `0 < i < r + t`.

## Attribution

The pair follows `New.Data.descentPair` in `src/New/UpperBound/Objects/Rows.lean`, the character
`New.Data.liftChar`, `New.Data.liftTamePart` and `New.Data.hasWeight_liftChar` in
`src/New/Reduction/Data/LevelAndTwists.lean`, and the level places `New.Data.levelPlaces` in
`src/New/UpperBound/Objects/Rows.lean`, of leanprover-community/riemann-hypothesis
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

/-! ### The character of a lift -/

variable [IsCMField (P.hostField (22 * D.e))]
variable {m : ℕ} (ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) m)

/-- The character `μ_j⁰ ξ` of the norm-one ideles: the untwisted lift character
`D.untwistedLiftChar υ j` times the character of the twist `ξ`. -/
def liftChar (υ : U →ₜ* Circle) (j : ℕ) : U →ₜ* Circle :=
  D.untwistedLiftChar υ j * ξ.toTameCharacter.toContinuousMonoidHom

/-- The defining formula of `liftChar`. -/
theorem liftChar_def (υ : U →ₜ* Circle) (j : ℕ) :
    D.liftChar ξ υ j = D.untwistedLiftChar υ j * ξ.toTameCharacter.toContinuousMonoidHom := (rfl)

/-- If `υ` has weight one and trivial tame part, `μ_j⁰ ξ` has weight `-κ_j` and, on any set `S` of
places containing the auxiliary places and the modulus of `ξ`, tame part `ω ^ j` times the residue
characters of `ξ`, both extended by `1` to `S`. -/
theorem hasWeightTamePart_liftChar {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType s).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ) (j : ℕ)
    {S : Finset (HeightOneSpectrum (𝓞 E))} (hauxS : D.auxiliaryPrimePlaces ⊆ S)
    (hξS : ξ.modulus ⊆ S) :
    (P.hostCMType s).HasWeightTamePart
      (fun w ↦ -(D.liftWeight j (P.hostPlaceEquiv s w) : ℤ))
      (CMType.extendTamePart (S := S)
          (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ j) *
        CMType.extendTamePart (S := S) ξ.toTameCharacter.residueCharacter)
      (D.liftChar ξ υ j) := by
  have h := ((D.hasWeightTamePart_untwistedLiftChar hυ j).extendTamePart hauxS).mul
    ((ξ.toTameCharacter.hasWeightTamePart (P.hostCMType s)).extendTamePart hξS)
  rwa [add_zero] at h

/-! ### The level places -/

/-- The auxiliary places of `D` together with the places of a twist at level `p₀ p₁ N` contain no
conjugate pair and no place fixed by conjugation. -/
theorem disjoint_union_complexConj_auxiliaryPrimePlaces :
    Disjoint ((D.auxiliaryPrimePlaces : Set (HeightOneSpectrum (𝓞 E))) ∪ (ξ.modulus : Set _))
      (IsCMField.complexConj E •
        ((D.auxiliaryPrimePlaces : Set (HeightOneSpectrum (𝓞 E))) ∪ (ξ.modulus : Set _))) := by
  refine (NormOneTameCharacter.isMFoldTwist_iff.mp ξ.isMFoldTwist).1.disjoint_union_complexConj
    (fun w hw ↦ ?_) (Set.disjoint_left.mpr fun w hw hconj ↦ ?_)
  · rw [Nat.cast_mul]
    exact w.asIdeal.mul_mem_right _ (D.natCast_mem_of_mem_auxiliaryPrimePlaces hw)
  · obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp hconj
    exact D.conjPlace_notMem_auxiliaryPrimePlaces hv (by rwa [HeightOneSpectrum.conjPlace_eq_smul])

/-! ### The descent pair -/

/-- The number `k⁺(τ, i)` of columns of height `i` at `τ` for the sign `1` of the `j`-th descent
pair, for `0 < i < r + t`. -/
def colsPlusAt (j : ℕ) (τ : InfinitePlace E) (i : ℕ) : ℕ :=
  (D.targetRow τ (i - 1) -
      max (D.targetRow τ i) (((5 * 3 ^ D.e' - 1) / 2 : ℕ) - D.liftWeight j (P.hostPlaceEquiv s τ)) -
      1).toNat

/-- The number `k⁻(τ, i)` of columns of height `i` at `τ` for the sign `-1` of the `j`-th descent
pair, for `0 < i < r + t`. -/
def colsMinusAt (j : ℕ) (τ : InfinitePlace E) (i : ℕ) : ℕ :=
  (min (D.targetRow τ (3 ^ D.e' - i - 1))
        (-(D.liftWeight j (P.hostPlaceEquiv s τ) : ℤ) - ((5 * 3 ^ D.e' - 1) / 2 : ℕ)) -
      D.targetRow τ (3 ^ D.e' - i) - 1).toNat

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
