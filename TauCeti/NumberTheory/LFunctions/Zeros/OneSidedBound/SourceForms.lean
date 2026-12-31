/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level.ClassCount
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.FreeLevel
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Source
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FreeLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RowLevel
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete

import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.OneRow

/-!
# The source forms of an admissible datum

On the standard definite space of the source rank over the cyclotomic host, the source forms are
the algebraic modular forms of the source weight, in tableau coordinates, that are invariant under
the source level: the integral points congruent to the identity modulo the auxiliary level factor
whose marked row is congruent to that of the identity modulo the selected level factor `πN`, an
integral factor of the level prime. The source weight has one row of length `xb` at each class-one
infinite place and no boxes at the other places, and the determinant is not twisted.

The source level is free, as it imposes trivial reduction at an auxiliary place, and it has finitely
many rational classes, as it contains a principal level. The dimension of the source forms is
therefore the number of rational classes of the level times the number of tuples of bounded
semistandard tableaux of the source diagrams.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.sourceLevel`: the level of the source forms.
* `TauCeti.OneSidedBound.AdmissibleData.sourceWeightRep`: the coefficient representation of the
  source weight in tableau coordinates.
* `TauCeti.OneSidedBound.AdmissibleData.sourceForms`: the source forms.
* `TauCeti.OneSidedBound.AdmissibleData.sourceWeightPlaceEquivSym`: the tableaux of the source
  diagram at an a-place as multisets of size `x * D.b`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.mem_sourceForms_iff`: a coinduced function is a source form
  exactly when it is invariant under right translation by the source level.
* `TauCeti.OneSidedBound.AdmissibleData.sourceForms_eq_weightSpace`: the source forms are the
  invariants of the source level.
* `TauCeti.OneSidedBound.AdmissibleData.sourceLevel_le_integralOn`: the source level is integral at
  every set of places.
* `TauCeti.OneSidedBound.AdmissibleData.schurRep_sourceWeightDiagram_of_notMem_aPlaces`: the source
  weight is trivial outside the a-places.
* `TauCeti.OneSidedBound.AdmissibleData.mackeySubgroup_sourceLevel_eq_bot`: the source level is
  free.
* `TauCeti.OneSidedBound.AdmissibleData.finite_quotient_sourceLevel`: the source level has finitely
  many rational classes.
* `TauCeti.OneSidedBound.AdmissibleData.finrank_sourceForms`: the dimension of the source forms.

## Provenance

The space and its level follow `New.Data.SourceForm`, `New.Data.levelX`,
`New.Data.principalLevel_le_levelX` and `New.Data.classAut_levelX_zero_eq_bot` of
`grh/src/New/UpperBound/Objects/Columns.lean` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open Ideal Module NumberField TauCeti.DualWeylModule
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)
local notation "n₀" => ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e)
local notation "X₀" => FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n₀)

/-! ### The level of the source -/

/-- The marked row of the definite source space: the last one, on which the source level imposes a
congruence modulo the selected level factor `πN`. -/
def sourceRow : Fin n₀ := ⟨3 ^ D.e' - 2 ^ D.e, by have := D.chainLength_le_rank; omega⟩

/-- The marked row is the last index of the source rank. -/
@[simp] theorem val_sourceRow : (D.sourceRow : ℕ) = 3 ^ D.e' - 2 ^ D.e := (rfl)

/-- The level of the source: the integral points of the definite source space congruent to the
identity modulo the auxiliary level factor whose marked row is congruent to that of the identity
modulo the selected level factor `πN`. -/
def sourceLevel : Subgroup (finiteAdelicUnitaryGroup E (Fin n₀)) :=
  rowUnitaryLevel E (span {D.auxiliaryLevelFactor}) (span {D.πN}) D.sourceRow

/-- The source level is the row level of the auxiliary level factor and the selected level factor
`πN` at the marked row. -/
theorem sourceLevel_def : D.sourceLevel =
    rowUnitaryLevel E (span {D.auxiliaryLevelFactor}) (span {D.πN}) D.sourceRow :=
  (rfl)

/-- The source level is a level: it lies in the integral points and is open. -/
theorem isUnitaryLevel_sourceLevel : IsUnitaryLevel D.sourceLevel :=
  isUnitaryLevel_rowUnitaryLevel D.sourceRow
    (span_singleton_eq_bot.not.mpr D.auxiliaryLevelFactor_ne_zero)
    (span_singleton_eq_bot.not.mpr D.πN_ne_zero)

/-- The source level is integral at every set of places. -/
theorem sourceLevel_le_integralOn (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 E))) :
    D.sourceLevel ≤ finiteAdelicUnitaryGroup.integralOn E (Fin n₀) S :=
  D.isUnitaryLevel_sourceLevel.le_integralAdelicUnitaryGroup.trans
    (finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn S)

/-- **The source level is free**: all its class stabilizers on the definite source space are
trivial, as it imposes trivial reduction at an auxiliary place. -/
@[simp]
theorem mackeySubgroup_sourceLevel_eq_bot (g : finiteAdelicUnitaryGroup E (Fin n₀)) :
    mackeySubgroup g D.sourceLevel (X₀).finiteRationalPoints = ⊥ :=
  D.mackeySubgroup_eq_bot_of_le_principalUnitaryLevel X₀
    (rowUnitaryLevel_le_principalUnitaryLevel _ _ D.sourceRow) g

/-- The source level contains the principal level of the product of the auxiliary level factor and
the selected level factor `πN`. -/
theorem principalUnitaryLevel_le_sourceLevel :
    principalUnitaryLevel E (Fin n₀) (span {D.auxiliaryLevelFactor * D.πN}) ≤ D.sourceLevel := by
  rw [← span_singleton_mul_span_singleton]
  exact principalUnitaryLevel_mul_le_rowUnitaryLevel _ _ D.sourceRow

/-- The source level has finitely many rational classes. -/
instance finite_quotient_sourceLevel : Finite (DoubleCoset.Quotient
    ((X₀).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n₀))) D.sourceLevel) :=
  (D.finite_and_natCard_doubleCosetQuotient_standard_le_exp_of_principalUnitaryLevel_le
    (by simp only [Fintype.card_fin]; omega) D.principalUnitaryLevel_le_sourceLevel).1

/-! ### The source weight at one place -/

/-- Outside the a-places the untwisted Schur representation of the source weight is trivial, over
every commutative ring. -/
theorem schurRep_sourceWeightDiagram_of_notMem_aPlaces {τ : InfinitePlace E}
    [DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    (hτ : P.hostPlaceEquiv (22 * D.e) τ ∉ D.aPlaces) {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n₀) R) : schurRep (D.sourceWeightDiagram τ) 0 g = 1 := by
  have h := D.sourceWeightDiagram_eq_bot_of_notMem_aPlaces hτ
  generalize D.sourceWeightDiagram τ = μ at *
  subst h
  exact schurRep_bot_zero g

/-- At an a-place `τ`, the bounded semistandard tableaux of the source diagram are the multisets of
size `x * D.b` on `Fin n₀`: a tableau with one row is the multiset of its entries. -/
def sourceWeightPlaceEquivSym {τ : InfinitePlace E}
    (hτ : P.hostPlaceEquiv (22 * D.e) τ ∈ D.aPlaces) :
    BoundedSSYT n₀ (D.sourceWeightDiagram τ) ≃ Sym (Fin n₀) (x * D.b) :=
  (BoundedSSYT.rowMultisetEquiv (D.colLen_sourceWeightDiagram_le_one τ 0)).trans
    (Sym.cast (D.card_sourceWeightDiagram_of_mem_aPlaces hτ))

/-- The multiplicity of `i` in the multiset of a tableau is the weight of the tableau at `i`. -/
@[simp]
theorem count_sourceWeightPlaceEquivSym {τ : InfinitePlace E}
    (hτ : P.hostPlaceEquiv (22 * D.e) τ ∈ D.aPlaces)
    (A : BoundedSSYT n₀ (D.sourceWeightDiagram τ)) (i : Fin n₀) :
    Multiset.count i (D.sourceWeightPlaceEquivSym hτ A : Multiset (Fin n₀)) = A.weight i := by
  simp only [sourceWeightPlaceEquivSym, Equiv.trans_apply, Sym.coe_cast,
    BoundedSSYT.rowMultisetEquiv_apply_coe, ← Multiset.toFinsupp_apply,
    BoundedSSYT.weight_eq_toFinsupp (D.colLen_sourceWeightDiagram_le_one τ 0)]

/-! ### The source forms -/

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]

/-- The coefficient representation of the source forms: the source weight, with untwisted
determinant, on the Weyl coordinate space of the source diagrams. -/
abbrev sourceWeightRep :
    Representation ℂ (infiniteAdelicUnitaryGroup E (1 : Fin n₀ → ℤˣ))
      (WeylCoord (fun _ : InfinitePlace E ↦ n₀) D.sourceWeightDiagram) :=
  (P.hostCMType (22 * D.e)).schurWeightRep n₀ D.sourceWeightDiagram 0

/-- The **source forms**: the algebraic modular forms of the source weight on the standard definite
space of the source rank that are invariant under the source level. -/
abbrev sourceForms : Submodule ℂ (Representation.coindV (X₀).finiteRationalEmbedding
    ((X₀).coefficientRep D.sourceWeightRep)) :=
  (X₀).algebraicModularFormsOfLevel D.sourceWeightRep D.sourceLevel 1

/-- The source forms are the invariants of the source level in the space of coinduced functions:
smoothness is automatic, the level being open. -/
theorem sourceForms_eq_weightSpace : D.sourceForms =
    Representation.weightSpace ((Representation.coind (X₀).finiteRationalEmbedding
      ((X₀).coefficientRep D.sourceWeightRep)).comp D.sourceLevel.subtype) 1 :=
  (X₀).algebraicModularFormsOfLevel_one_of_isOpen _ D.isUnitaryLevel_sourceLevel.isOpen

/-- **Membership in the source forms.** A coinduced function is a source form exactly when it is
invariant under right translation by the source level: smoothness is automatic, the level being
open. -/
theorem mem_sourceForms_iff {φ : Representation.coindV (X₀).finiteRationalEmbedding
    ((X₀).coefficientRep D.sourceWeightRep)} :
    φ ∈ D.sourceForms ↔ ∀ (u : D.sourceLevel) (g), φ.val (g * u) = φ.val g := by
  rw [D.sourceForms_eq_weightSpace, Representation.mem_weightSpace_coind_comp_subtype_iff]
  simp only [one_apply, one_smul]

/-- **The dimension of the source forms** is the number of rational classes of the source level
times the number of tuples of bounded semistandard tableaux of the source diagrams. -/
theorem finrank_sourceForms : finrank ℂ D.sourceForms =
    Nat.card (DoubleCoset.Quotient
      ((X₀).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n₀))) D.sourceLevel) *
      Fintype.card (∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) := by
  rw [(X₀).finrank_algebraicModularFormsOfLevel_eq_natCard_mul D.sourceWeightRep
    D.isUnitaryLevel_sourceLevel.isOpen D.mackeySubgroup_sourceLevel_eq_bot,
    (WeylCoord.toCoords _ _).finrank_eq, finrank_fintype_fun_eq_card]

end TauCeti.OneSidedBound.AdmissibleData
