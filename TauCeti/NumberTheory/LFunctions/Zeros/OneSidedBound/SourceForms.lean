/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.FreeLevel
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Source
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FreeLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RowLevel

/-!
# The source forms of an admissible datum

On the standard definite space of the source rank over the cyclotomic host, the source forms are
the algebraic modular forms of the source weight, in tableau coordinates, that are invariant under
the source level: the integral points congruent to the identity modulo the auxiliary level factor
whose marked row is congruent to that of the identity modulo the level prime. The source weight has
one row of length `xb` at each class-one infinite place and no boxes at the other places, and the
determinant is not twisted.

The source level is free, as it imposes trivial reduction at an auxiliary place. The dimension of
the source forms is therefore the number of rational classes of the level times the number of
tuples of bounded semistandard tableaux of the source diagrams.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.sourceLevel`: the level of the source forms.
* `TauCeti.OneSidedBound.AdmissibleData.sourceWeightRep`: the coefficient representation of the
  source weight in tableau coordinates.
* `TauCeti.OneSidedBound.AdmissibleData.sourceForms`: the source forms.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.mem_sourceForms_iff`: a coinduced function is a source form
  exactly when it is invariant under right translation by the source level.
* `TauCeti.OneSidedBound.AdmissibleData.mackeySubgroup_sourceLevel_eq_bot`: the source level is
  free.
* `TauCeti.OneSidedBound.AdmissibleData.finrank_sourceForms`: the dimension of the source forms.

## Provenance

The space and its level follow `New.Data.SourceForm`, `New.Data.levelX` and
`New.Data.classAut_levelX_zero_eq_bot` of
`grh/src/New/UpperBound/Objects/Columns.lean` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open Ideal Matrix Module NumberField
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)
local notation "k" => ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e)
local notation "X₀" => FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin k)

/-! ### The level of the source -/

/-- The marked row of the definite source space: the last one, on which the source level imposes a
congruence modulo the level prime. -/
def sourceRow : Fin k := ⟨3 ^ D.e' - 2 ^ D.e, by have := D.chainLength_le_rank; omega⟩

/-- The marked row is the last index of the source rank. -/
theorem val_sourceRow : (D.sourceRow : ℕ) = 3 ^ D.e' - 2 ^ D.e := (rfl)

/-- The level of the source: the integral points of the definite source space congruent to the
identity modulo the auxiliary level factor whose marked row is congruent to that of the identity
modulo the level prime. -/
def sourceLevel : Subgroup (finiteAdelicUnitaryGroup E (Fin k)) :=
  rowUnitaryLevel E (span {D.auxiliaryLevelFactor}) (span {D.πN}) D.sourceRow

/-- The source level is the row level of the auxiliary level factor and the level prime at the
marked row. -/
theorem sourceLevel_def : D.sourceLevel =
    rowUnitaryLevel E (span {D.auxiliaryLevelFactor}) (span {D.πN}) D.sourceRow :=
  (rfl)

/-- The source level is a level: it lies in the integral points and is open. -/
theorem isUnitaryLevel_sourceLevel : IsUnitaryLevel D.sourceLevel :=
  isUnitaryLevel_rowUnitaryLevel D.sourceRow
    (span_singleton_eq_bot.not.mpr D.auxiliaryLevelFactor_ne_zero)
    (span_singleton_eq_bot.not.mpr D.πN_ne_zero)

/-- **The source level is free**: all its class stabilizers on the definite source space are
trivial, as it imposes trivial reduction at an auxiliary place. -/
theorem mackeySubgroup_sourceLevel_eq_bot (g : finiteAdelicUnitaryGroup E (Fin k)) :
    mackeySubgroup g D.sourceLevel (X₀).finiteRationalPoints = ⊥ := by
  obtain ⟨v, hv⟩ := D.auxiliaryPrimePlaces_nonempty
  exact D.mackeySubgroup_eq_bot_of_le_residueLevel_of_mem_auxiliaryPrimePlaces X₀
    (fun _ : Unit ↦ v) () hv (H := ⊥) (fun a ha ↦ by rw [Subgroup.mem_bot.mp ha, Pi.one_apply])
    ((rowUnitaryLevel_le_principalUnitaryLevel _ _ D.sourceRow).trans
      (principalUnitaryLevel_le_residueLevel fun _ ↦
        (span_singleton_le_iff_mem (I := v.asIdeal)).mpr
          (D.mem_auxiliaryPrimePlaces_iff.mp hv))) g

/-! ### The source forms -/

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]

/-- The coefficient representation of the source forms: the source weight, with untwisted
determinant, in the coordinates indexed by the bounded semistandard tableaux of the source
diagrams. -/
abbrev sourceWeightRep :
    Representation ℂ (infiniteAdelicUnitaryGroup E (1 : Fin k → ℤˣ))
      ((∀ τ : InfinitePlace E, BoundedSSYT k (D.sourceWeightDiagram τ)) → ℂ) :=
  (P.hostCMType (22 * D.e)).schurWeightRep k D.sourceWeightDiagram 0

/-- The **source forms**: the algebraic modular forms of the source weight on the standard definite
space of the source rank that are invariant under the source level. -/
abbrev sourceForms : Submodule ℂ (Representation.coindV (X₀).finiteRationalEmbedding
    ((X₀).coefficientRep D.sourceWeightRep)) :=
  (X₀).algebraicModularFormsOfLevel D.sourceWeightRep D.sourceLevel 1

/-- **Membership in the source forms.** A coinduced function is a source form exactly when it is
invariant under right translation by the source level: smoothness is automatic, the level being
open. -/
theorem mem_sourceForms_iff {φ : Representation.coindV (X₀).finiteRationalEmbedding
    ((X₀).coefficientRep D.sourceWeightRep)} :
    φ ∈ D.sourceForms ↔ ∀ (u : D.sourceLevel) (g), φ.val (g * u) = φ.val g := by
  rw [FramedHermitianSpace.mem_algebraicModularFormsOfLevel_iff]
  refine ⟨fun h u g ↦ by simpa using h.2 u g, fun h ↦ ⟨?_, fun u g ↦ by simpa using h u g⟩⟩
  exact ((X₀).mem_algebraicModularForms_iff _).2
    ⟨⟨D.sourceLevel, D.isUnitaryLevel_sourceLevel.isOpen⟩, fun u hu g ↦ h ⟨u, hu⟩ g⟩

/-- **The dimension of the source forms** is the number of rational classes of the source level
times the number of tuples of bounded semistandard tableaux of the source diagrams. The class set
need not be finite: for infinitely many classes both sides are zero. -/
theorem finrank_sourceForms : finrank ℂ D.sourceForms =
    Nat.card (DoubleCoset.Quotient
      ((X₀).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin k))) D.sourceLevel) *
      Fintype.card (∀ τ : InfinitePlace E, BoundedSSYT k (D.sourceWeightDiagram τ)) := by
  rw [(X₀).finrank_algebraicModularFormsOfLevel_eq_natCard_mul D.sourceWeightRep
    D.isUnitaryLevel_sourceLevel.isOpen D.mackeySubgroup_sourceLevel_eq_bot,
    finrank_fintype_fun_eq_card]

end TauCeti.OneSidedBound.AdmissibleData
