/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealOrCMSubfield
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.OpenSubgroup

/-!
# The finite Galois CM subfields of a field of characteristic zero

Let `Ω` be a field of characteristic zero. The compositum of two CM subfields of `Ω` is CM
(`TauCeti.NumberField.isCMField_sup`), so the subfields of `Ω` that are CM and finite Galois over
`ℚ` form a directed set. If `Ω` is algebraically closed this set is nonempty, as it contains
`ℚ(i)`.

Suppose that `Ω` is normal over `ℚ`, for instance an algebraic closure. By Milne's criterion a
subfield of `Ω` is totally real or CM exactly when it is fixed by all the products `c₁ c₂` of two
complex conjugations of `Ω`, that is, when it lies in the fixed field of
`TauCeti.NumberField.cmSubgroup Ω`. If `Ω` has a finite Galois CM subfield, then these subfields are
cofinal among the finite Galois subextensions of `Ω` fixed by `cmSubgroup Ω`: every open subgroup of
`Gal(Ω/ℚ)` containing `cmSubgroup Ω` contains the subgroup fixing some finite Galois CM subfield.

## Main definitions

* `TauCeti.NumberField.FiniteGaloisCMIntermediateField Ω`: the subfields of `Ω` that are CM and
  finite Galois over `ℚ`, ordered by inclusion.

## Main results

* `TauCeti.NumberField.FiniteGaloisCMIntermediateField.exists_fixingSubgroup_le`: an open
  subgroup containing `cmSubgroup Ω` contains the fixing subgroup of a finite Galois CM subfield.

## References

* J. S. Milne, *Complex multiplication* (2006), Chapter I, Proposition 1.4 and Corollary 1.5.
-/

public section

open NumberField IntermediateField

namespace TauCeti.NumberField

variable {Ω : Type*} [Field Ω] [CharZero Ω]

variable (Ω) in
/-- The subfields of `Ω` that are CM and finite Galois over `ℚ`, ordered by inclusion. -/
abbrev FiniteGaloisCMIntermediateField : Type _ :=
  {L : FiniteGaloisIntermediateField ℚ Ω // IsCMField L}

namespace FiniteGaloisCMIntermediateField

instance (L : FiniteGaloisCMIntermediateField Ω) : IsCMField L.val :=
  L.property

instance (L : FiniteGaloisCMIntermediateField Ω) : NumberField L.val where

/-- The inclusion of a finite Galois CM subfield of `Ω`. -/
abbrev embedding (L : FiniteGaloisCMIntermediateField Ω) : L.val →ₐ[ℚ] Ω :=
  L.val.toIntermediateField.val

/-- Any two finite Galois CM subfields are contained in a third one, their compositum. -/
instance : IsDirectedOrder (FiniteGaloisCMIntermediateField Ω) where
  directed L L' :=
    ⟨⟨L.val ⊔ L'.val, isCMField_sup L.val.toIntermediateField L'.val.toIntermediateField⟩,
      le_sup_left (a := L.val), le_sup_right (a := L.val)⟩

/-- An algebraically closed field contains the CM field `ℚ(i)`. -/
instance [IsAlgClosed Ω] : Nonempty (FiniteGaloisCMIntermediateField Ω) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω 4
  have := hζ.intermediateField_adjoin_isCyclotomicExtension (K := ℚ)
  have := IsCyclotomicExtension.isGalois {4} ℚ (IntermediateField.adjoin ℚ {ζ})
  have := IsCyclotomicExtension.finiteDimensional {4} ℚ (IntermediateField.adjoin ℚ {ζ})
  exact ⟨.mk (IntermediateField.adjoin ℚ {ζ}),
    IsCyclotomicExtension.Rat.isCMField _ (S := {4}) ⟨4, rfl, by norm_num⟩⟩

/-- **Open subgroups containing `cmSubgroup Ω` are of CM level.** Let `Ω` be normal over `ℚ`,
for instance an algebraic closure of `ℚ`, and suppose that `Ω` contains some finite Galois CM
field. An open subgroup of `Gal(Ω/ℚ)` containing every product of two complex conjugations contains
the subgroup fixing some finite Galois CM subfield of `Ω`. -/
theorem exists_fixingSubgroup_le [Normal ℚ Ω] [Nonempty (FiniteGaloisCMIntermediateField Ω)]
    {U : Subgroup Gal(Ω/ℚ)} (hU : IsOpen (U : Set Gal(Ω/ℚ))) (hcm : cmSubgroup Ω ≤ U) :
    ∃ L : FiniteGaloisCMIntermediateField Ω, L.val.fixingSubgroup ≤ U := by
  have : IsGalois ℚ Ω := ⟨⟩
  obtain ⟨E, _, _, hE⟩ :=
    Field.absoluteGaloisGroup.exists_finiteDimensional_normal_fixingSubgroup_le U hU
  obtain ⟨L₀⟩ := (inferInstance : Nonempty (FiniteGaloisCMIntermediateField Ω))
  -- The part `F` of `E` fixed by `cmSubgroup Ω` still has its fixing subgroup in `U`.
  let F := fixedField (cmSubgroup Ω) ⊓ E
  have hopen : IsOpen ((cmSubgroup Ω ⊔ E.fixingSubgroup : Subgroup Gal(Ω/ℚ)) : Set Gal(Ω/ℚ)) :=
    Subgroup.isOpen_mono le_sup_right E.fixingSubgroup_isOpen
  have hF : F.fixingSubgroup ≤ U := by
    rw [fixingSubgroup_fixedField_inf (Subgroup.isClosed_of_isOpen _ hopen)]
    exact sup_le hcm hE
  have : IsGalois ℚ (fixedField (cmSubgroup Ω)) := inferInstance
  have : IsGalois ℚ E := ⟨⟩
  have : IsGalois ℚ F := inferInstance
  have : FiniteDimensional ℚ F := inferInstance
  exact ⟨⟨L₀.val ⊔ .mk F, isCMField_of_le_maximalRealOrCMIntermediateField
    (L := L₀.val.toIntermediateField) le_sup_left <|
      sup_le (le_maximalRealOrCMIntermediateField_iff.2 (.inr L₀.property)) <|
        inf_le_left.trans_eq (maximalRealOrCMIntermediateField_eq_fixedField Ω).symm⟩,
    (IntermediateField.fixingSubgroup_antitone le_sup_right).trans hF⟩

end FiniteGaloisCMIntermediateField

end TauCeti.NumberField
