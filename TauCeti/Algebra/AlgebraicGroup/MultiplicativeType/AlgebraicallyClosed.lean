/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange

/-!
# Groups of multiplicative type over algebraically closed fields

Over an algebraically closed field an affine group of finite type is of multiplicative type exactly
when it is diagonalizable, that is, when its coordinate algebra is spanned by its group-like
elements. The analogue for tori is `TauCeti.torusCommHopfAlgProperty_iff_split`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definition 12.14.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- A group of multiplicative type over an algebraically closed field is diagonalizable. -/
theorem multiplicativeTypeCommHopfAlgProperty.groupLikeSpanned [IsAlgClosed k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    DiagonalizableGroup.groupLikeSpannedProperty k H := by
  rw [multiplicativeTypeCommHopfAlgProperty_iff] at hH
  exact FiniteTypeCommHopfAlgCat.prop_of_prop_baseChange_of_bijective_algebraMap
    IsAlgClosed.algebraMap_bijective_of_isIntegral (fun _ h ↦ h.baseChange k) hH

/-- Over an algebraically closed field, the groups of multiplicative type are the diagonalizable
groups. -/
theorem multiplicativeTypeCommHopfAlgProperty_iff_groupLikeSpannedProperty [IsAlgClosed k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} :
    multiplicativeTypeCommHopfAlgProperty k H ↔
      DiagonalizableGroup.groupLikeSpannedProperty k H :=
  ⟨multiplicativeTypeCommHopfAlgProperty.groupLikeSpanned,
    DiagonalizableGroup.groupLikeSpannedProperty.multiplicativeType⟩

end TauCeti
