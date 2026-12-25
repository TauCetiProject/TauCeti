/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange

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

/-- Diagonalizable affine groups of finite type stay diagonalizable after extension of the base
field. -/
theorem DiagonalizableGroup.groupLikeSpannedProperty.baseChange
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (hH : groupLikeSpannedProperty k H) (K : Type u)
    [Field K] [Algebra k K] :
    groupLikeSpannedProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) := by
  rw [← essImage_coordinateRingFunctor] at hH ⊢
  obtain ⟨G, ⟨e⟩⟩ := hH
  exact ⟨G, ⟨(baseChangeCoordinateRingIso k K G).symm ≪≫
    (FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := K)).mapIso e⟩⟩

/-- A diagonalizable affine group of finite type is of multiplicative type. -/
theorem DiagonalizableGroup.groupLikeSpannedProperty.multiplicativeType
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (hH : groupLikeSpannedProperty k H) :
    multiplicativeTypeCommHopfAlgProperty k H :=
  (multiplicativeTypeCommHopfAlgProperty_iff k H).mpr (hH.baseChange (AlgebraicClosure k))

/-- A group of multiplicative type over an algebraically closed field is diagonalizable. -/
theorem multiplicativeTypeCommHopfAlgProperty.groupLikeSpanned [IsAlgClosed k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    DiagonalizableGroup.groupLikeSpannedProperty k H := by
  rw [multiplicativeTypeCommHopfAlgProperty_iff] at hH
  let e : k ≃ₐ[k] AlgebraicClosure k :=
    AlgEquiv.ofBijective (Algebra.ofId k (AlgebraicClosure k))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
  let : Algebra (AlgebraicClosure k) k := e.symm.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) k :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (e.symm.commutes x).symm
  let j : FiniteTypeCommHopfAlgCat.baseChange (K := k) H ≅ H :=
    ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.baseChangeSelfIso H.obj)
  exact (DiagonalizableGroup.groupLikeSpannedProperty k).prop_of_iso
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := AlgebraicClosure k) k k H ≪≫ j)
    (hH.baseChange k)

/-- Over an algebraically closed field, the groups of multiplicative type are the diagonalizable
groups. -/
theorem multiplicativeTypeCommHopfAlgProperty_iff_groupLikeSpannedProperty [IsAlgClosed k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} :
    multiplicativeTypeCommHopfAlgProperty k H ↔
      DiagonalizableGroup.groupLikeSpannedProperty k H :=
  ⟨multiplicativeTypeCommHopfAlgProperty.groupLikeSpanned,
    DiagonalizableGroup.groupLikeSpannedProperty.multiplicativeType⟩

end TauCeti
