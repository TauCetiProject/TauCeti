/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import Mathlib.FieldTheory.IsSepClosed
import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower

/-!
# Groups of multiplicative type over separably closed fields

Over a separably closed field an affine group of finite type is of multiplicative type exactly when
it is diagonalizable, that is, when its coordinate algebra is spanned by its group-like elements.
The reason is that a group of multiplicative type over any field becomes diagonalizable over a
finite Galois extension
(`TauCeti.multiplicativeTypeCommHopfAlgProperty.exists_finiteGalois_groupLikeSpanned_baseChange`),
and a separably closed field has no nontrivial one. The analogue for tori over an algebraically
closed field is `TauCeti.torusCommHopfAlgProperty_iff_split`.

For the same reason a group of multiplicative type over `k` splits over every separably closed
extension `K` of `k`, for instance over `K = ℂ` if `k = ℝ`
(`TauCeti.multiplicativeTypeCommHopfAlgProperty.splitsOver`).

## References

* J. S. Milne, *Algebraic Groups* (2017), Definition 12.14.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- A group of multiplicative type over a separably closed field is diagonalizable. -/
theorem multiplicativeTypeCommHopfAlgProperty.groupLikeSpanned [IsSepClosed k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    DiagonalizableGroup.groupLikeSpannedProperty k H := by
  obtain ⟨L, hL⟩ := hH.exists_finiteGalois_groupLikeSpanned_baseChange
  exact FiniteTypeCommHopfAlgCat.prop_of_prop_baseChange_of_bijective_algebraMap
    ⟨(algebraMap k L).injective, IsSepClosed.algebraMap_surjective k L⟩
    (fun _ h ↦ h.baseChange k) hL

/-- Over a separably closed field, the groups of multiplicative type are the diagonalizable
groups. -/
theorem multiplicativeTypeCommHopfAlgProperty_iff_groupLikeSpannedProperty [IsSepClosed k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} :
    multiplicativeTypeCommHopfAlgProperty k H ↔
      DiagonalizableGroup.groupLikeSpannedProperty k H :=
  ⟨multiplicativeTypeCommHopfAlgProperty.groupLikeSpanned,
    DiagonalizableGroup.groupLikeSpannedProperty.multiplicativeType⟩

/-- A group of multiplicative type over `k` splits over every separably closed extension `K` of
`k`. The extension need not be algebraic. -/
theorem multiplicativeTypeCommHopfAlgProperty.splitsOver (K : Type*) [Field K] [IsSepClosed K]
    [Algebra k K] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    MultiplicativeType.SplitsOver k K H.obj := by
  obtain ⟨L, hL⟩ := hH.exists_finiteGalois_groupLikeSpanned_baseChange
  let f : L →ₐ[k] K := IsSepClosed.lift
  let _ : Algebra L K := f.toAlgebra
  have : IsScalarTower k L K := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  exact span_groupLike_eq_top_of_scalarTower
    ((Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top ..).1
      ((DiagonalizableGroup.groupLikeSpannedProperty_iff L _).1 hL))

end TauCeti
