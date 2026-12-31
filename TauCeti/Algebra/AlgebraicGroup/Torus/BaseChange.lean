/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Equiv
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso

/-!
# Base change of tori

Tori remain tori under arbitrary field extensions: embed an algebraic closure of the smaller
field into one of the larger field, extend the splitting along that embedding with
`TauCeti.splitTorusCommHopfAlgProperty.baseChange`, and transport it through the two
base-change towers.

This is the scalar-extension step used to descend maximality of tori along an arbitrary field
extension in `TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic`.

## Main declarations

* `TauCeti.torusCommHopfAlgProperty.baseChange`: field extension preserves tori.
* `TauCeti.torusCommHopfAlgProperty.quotient_baseChangeHopfIdeal`: field extension preserves
  torus closed subgroups.
* `TauCeti.torusCommHopfAlgProperty.quotient_mapBaseChangeHopfIdeal`: so does transport along an
  isomorphism of extension fields.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definitions 12.14 and 12.17.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- A torus remains a torus after an arbitrary field extension. -/
theorem torusCommHopfAlgProperty.baseChange
    {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (hH : torusCommHopfAlgProperty k H) :
    torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) := by
  let f : AlgebraicClosure k →ₐ[k] AlgebraicClosure K := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := f.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  -- The torus predicate supplies a splitting over the algebraic closure of the base field.
  rw [torusCommHopfAlgProperty_iff, ← splitTorusCommHopfAlgProperty_iff] at hH ⊢
  exact (splitTorusCommHopfAlgProperty (AlgebraicClosure K)).prop_of_iso
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := AlgebraicClosure k) k
        (AlgebraicClosure K) H ≪≫
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := K) k (AlgebraicClosure K) H).symm)
    (hH.baseChange (AlgebraicClosure K))

/-- A torus closed subgroup remains a torus closed subgroup after an arbitrary field extension. -/
theorem torusCommHopfAlgProperty.quotient_baseChangeHopfIdeal
    {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    torusCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I)) :=
  (torusCommHopfAlgProperty K).prop_of_iso
    (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := K) I).symm)
    (hI.baseChange K)

/-- Transport along an isomorphism `e : K ≃ₐ[R] L` of fields carries a closed subgroup of `G_K` that
is a torus to a closed subgroup of `G_L` that is a torus. -/
theorem torusCommHopfAlgProperty.quotient_mapBaseChangeHopfIdeal {R K L : Type u} [CommRing R]
    [Field K] [Field L] [Algebra R K] [Algebra R L] (e : K ≃ₐ[R] L)
    {H : FiniteTypeCommHopfAlgCat.{u, u} R}
    {I : HopfIdeal K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)}
    (hI : torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient _ I)) :
    torusCommHopfAlgProperty L
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := L) H)
        (CommHopfAlgCat.mapBaseChangeHopfIdeal e I)) := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq fun c ↦ (e.commutes c).symm
  rw [FiniteTypeCommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso e
    fun _ ↦ rfl]
  exact (torusCommHopfAlgProperty L).prop_of_iso
    (FiniteTypeCommHopfAlgCat.quotientIsoOfIso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := K) R L H).symm _).symm
    (hI.quotient_baseChangeHopfIdeal L)

end TauCeti
