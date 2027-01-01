/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.EssentialImage
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.GeometricallyReduced.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.Bialgebra.GroupLike.Torsion
import TauCeti.Algebra.MonoidAlgebra.Torsion
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree

/-!
# Characterization of tori among groups of multiplicative type

A finite-type group of multiplicative type is a torus exactly when it is geometrically connected
and geometrically reduced. After passing to an algebraic closure, its coordinate ring is a group
algebra. Reducedness and connectedness force the character group to be torsion-free, while finite
generation then identifies it with a finite-rank free abelian group.

## Main declarations

* `TauCeti.splitTorusCommHopfAlgProperty_coordinateRing`: the coordinate Hopf algebra of a
  finitely generated torsion-free commutative group is a split torus.
* `TauCeti.splitTorusCommHopfAlgProperty.groupLikeSpanned`: every split torus is diagonalizable.
* `TauCeti.splitTorusCommHopfAlgProperty.span_groupLike_eq_top`: the coordinate algebra of a split
  torus is spanned by the characters of the torus.
* `TauCeti.splitTorusCommHopfAlgProperty.isMulTorsionFree_groupLike`: the characters of a split
  torus form a torsion-free group.
* `iff_multiplicativeType_and_geometricallyConnected_and_geometricallyReduced`: a finite-type
  commutative Hopf algebra over a field is a torus exactly when it is of multiplicative type,
  geometrically connected, and geometrically reduced.
* `TauCeti.splitTorusCommHopfAlgProperty.of_groupLikeSetSpan_eq_top`: a reduced connected
  diagonalizable group is a split torus.
* `TauCeti.torusCommHopfAlgProperty.splitTorusCommHopfAlgProperty_iff_groupLikeSpannedProperty`: a
  torus is split exactly when its coordinate ring is spanned by its characters.
* `TauCeti.torusCommHopfAlgProperty_quotient_identityComponent`: in characteristic zero the
  identity component of a diagonalizable closed subgroup is a torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definitions 12.14 and 12.17.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 2.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- **The coordinate Hopf algebra of a finitely generated torsion-free commutative group is a
split torus.** Such a `G` is free of some finite rank `n`, which is then the rank of the split
torus. -/
theorem splitTorusCommHopfAlgProperty_coordinateRing (K : Type u) [CommRing K]
    (G : FGCommGrpCat.{u}) [IsMulTorsionFree G] :
    splitTorusCommHopfAlgProperty K (DiagonalizableGroup.coordinateRing K G) := by
  rw [splitTorusCommHopfAlgProperty_iff]
  obtain ⟨-, S, -, hS⟩ := Group.fg_iff'.mp (inferInstance : Group.FG G)
  obtain ⟨n, -, ⟨e⟩⟩ := CommGroup.equiv_multiplicative_fin_int_of_isMulTorsionFree hS
  exact ⟨n, ⟨ObjectProperty.isoMk _ <| _root_.CommHopfAlgCat.isoMk
    (MonoidAlgebra.domCongrBialgEquiv K K
      ((AddEquiv.toMultiplicative ((Finsupp.domCongr Equiv.ulift).trans
        (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv)).trans e.symm))⟩⟩

/-- **Every split torus is diagonalizable:** its coordinate Hopf algebra is spanned by its
group-like elements. -/
@[grind →]
theorem splitTorusCommHopfAlgProperty.groupLikeSpanned
    (k : Type u) [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hH : splitTorusCommHopfAlgProperty k H) :
    DiagonalizableGroup.groupLikeSpannedProperty k H := by
  obtain ⟨n, ⟨e⟩⟩ := (splitTorusCommHopfAlgProperty_iff k H).mp hH
  exact (DiagonalizableGroup.groupLikeSpannedProperty k).prop_of_iso e
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff k _).mpr
      (MonoidAlgebra.groupLikeSetSpan_eq_top (R := k) _))

/-- The coordinate algebra of a split torus is spanned by the characters of the torus. -/
theorem splitTorusCommHopfAlgProperty.span_groupLike_eq_top
    {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : splitTorusCommHopfAlgProperty k H) :
    Submodule.span k (Set.range (GroupLike.val (R := k) (A := H))) = ⊤ :=
  Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.1 <|
    (DiagonalizableGroup.groupLikeSpannedProperty_iff k H).1 (hH.groupLikeSpanned k H)

/-- The characters of a split torus form a torsion-free group. -/
theorem splitTorusCommHopfAlgProperty.isMulTorsionFree_groupLike
    {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : splitTorusCommHopfAlgProperty k H) : IsMulTorsionFree (GroupLike k H) := by
  have : IsReduced H := (hH.torus.geometricallyReduced k H).isReduced
  have : ConnectedSpace (PrimeSpectrum H) := (hH.torus.geometricallyConnected k H).connectedSpace
  exact isMulTorsionFree_groupLike_of_isReduced_of_connectedSpace k H

namespace torusCommHopfAlgProperty

/-- **A finite-type commutative Hopf algebra over a field is a torus if and only if it is a
group of multiplicative type, geometrically connected, and geometrically reduced.** -/
theorem iff_multiplicativeType_and_geometricallyConnected_and_geometricallyReduced
    (k : Type u) [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    torusCommHopfAlgProperty k H ↔
      multiplicativeTypeCommHopfAlgProperty k H ∧
      geometricallyConnectedCommHopfAlgProperty k H.obj ∧
      geometricallyReducedCommHopfAlgProperty k H.obj := by
  constructor
  · intro hH
    exact ⟨hH.multiplicativeType, hH.geometricallyConnected, hH.geometricallyReduced⟩
  · rintro ⟨hmt, hconnected, hreduced⟩
    rw [multiplicativeTypeCommHopfAlgProperty_iff_exists_iso_coordinateRing] at hmt
    obtain ⟨G, ⟨i⟩⟩ := hmt
    let i' := (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} (AlgebraicClosure k))
      (CommHopfAlgCat.{u} (AlgebraicClosure k))).mapIso i
    have hconnected' : geometricallyConnectedCommHopfAlgProperty (AlgebraicClosure k)
        (DiagonalizableGroup.coordinateRing (AlgebraicClosure k) G).obj :=
      (geometricallyConnectedCommHopfAlgProperty (AlgebraicClosure k)).prop_of_iso i'.symm
        (geometricallyConnectedCommHopfAlgProperty.baseChange
          k (AlgebraicClosure k) H.obj hconnected)
    have hreduced' : geometricallyReducedCommHopfAlgProperty (AlgebraicClosure k)
        (DiagonalizableGroup.coordinateRing (AlgebraicClosure k) G).obj :=
      (geometricallyReducedCommHopfAlgProperty (AlgebraicClosure k)).prop_of_iso i'.symm
        (geometricallyReducedCommHopfAlgProperty.baseChange (AlgebraicClosure k) hreduced)
    -- The coordinate ring of a diagonalizable group *is* the group algebra, so the two properties
    -- transfer to it without an intervening isomorphism.
    let _ : ConnectedSpace
        (PrimeSpectrum (MonoidAlgebra (AlgebraicClosure k) G)) :=
      hconnected'.connectedSpace
    let _ : IsReduced (MonoidAlgebra (AlgebraicClosure k) G) := hreduced'.isReduced
    let _ : IsMulTorsionFree G :=
      isMulTorsionFree_of_isReduced_monoidAlgebra_of_connectedSpace
        (AlgebraicClosure k) G
    obtain ⟨n, ⟨j⟩⟩ :=
      (splitTorusCommHopfAlgProperty_iff (AlgebraicClosure k) _).1
        (splitTorusCommHopfAlgProperty_coordinateRing (AlgebraicClosure k) G)
    rw [torusCommHopfAlgProperty_iff]
    exact ⟨n, ⟨j ≪≫ i⟩⟩

end torusCommHopfAlgProperty

/-- **A reduced connected diagonalizable group is a split torus.**
Diagonalizability is expressed by the group-like elements spanning the coordinate Hopf
algebra. -/
theorem splitTorusCommHopfAlgProperty.of_groupLikeSetSpan_eq_top {k : Type u} [Field k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : Subcoalgebra.groupLikeSetSpan (R := k) (C := H) Set.univ = ⊤) :
    splitTorusCommHopfAlgProperty k H := by
  rw [← DiagonalizableGroup.groupLikeSpannedProperty_iff,
    ← DiagonalizableGroup.essImage_coordinateRingFunctor] at hH
  obtain ⟨G, ⟨i⟩⟩ := hH
  -- The isomorphism is injective on underlying rings, so reducedness and connectedness pass
  -- to the group algebra `k[G]`, which makes `G` torsion-free.
  have hi : Function.Injective
      (i.hom.hom.hom.toAlgHom.toRingHom : MonoidAlgebra k G →+* H) :=
    (ConcreteCategory.bijective_of_isIso
      ((forget₂ (FiniteTypeCommHopfAlgCat.{u, u} k) (CommHopfAlgCat.{u} k)).map i.hom)).1
  have _ : IsReduced (MonoidAlgebra k G) := isReduced_of_injective _ hi
  have _ : ConnectedSpace (PrimeSpectrum (MonoidAlgebra k G)) :=
    RingHom.connectedSpace_primeSpectrum_of_injective _ hi
  have _ : IsMulTorsionFree G := isMulTorsionFree_of_isReduced_monoidAlgebra_of_connectedSpace k G
  exact (splitTorusCommHopfAlgProperty k).prop_of_iso i
    (splitTorusCommHopfAlgProperty_coordinateRing k G)

/-- A torus is split exactly when its coordinate ring is spanned by its characters. -/
theorem torusCommHopfAlgProperty.splitTorusCommHopfAlgProperty_iff_groupLikeSpannedProperty
    {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : torusCommHopfAlgProperty k H) :
    splitTorusCommHopfAlgProperty k H ↔ DiagonalizableGroup.groupLikeSpannedProperty k H := by
  refine ⟨splitTorusCommHopfAlgProperty.groupLikeSpanned k H, fun hspan ↦ ?_⟩
  have := (hH.geometricallyReduced k H).isReduced
  have := (hH.geometricallyConnected k H).connectedSpace
  exact splitTorusCommHopfAlgProperty.of_groupLikeSetSpan_eq_top H
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff k H).mp hspan)

/-- **The identity component of a diagonalizable closed subgroup is a torus** in characteristic
zero. -/
theorem torusCommHopfAlgProperty_quotient_identityComponent {k : Type u} [Field k] [CharZero k]
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k G}
    (hI : DiagonalizableGroup.groupLikeSpannedProperty k (FiniteTypeCommHopfAlgCat.quotient G I)) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G I.identityComponent) := by
  have : ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.quotient G I.identityComponent)) :=
    I.geometricallyConnected_identityComponent.connectedSpace
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient G I.identityComponent) :=
    HopfAlgebra.isReduced_of_charZero k _
  refine splitTorusCommHopfAlgProperty.torus k _
    (splitTorusCommHopfAlgProperty.of_groupLikeSetSpan_eq_top _ ?_)
  exact (DiagonalizableGroup.groupLikeSpannedProperty_iff k _).mp
    (DiagonalizableGroup.groupLikeSpannedProperty.of_surjective k _ _
      (FiniteTypeCommHopfAlgCat.quotientMapOfLe G I.le_identityComponent)
      (FiniteTypeCommHopfAlgCat.quotientMapOfLe_surjective G I.le_identityComponent) hI)

end TauCeti
