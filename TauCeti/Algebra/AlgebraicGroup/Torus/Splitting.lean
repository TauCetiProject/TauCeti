/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Torsion
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange

/-!
# Splitting fields of a torus

A torus is defined by becoming a finite-rank split torus over an algebraic closure of the base
field. In practice a torus is produced together with a splitting field that is much smaller: a
finite Galois extension over which the coordinate Hopf algebra becomes a group algebra. This file
converts such data into the definition.

Concretely, if `L / k` is algebraic and `L ⊗[k] H` is a split torus, then `H` is a torus
over `k`.

Conversely, a torus over `k` splits over a finite Galois extension of `k` inside the algebraic
closure. The absolute Galois automorphisms fixing a splitting field act trivially on the geometric
characters (`TauCeti.CommHopfAlgCat.smul_eq_self_of_split`), so the Galois action on the character
lattice factors through a finite quotient.

## Main declarations

* `TauCeti.torusCommHopfAlgProperty.of_baseChange`: a finite-type commutative Hopf algebra that
  becomes a split torus over an algebraic extension is a torus.
* `TauCeti.torusCommHopfAlgProperty.of_baseChange_iso_coordinateRing`: the corresponding
  coordinate-ring criterion.
* `TauCeti.torusCommHopfAlgProperty.of_torus_baseChange` and
  `TauCeti.torusCommHopfAlgProperty.of_quotient_baseChangeHopfIdeal`: being a torus, for a group or
  for a closed subgroup, may be checked after an algebraic extension.
* `TauCeti.torusCommHopfAlgProperty.exists_finiteGalois_split`: a torus splits over a finite Galois
  extension.
* `TauCeti.torusCommHopfAlgProperty.exists_finiteGalois_splitsOver` and
  `TauCeti.torusCommHopfAlgProperty.exists_finiteGalois_splitsOver_and`: the coordinate ring of a
  torus, and those of two tori simultaneously, are spanned by characters over a finite Galois
  extension.
* `TauCeti.torusCommHopfAlgProperty.isMulTorsionFree_characterGroup`: the characters of a torus over
  any extension form a torsion-free group.
* `TauCeti.torusCommHopfAlgProperty.exists_finiteDVRExtension_split`: a torus over the fraction
  field of a discrete valuation ring splits over a finite extension of discrete valuation rings.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definition 12.17 and Theorem 12.23.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace torusCommHopfAlgProperty

/-- **A finite-type commutative Hopf algebra that becomes a split torus over an algebraic
extension is a torus.** -/
theorem of_baseChange
    (k L : Type u) [Field k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hH : splitTorusCommHopfAlgProperty L
      (FiniteTypeCommHopfAlgCat.baseChange (K := L) H)) :
    torusCommHopfAlgProperty k H := by
  let _ : Algebra L (AlgebraicClosure k) :=
    (IsAlgClosed.lift (R := k) (S := L) (M := AlgebraicClosure k)).toAlgebra
  have : IsScalarTower k L (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      (IsAlgClosed.lift (R := k) (S := L) (M := AlgebraicClosure k)).commutes x |>.symm
  -- Push the given splitting along an embedding of `L` into the algebraic closure of `k`.
  rw [torusCommHopfAlgProperty_iff, ← splitTorusCommHopfAlgProperty_iff]
  exact (splitTorusCommHopfAlgProperty (AlgebraicClosure k)).prop_of_iso
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := L) k (AlgebraicClosure k) H)
    (hH.baseChange (AlgebraicClosure k))

/-- **A finite-type commutative Hopf algebra that becomes a torsion-free diagonalizable
coordinate ring over an algebraic extension is a torus.**

Torsion freeness of the character group `G` distinguishes tori among the groups of multiplicative
type; finite generation then supplies the split-torus property. -/
theorem of_baseChange_iso_coordinateRing
    (k L : Type u) [Field k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) (G : FGCommGrpCat.{u}) [IsMulTorsionFree G]
    (i : FiniteTypeCommHopfAlgCat.baseChange (K := L) H ≅
      DiagonalizableGroup.coordinateRing L G) :
    torusCommHopfAlgProperty k H :=
  of_baseChange k L H <|
    (splitTorusCommHopfAlgProperty L).prop_of_iso i.symm
      (splitTorusCommHopfAlgProperty_coordinateRing L G)

/-- **Being a torus descends along an algebraic extension**: a finite-type commutative Hopf algebra
that becomes a torus, not necessarily split, over an algebraic extension is a torus. -/
theorem of_torus_baseChange
    (k L : Type u) [Field k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hH : torusCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H)) :
    torusCommHopfAlgProperty k H := by
  rw [torusCommHopfAlgProperty_iff, ← splitTorusCommHopfAlgProperty_iff] at hH
  have : Algebra.IsAlgebraic k (AlgebraicClosure L) := .trans k L _
  exact of_baseChange k (AlgebraicClosure L) H <|
    (splitTorusCommHopfAlgProperty (AlgebraicClosure L)).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := L) k (AlgebraicClosure L) H) hH

/-- A closed subgroup that becomes a torus over an algebraic extension is a torus. -/
theorem of_quotient_baseChangeHopfIdeal
    {k L : Type u} [Field k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H.obj}
    (hI : torusCommHopfAlgProperty L
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := L) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := L) I))) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I) :=
  of_torus_baseChange k L _ <| (torusCommHopfAlgProperty L).prop_of_iso
    (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := L) I)) hI

/-- **A torus splits over a finite Galois extension** of the base field, inside the algebraic
closure. -/
theorem exists_finiteGalois_split {k : Type u} [Field k]
    {T : FiniteTypeCommHopfAlgCat.{u, u} k} (hT : torusCommHopfAlgProperty k T) :
    ∃ E : FiniteGaloisIntermediateField k (AlgebraicClosure k),
      splitTorusCommHopfAlgProperty E (FiniteTypeCommHopfAlgCat.baseChange (K := E) T) := by
  obtain ⟨E, hE⟩ := (hT.multiplicativeType k T).exists_finiteGalois_groupLikeSpanned_baseChange
  have hTE := hT.baseChange E
  have : IsReduced (FiniteTypeCommHopfAlgCat.baseChange (K := E) T) :=
    hTE.geometricallyReduced.isReduced
  have : ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.baseChange (K := E) T)) :=
    hTE.geometricallyConnected.connectedSpace
  exact ⟨E, .of_groupLikeSetSpan_eq_top _
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp hE)⟩

/-- A torus splits over a finite Galois extension `M` of the base field inside the algebraic
closure, in the sense that its characters over `M` span its coordinate ring over `M`. -/
theorem exists_finiteGalois_splitsOver {k : Type u} [Field k]
    {T : FiniteTypeCommHopfAlgCat.{u, u} k} (hT : torusCommHopfAlgProperty k T) :
    ∃ M : FiniteGaloisIntermediateField k (AlgebraicClosure k),
      MultiplicativeType.SplitsOver k M T :=
  hT.exists_finiteGalois_split.imp fun M hM ↦
    MultiplicativeType.splitsOver_iff_groupLikeSpannedProperty_baseChange.2
      (hM.groupLikeSpanned M _)

/-- Two tori split over a common finite Galois extension of the base field inside the algebraic
closure. -/
theorem exists_finiteGalois_splitsOver_and {k : Type u} [Field k]
    {T T' : FiniteTypeCommHopfAlgCat.{u, u} k} (hT : torusCommHopfAlgProperty k T)
    (hT' : torusCommHopfAlgProperty k T') :
    ∃ M : FiniteGaloisIntermediateField k (AlgebraicClosure k),
      MultiplicativeType.SplitsOver k M T ∧ MultiplicativeType.SplitsOver k M T' := by
  obtain ⟨M, hsplit⟩ := hT.exists_finiteGalois_splitsOver
  obtain ⟨M', hsplit'⟩ := hT'.exists_finiteGalois_splitsOver
  let N : FiniteGaloisIntermediateField k (AlgebraicClosure k) := M ⊔ M'
  let _ : Algebra M N := (IntermediateField.inclusion (le_sup_left : M ≤ M ⊔ M')).toAlgebra
  let _ : Algebra M' N := (IntermediateField.inclusion (le_sup_right : M' ≤ M ⊔ M')).toAlgebra
  exact ⟨N, span_groupLike_eq_top_of_scalarTower hsplit,
    span_groupLike_eq_top_of_scalarTower hsplit'⟩

/-- The characters of a torus over any extension of the base field form a torsion-free group. -/
theorem isMulTorsionFree_characterGroup {k : Type u} [Field k]
    {T : FiniteTypeCommHopfAlgCat.{u, u} k} (hT : torusCommHopfAlgProperty k T)
    (M : Type u) [Field M] [Algebra k M] :
    IsMulTorsionFree (MultiplicativeType.CharacterGroup k M T) :=
  T.obj.isMulTorsionFree_characterGroup hT.geometricallyReduced hT.geometricallyConnected M

/-- Every torus over the fraction field of a discrete valuation ring splits over a finite extension
of discrete valuation rings. -/
theorem exists_finiteDVRExtension_split (O : Type u) {K : Type u} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    {T : FiniteTypeCommHopfAlgCat.{u, u} K}
    (hT : torusCommHopfAlgProperty K T) :
    ∃ E : FiniteDVRExtension O K, splitTorusCommHopfAlgProperty E.extensionField
      (FiniteTypeCommHopfAlgCat.baseChange (K := E.extensionField) T) := by
  obtain ⟨L, hL⟩ := hT.exists_finiteGalois_split
  obtain ⟨E, ⟨e⟩⟩ := FiniteDVRExtension.exists_algEquiv_extensionField O K L
  let : Algebra L E.extensionField := e.symm.toRingHom.toAlgebra
  have : IsScalarTower K L E.extensionField :=
    .of_algebraMap_eq fun x ↦ (e.symm.commutes x).symm
  exact ⟨E, (splitTorusCommHopfAlgProperty E.extensionField).prop_of_iso
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso K E.extensionField T)
    (hL.baseChange E.extensionField)⟩

end torusCommHopfAlgProperty

end TauCeti
