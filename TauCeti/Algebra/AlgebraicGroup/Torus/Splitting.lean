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
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Torsion
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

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
* `TauCeti.splitTorusCommHopfAlgProperty.splitsOver`: over a field that splits a torus, its
  characters span the coordinate ring.
* `TauCeti.torusCommHopfAlgProperty.isMulTorsionFree_characterGroup`: the characters of a torus over
  any extension of the base field form a torsion-free group.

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

end torusCommHopfAlgProperty

/-! ### The characters over a splitting field -/

section Characters

variable {k : Type u} [Field k] {T : FiniteTypeCommHopfAlgCat.{u, u} k} (M : Type u) [Field M]
  [Algebra k M]

variable {M} in
/-- If the base change of an affine group of finite type to `M` is a split torus, the group splits
over `M`: its characters over `M` span the coordinate ring. -/
theorem splitTorusCommHopfAlgProperty.splitsOver
    (h : splitTorusCommHopfAlgProperty M (FiniteTypeCommHopfAlgCat.baseChange (K := M) T)) :
    MultiplicativeType.SplitsOver k M T :=
  Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.1
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).1 (h.groupLikeSpanned M _))

/-- The group of characters of a torus over any extension `M` of the base field is torsion-free. -/
theorem torusCommHopfAlgProperty.isMulTorsionFree_characterGroup
    (hT : torusCommHopfAlgProperty k T) :
    IsMulTorsionFree (MultiplicativeType.CharacterGroup k M T) :=
  have : IsReduced (FiniteTypeCommHopfAlgCat.baseChange (K := M) T) :=
    (hT.baseChange M).geometricallyReduced.isReduced
  have : ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.baseChange (K := M) T)) :=
    (hT.baseChange M).geometricallyConnected.connectedSpace
  isMulTorsionFree_groupLike_of_isReduced_of_connectedSpace M
    (FiniteTypeCommHopfAlgCat.baseChange (K := M) T)

end Characters

end TauCeti
