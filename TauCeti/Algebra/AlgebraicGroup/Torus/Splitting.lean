/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Specialization
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange

/-!
# Splitting fields of a torus

A torus is defined by becoming a finite-rank split torus over an algebraic closure of the base
field. In practice a torus is produced together with a splitting field that is much smaller: a
finite Galois extension over which the coordinate Hopf algebra becomes a group algebra. This file
converts such data into the definition.

Concretely, if `L / k` is a field extension and `L ⊗[k] H` is a split torus, then `H` is a torus
over `k`. The extension need not be algebraic: over an algebraic closure of `L` the group is a split
torus, and an isomorphism with a split torus specializes to the algebraic closure of `k`
(`TauCeti.DiagonalizableGroup.exists_surjective_kerOfSurjective_le_of_baseChange`).

Conversely, a torus over `k` splits over a finite Galois extension of `k` inside the algebraic
closure. The absolute Galois automorphisms fixing a splitting field act trivially on the geometric
characters (`TauCeti.CommHopfAlgCat.smul_eq_self_of_split`), so the Galois action on the character
lattice factors through a finite quotient.

## Main declarations

* `TauCeti.torusCommHopfAlgProperty.of_baseChange`: a finite-type commutative Hopf algebra that
  becomes a split torus over a field extension is a torus.
* `TauCeti.torusCommHopfAlgProperty.of_baseChange_iso_coordinateRing`: the corresponding
  coordinate-ring criterion.
* `TauCeti.torusCommHopfAlgProperty.of_torus_baseChange` and
  `TauCeti.torusCommHopfAlgProperty.of_quotient_baseChangeHopfIdeal`: being a torus, for a group or
  for a closed subgroup, may be checked after a field extension.
* `TauCeti.torusCommHopfAlgProperty.exists_finiteGalois_split`: a torus splits over a finite Galois
  extension.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definition 12.17 and Theorem 12.23.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace torusCommHopfAlgProperty

/-- **A finite-type commutative Hopf algebra that becomes a split torus over a field extension is a
torus.** -/
theorem of_baseChange
    (k L : Type u) [Field k] [Field L] [Algebra k L]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hH : splitTorusCommHopfAlgProperty L
      (FiniteTypeCommHopfAlgCat.baseChange (K := L) H)) :
    torusCommHopfAlgProperty k H := by
  let Hbar := FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H
  let f : AlgebraicClosure k →ₐ[k] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure L) := f.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure L) :=
    .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  -- Over the algebraic closure of `L`, the geometric group `Hbar` is a split torus.
  have hsplit : splitTorusCommHopfAlgProperty (AlgebraicClosure L)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure L) Hbar) :=
    (splitTorusCommHopfAlgProperty (AlgebraicClosure L)).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := L) k (AlgebraicClosure L) H ≪≫
        (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := AlgebraicClosure k) k
          (AlgebraicClosure L) H).symm)
      (hH.baseChange (AlgebraicClosure L))
  obtain ⟨n, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff _ _).mp hsplit
  have hi := ConcreteCategory.bijective_of_isIso ((ObjectProperty.ι _).mapIso i).inv
  -- Specialize the splitting to the algebraic closure of `k`; it stays an isomorphism.
  obtain ⟨ψ, hψ, hker⟩ := DiagonalizableGroup.exists_surjective_kerOfSurjective_le_of_baseChange
    (H := Hbar.obj) ⊥ ((ObjectProperty.ι _).mapIso i).inv hi.2
    (((HopfIdeal.kerOfSurjective_eq_bot_iff _ hi.2).mpr hi.1).trans_le bot_le)
  have : IsIso ψ := (ConcreteCategory.isIso_iff_bijective ψ).mpr
    ⟨(HopfIdeal.kerOfSurjective_eq_bot_iff _ hψ).mp (le_bot_iff.mp hker), hψ⟩
  exact (torusCommHopfAlgProperty_iff k H).mpr ⟨n, ⟨ObjectProperty.isoMk _ (asIso ψ).symm⟩⟩

/-- **A finite-type commutative Hopf algebra that becomes a torsion-free diagonalizable
coordinate ring over a field extension is a torus.**

Torsion freeness of the character group `G` distinguishes tori among the groups of multiplicative
type; finite generation then supplies the split-torus property. -/
theorem of_baseChange_iso_coordinateRing
    (k L : Type u) [Field k] [Field L] [Algebra k L]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) (G : FGCommGrpCat.{u}) [IsMulTorsionFree G]
    (i : FiniteTypeCommHopfAlgCat.baseChange (K := L) H ≅
      DiagonalizableGroup.coordinateRing L G) :
    torusCommHopfAlgProperty k H :=
  of_baseChange k L H <|
    (splitTorusCommHopfAlgProperty L).prop_of_iso i.symm
      (splitTorusCommHopfAlgProperty_coordinateRing L G)

/-- **Being a torus descends along a field extension**: a finite-type commutative Hopf algebra
that becomes a torus, not necessarily split, over a field extension is a torus. -/
theorem of_torus_baseChange
    (k L : Type u) [Field k] [Field L] [Algebra k L]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hH : torusCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H)) :
    torusCommHopfAlgProperty k H := by
  rw [torusCommHopfAlgProperty_iff, ← splitTorusCommHopfAlgProperty_iff] at hH
  exact of_baseChange k (AlgebraicClosure L) H <|
    (splitTorusCommHopfAlgProperty (AlgebraicClosure L)).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := L) k (AlgebraicClosure L) H) hH

/-- A closed subgroup that becomes a torus over a field extension is a torus. -/
theorem of_quotient_baseChangeHopfIdeal
    {k L : Type u} [Field k] [Field L] [Algebra k L]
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

end TauCeti
