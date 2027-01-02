/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CharacterLattice
public import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Torsion
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.Group.Equiv.Pow
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree

/-!
# Detecting tori by geometric characters

A group of multiplicative type is a torus exactly when its geometric character group is
torsion-free. The criterion also applies to any chosen diagonalizable presentation over the
algebraic closure, and to a closed diagonalizable subgroup given by a surjective coordinate map
onto a group algebra. In the last case the character group of a torus is a free abelian group. No
perfectness assumption on the ground field is needed. A closed diagonalizable subgroup with
torsion-free character group is a split torus, and every closed subgroup that is a split torus
arises in this way from a free abelian group of finite rank.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.d.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- In a diagonalizable presentation over the algebraic closure, a group is a torus
exactly when the presenting character group is torsion-free. -/
theorem torus_iff_isMulTorsionFree_of_baseChange_iso_coordinateRing
    (G : FGCommGrpCat.{u})
    (i : DiagonalizableGroup.coordinateRing (AlgebraicClosure k) G ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) :
    torusCommHopfAlgProperty k H ↔ IsMulTorsionFree G := by
  constructor
  · intro hH
    exact (CommHopfAlgCat.geometricCharacterGroupEquivOfIso k H G i).isMulTorsionFree_iff.mp
      (CommHopfAlgCat.isMulTorsionFree_geometricCharacterGroup H.obj
        (hH.geometricallyReduced k H) (hH.geometricallyConnected k H))
  · intro hG
    obtain ⟨n, ⟨j⟩⟩ := (splitTorusCommHopfAlgProperty_iff _ _).mp
      (splitTorusCommHopfAlgProperty_coordinateRing (AlgebraicClosure k) G)
    exact (torusCommHopfAlgProperty_iff k H).mpr ⟨n, ⟨j ≪≫ i⟩⟩

/-- The closed subgroup cut out by the kernel of a surjective coordinate map onto the group algebra
of `X` is isomorphic to `D(G)` for a copy `G` of `X` in the universe of the ground field. -/
private theorem exists_mulEquiv_nonempty_quotient_iso_coordinateRing {J : HopfIdeal k H} {X : Type*}
    [CommGroup X] (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
    (hJ : HopfIdeal.kerOfSurjective π hπ = J) :
    ∃ G : FGCommGrpCat.{u}, Nonempty (G ≃* X) ∧ Nonempty
      (FiniteTypeCommHopfAlgCat.quotient H J ≅ DiagonalizableGroup.coordinateRing k G) := by
  -- The group-like elements are a copy of `X` in the universe of `k`.
  let E := HopfIdeal.kerLiftBialgEquivOfEq π hπ hJ
  let G := FGCommGrpCat.of (_root_.GroupLike k (FiniteTypeCommHopfAlgCat.quotient H J))
  let e : G ≃* X := E.mapGroupLike.trans (MonoidAlgebra.groupLikeEquiv k)
  exact ⟨G, ⟨e⟩, ⟨ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk
    (E.trans (MonoidAlgebra.domCongrBialgEquiv k k e.symm)))⟩⟩

/-- **A closed diagonalizable subgroup is a torus exactly when its character group is
torsion-free.** The closed subgroup cut out by `J` is given by a surjective coordinate map `π` onto
the group algebra of its character group `X`. -/
theorem DiagonalizableGroup.torus_quotient_iff_isMulTorsionFree {J : HopfIdeal k H} {X : Type*}
    [CommGroup X] (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
    (hJ : HopfIdeal.kerOfSurjective π hπ = J) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) ↔ IsMulTorsionFree X := by
  obtain ⟨G, ⟨e⟩, ⟨i⟩⟩ := exists_mulEquiv_nonempty_quotient_iso_coordinateRing π hπ hJ
  rw [(torusCommHopfAlgProperty k).prop_iff_of_iso i,
    torus_iff_isMulTorsionFree_of_baseChange_iso_coordinateRing G
      (DiagonalizableGroup.baseChangeCoordinateRingIso k (AlgebraicClosure k) G).symm,
    e.isMulTorsionFree_iff]

/-- **The character group of a closed diagonalizable subgroup that is a torus is a free abelian
group.** -/
theorem DiagonalizableGroup.free_additive_of_torus_quotient {J : HopfIdeal k H} {X : Type*}
    [CommGroup X] (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
    (hJ : HopfIdeal.kerOfSurjective π hπ = J)
    (h : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J)) :
    Module.Free ℤ (Additive X) := by
  have := (torus_quotient_iff_isMulTorsionFree π hπ hJ).mp h
  have : Algebra.FiniteType k (MonoidAlgebra k X) := .of_surjective π.toAlgHom hπ
  have : IsMulFG X := MonoidAlgebra.fg_of_finiteType (R := k)
  have : AddGroup.FG (Additive X) := AddGroup.fg_iff_addMonoid_fg.mpr inferInstance
  exact Module.free_int_of_isAddTorsionFree _

/-- **A closed diagonalizable subgroup is a split torus exactly when its character group is
torsion-free.** In particular a closed diagonalizable subgroup that is a torus is a split torus. -/
theorem DiagonalizableGroup.splitTorus_quotient_iff_isMulTorsionFree {J : HopfIdeal k H} {X : Type*}
    [CommGroup X] (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π)
    (hJ : HopfIdeal.kerOfSurjective π hπ = J) :
    splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) ↔
      IsMulTorsionFree X := by
  refine ⟨fun h ↦ (torus_quotient_iff_isMulTorsionFree π hπ hJ).mp h.torus, fun h ↦ ?_⟩
  obtain ⟨G, ⟨e⟩, ⟨i⟩⟩ := exists_mulEquiv_nonempty_quotient_iso_coordinateRing π hπ hJ
  have : IsMulTorsionFree G := e.isMulTorsionFree_iff.mpr h
  exact (splitTorusCommHopfAlgProperty k).prop_of_iso i.symm
    (splitTorusCommHopfAlgProperty_coordinateRing k G)

/-- **A closed subgroup that is a split torus is given by a surjective coordinate map** onto the
group algebra of a free abelian group of finite rank. -/
theorem splitTorusCommHopfAlgProperty.exists_kerOfSurjective_eq {J : HopfIdeal k H}
    (hJ : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J)) :
    ∃ (n : ℕ) (π : H →ₐc[k] MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)))
      (hπ : Function.Surjective π), HopfIdeal.kerOfSurjective π hπ = J := by
  obtain ⟨n, ⟨e⟩⟩ := (splitTorusCommHopfAlgProperty_iff _ _).mp hJ
  let i : CommHopfAlgCat.quotient H.obj J ≅ _ := ((ObjectProperty.ι _).mapIso e).symm
  exact ⟨n, (CommHopfAlgCat.mkQuotient H.obj J ≫ i.hom).hom,
    CommHopfAlgCat.mkQuotient_comp_hom_surjective i,
    CommHopfAlgCat.kerOfSurjective_mkQuotient_comp_hom i⟩

/-- A group of multiplicative type is a torus exactly when its geometric character group
is torsion-free. This distinguishes tori from both finite étale and infinitesimal factors. -/
theorem multiplicativeTypeCommHopfAlgProperty.torus_iff_isMulTorsionFree_geometricCharacterGroup
    (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    torusCommHopfAlgProperty k H ↔
      IsMulTorsionFree (CommHopfAlgCat.geometricCharacterGroup H.obj) := by
  obtain ⟨G, ⟨i⟩⟩ :=
    (multiplicativeTypeCommHopfAlgProperty_iff_exists_iso_coordinateRing k H).mp hH
  exact (torus_iff_isMulTorsionFree_of_baseChange_iso_coordinateRing G i).trans
    (CommHopfAlgCat.geometricCharacterGroupEquivOfIso k H G i).isMulTorsionFree_iff.symm

end TauCeti
