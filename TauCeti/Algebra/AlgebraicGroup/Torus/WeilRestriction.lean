/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.WeilRestriction
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.WeilRestriction
public import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Characterization
import TauCeti.Algebra.Group.Equiv.Pow

/-!
# Weil restriction of tori

Let `L/K` be a finite separable extension and let `T` be a torus over `L`. This file shows that
`Res_{L/K} T` is a torus over `K`: it is of multiplicative type, and its character group is
torsion-free since it is a product of copies of the character lattice of `T`. As a group of
multiplicative type it is the Weil restriction of `T`, so
`TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.WeilRestriction` and
`TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.WeilRestriction` compute its character and
cocharacter lattices.

## Main declarations

* `TauCeti.torusCommHopfAlgProperty.weilRestriction`: the Weil restriction of a torus is a torus.
* `TauCeti.HopfIdeal.torusCommHopfAlgProperty_quotient_weilRestriction`: if `T` is a torus of `G`,
  then `Res_{L/K} T` is a torus of `Res_{L/K} G`.
* `TauCeti.TorusCommHopfAlgCat.weilRestriction`: the Weil restriction as an object of the category
  of tori.
* `TauCeti.TorusCommHopfAlgCat.toMultiplicativeTypeCommHopfAlgCat_weilRestriction`: it agrees with
  the Weil restriction of groups of multiplicative type.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12 and Lemma 14.39.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable (K : Type u) {L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L]

/-- **The Weil restriction of a torus is a torus**, for a finite separable extension `L/K`. -/
theorem torusCommHopfAlgProperty.weilRestriction {H : FiniteTypeCommHopfAlgCat.{u, u} L}
    (hH : torusCommHopfAlgProperty L H) :
    torusCommHopfAlgProperty K (.of K (Algebra.WeilRestriction K L H)) := by
  have hm := hH.multiplicativeType
  have := hm.torus_iff_isMulTorsionFree_geometricCharacterGroup.1 hH
  exact (hm.weilRestriction K).torus_iff_isMulTorsionFree_geometricCharacterGroup.2 <|
    (CommHopfAlgCat.weilRestrictionCharacterEquiv (K := K) IsSepClosed.lift rfl H.obj
      default).toAddEquiv.toMultiplicativeLeft.isMulTorsionFree_iff.1 inferInstance

/-- **The Weil restriction of a torus of `G` is a torus of the Weil restriction of `G`.** -/
theorem HopfIdeal.torusCommHopfAlgProperty_quotient_weilRestriction
    {H : FiniteTypeCommHopfAlgCat.{u, u} L} {T : HopfIdeal L H.obj}
    (hT : torusCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.quotient H T)) :
    torusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient
      (.of K (Algebra.WeilRestriction K L H)) (T.weilRestriction K)) :=
  (torusCommHopfAlgProperty K).prop_of_iso
    (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientWeilRestrictionIso K H.obj T).symm)
    (hT.weilRestriction K)

namespace TorusCommHopfAlgCat

-- `implicit_reducible` as for `MultiplicativeTypeCommHopfAlgCat.weilRestriction`
/-- The Weil restriction of a torus along a finite separable extension. -/
@[expose, implicit_reducible] noncomputable def weilRestriction (T : TorusCommHopfAlgCat L) :
    TorusCommHopfAlgCat K :=
  ⟨.of K (Algebra.WeilRestriction K L T.obj), T.property.weilRestriction K⟩

/-- The coordinate ring of `Res_{L/K} T` is the Weil restriction of the coordinate ring of `T`. -/
@[simp]
theorem weilRestriction_obj (T : TorusCommHopfAlgCat L) :
    (T.weilRestriction K).obj = .of K (Algebra.WeilRestriction K L T.obj) := (rfl)

/-- The Weil restriction of a torus, regarded as a group of multiplicative type, is the Weil
restriction of the group of multiplicative type. -/
@[simp]
theorem toMultiplicativeTypeCommHopfAlgCat_weilRestriction (T : TorusCommHopfAlgCat L) :
    toMultiplicativeTypeCommHopfAlgCat (T.weilRestriction K) =
      (toMultiplicativeTypeCommHopfAlgCat T).weilRestriction K := (rfl)

end TorusCommHopfAlgCat

end TauCeti
