/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CharacterLattice
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic

/-!
# Character groups of groups of multiplicative type

The geometric character group of a finite-type commutative Hopf algebra of multiplicative type
is equivalent to a finitely generated commutative group. Finite generation itself holds for every
finite-type commutative Hopf algebra, by `TauCeti.GroupLike.instFGOfFiniteType`.

## Main declarations

* `TauCeti.CommHopfAlgCat.exists_geometricCharacterGroup_mulEquiv_of_multiplicativeType`: a
  multiplicative-type character group is equivalent to a finitely generated commutative group.

## References

See J. S. Milne, *Algebraic Groups* (2017), Definition 12.14.
-/

public section

namespace TauCeti

universe u

namespace CommHopfAlgCat

variable {k : Type u} [Field k]

/-- The geometric character group of a finite-type commutative Hopf algebra of multiplicative
type is equivalent to a finitely generated commutative group. -/
theorem exists_geometricCharacterGroup_mulEquiv_of_multiplicativeType
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    ∃ G : FGCommGrpCat.{u}, Nonempty (geometricCharacterGroup H.obj ≃* G) := by
  rw [multiplicativeTypeCommHopfAlgProperty_iff_exists_iso_coordinateRing] at hH
  obtain ⟨G, ⟨i⟩⟩ := hH
  exact ⟨G, ⟨geometricCharacterGroupEquivOfIso k H G i⟩⟩

end CommHopfAlgCat

end TauCeti
