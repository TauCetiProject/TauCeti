/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Torsion
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree

/-!
# Finite generation of characters; the character lattice

Let `H` be a commutative Hopf algebra over a field `k`, the coordinate algebra of an affine group
`G`. The group-like elements of `H` are the characters `G → 𝔾ₘ` defined over `k`.

If `H` is of finite type, the characters of `G` form a finitely generated group
(`TauCeti.GroupLike.instFGOfFiniteType`). Evaluation embeds the group algebra `k[X]` on the
characters `X` into `H`, since group-like elements are linearly independent. A Hopf subalgebra of
a finite-type commutative Hopf algebra over a field is of finite type, so `k[X]` is of finite
type, which happens only for finitely generated `X`. Neither smoothness nor connectedness is
needed: for `μ_n` the group is `ℤ/n`.

If moreover `H` is reduced with connected spectrum, then the characters are torsion free, so they
form a free abelian group of finite rank
(`TauCeti.GroupLike.free_additive_of_isReduced_of_connectedSpace`). In particular this holds over
the base field for a geometrically reduced and geometrically connected affine group
(`TauCeti.CommHopfAlgCat.free_additive_groupLike`), and then also over an algebraic closure
(`TauCeti.CommHopfAlgCat.free_additiveCharacterGroup`). This applies to every smooth
geometrically connected affine group of finite type.

## Main declarations

* `TauCeti.GroupLike.instFGOfFiniteType`: the group-like elements of a finite-type commutative
  Hopf algebra over a field form a finitely generated group. Through Mathlib's
  `AddMonoid.FG.to_moduleFinite_int`, their additive form is a finite `ℤ`-module.
* `TauCeti.MultiplicativeType.instFGCharacterGroup`: the same for the characters over an extension
  of the base field.
* `TauCeti.GroupLike.free_additive_of_isReduced_of_connectedSpace`: the characters of a reduced
  finite-type commutative Hopf algebra with connected spectrum form a free abelian group.
* `TauCeti.CommHopfAlgCat.free_additive_groupLike`,
  `TauCeti.CommHopfAlgCat.free_additive_groupLike_of_smooth`: the characters over the base field
  of a geometrically reduced, geometrically connected affine group form a free abelian group.
* `TauCeti.CommHopfAlgCat.free_additiveCharacterGroup`,
  `TauCeti.CommHopfAlgCat.free_additiveCharacterGroup_of_smooth`: the same for the geometric
  characters.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 2.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

variable {k : Type u} [Field k]

namespace GroupLike

variable (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- **The characters of an affine group of finite type are finitely generated.** The group-like
elements of a finite-type commutative Hopf algebra over a field form a finitely generated
group. -/
instance instFGOfFiniteType : Group.FG (_root_.GroupLike k H) := by
  have : Algebra.FiniteType k (MonoidAlgebra k (_root_.GroupLike k H)) :=
    _root_.CommHopfAlgCat.finiteType_of_injective (K := .of k H)
      (H := .of k (MonoidAlgebra k (_root_.GroupLike k H)))
      (_root_.CommHopfAlgCat.ofHom (MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := H)))
      (liftGroupLikeBialgHom_injective k H)
  exact MonoidAlgebra.finiteType_iff_fg.1 this

/-- **The characters over an extension are finitely generated.** The characters over an extension
`L` of `k` of an affine group of finite type over `k` form a finitely generated group. -/
instance _root_.TauCeti.MultiplicativeType.instFGCharacterGroup (L : Type u) [Field L]
    [Algebra k L] : Group.FG (MultiplicativeType.CharacterGroup k L H) :=
  instFGOfFiniteType (L ⊗[k] H)

/-- **Characters form a lattice.** The characters of a reduced finite-type commutative Hopf
algebra over a field with connected spectrum form a free abelian group, of finite rank by
`TauCeti.GroupLike.instFGOfFiniteType`. -/
theorem free_additive_of_isReduced_of_connectedSpace [IsReduced H]
    [ConnectedSpace (PrimeSpectrum H)] :
    Module.Free ℤ (Additive (_root_.GroupLike k H)) :=
  have := isMulTorsionFree_groupLike_of_isReduced_of_connectedSpace k H
  Module.free_int_of_isAddTorsionFree _

end GroupLike

namespace CommHopfAlgCat

variable (H : CommHopfAlgCat.{u} k) [Algebra.FiniteType k H]

/-- **Rational characters form a lattice.** The characters over the base field of a geometrically
reduced, geometrically connected affine group of finite type form a free abelian group, of finite
rank by `TauCeti.GroupLike.instFGOfFiniteType`. -/
theorem free_additive_groupLike (hred : geometricallyReducedCommHopfAlgProperty k H)
    (hconn : geometricallyConnectedCommHopfAlgProperty k H) :
    Module.Free ℤ (Additive (GroupLike k H)) :=
  have := hred.isReduced
  have := hconn.connectedSpace
  GroupLike.free_additive_of_isReduced_of_connectedSpace H

/-- **Rational characters form a lattice**, for a smooth geometrically connected affine group of
finite type. -/
theorem free_additive_groupLike_of_smooth (hsmooth : smoothCommHopfAlgProperty k H)
    (hconn : geometricallyConnectedCommHopfAlgProperty k H) :
    Module.Free ℤ (Additive (GroupLike k H)) :=
  free_additive_groupLike H (geometricallyReducedCommHopfAlgProperty_of_smooth k H hsmooth) hconn

/-- **Geometric characters form a lattice.** The geometric characters of a geometrically reduced,
geometrically connected affine group of finite type form a free abelian group, of finite rank by
`TauCeti.GroupLike.instFGOfFiniteType`. -/
theorem free_additiveCharacterGroup (hred : geometricallyReducedCommHopfAlgProperty k H)
    (hconn : geometricallyConnectedCommHopfAlgProperty k H) :
    Module.Free ℤ (additiveCharacterGroup H) :=
  have := isAddTorsionFree_additiveCharacterGroup H hred hconn
  Module.free_int_of_isAddTorsionFree _

/-- **Geometric characters form a lattice**, for a smooth geometrically connected affine group of
finite type. -/
theorem free_additiveCharacterGroup_of_smooth (hsmooth : smoothCommHopfAlgProperty k H)
    (hconn : geometricallyConnectedCommHopfAlgProperty k H) :
    Module.Free ℤ (additiveCharacterGroup H) :=
  free_additiveCharacterGroup H (geometricallyReducedCommHopfAlgProperty_of_smooth k H hsmooth)
    hconn

end CommHopfAlgCat

end TauCeti
