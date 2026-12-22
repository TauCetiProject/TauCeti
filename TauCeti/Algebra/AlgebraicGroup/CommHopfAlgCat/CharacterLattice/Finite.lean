/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Torsion
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation

/-!
# The characters of an affine group form a lattice

Let `H` be a commutative Hopf algebra over a field `k`, the coordinate algebra of an affine group
`G`. The group-like elements of `H` are the characters `G → 𝔾ₘ` defined over `k`.

If `H` is of finite type, the characters of `G` form a finitely generated group
(`TauCeti.GroupLike.instFGOfFiniteType`). Evaluation embeds the group algebra `k[X]` on the
characters `X` into `H`, since group-like elements are linearly independent. A Hopf subalgebra of
a finite-type commutative Hopf algebra over a field is of finite type, so `k[X]` is of finite
type, which happens only for finitely generated `X`. Neither smoothness nor connectedness is
needed: for `μ_n` the group is `ℤ/n`.

If moreover `G` is geometrically reduced and geometrically connected, then no character has
finite order, so the characters over `k` form a free abelian group of finite rank
(`TauCeti.CommHopfAlgCat.free_additive_groupLike`), and so do the characters over an algebraic
closure (`TauCeti.CommHopfAlgCat.free_additiveCharacterGroup`). This applies to every smooth
geometrically connected affine group of finite type.

## Main declarations

* `TauCeti.GroupLike.instFGOfFiniteType`: the group-like elements of a finite-type commutative
  Hopf algebra over a field form a finitely generated group.
* `TauCeti.CommHopfAlgCat.isMulTorsionFree_groupLike`: a geometrically reduced, geometrically
  connected affine group has no character of finite order over the base field.
* `TauCeti.CommHopfAlgCat.free_additive_groupLike`,
  `TauCeti.CommHopfAlgCat.free_additive_groupLike_of_smooth`: its characters over the base field
  form a free abelian group, of finite rank by `TauCeti.GroupLike.instFiniteIntAdditive`.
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
elements of a finite-type commutative Hopf algebra over a field form a finitely generated group:
their group algebra is a Hopf subalgebra, so it is of finite type. -/
instance instFGOfFiniteType : Group.FG (_root_.GroupLike k H) := by
  have : Algebra.FiniteType k (MonoidAlgebra k (_root_.GroupLike k H)) :=
    _root_.CommHopfAlgCat.finiteType_of_injective (K := .of k H)
      (H := .of k (MonoidAlgebra k (_root_.GroupLike k H)))
      (_root_.CommHopfAlgCat.ofHom (MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := H)))
      (liftGroupLikeBialgHom_injective k H)
  exact MonoidAlgebra.finiteType_iff_fg.1 this

/-- The characters of an affine group of finite type, written additively, form a finitely
generated `ℤ`-module. -/
instance instFiniteIntAdditive : Module.Finite ℤ (Additive (_root_.GroupLike k H)) :=
  Module.Finite.iff_addGroup_fg.mpr inferInstance

end GroupLike

namespace CommHopfAlgCat

variable (H : CommHopfAlgCat.{u} k)

/-- **The characters over the base field of a geometrically reduced, geometrically connected
affine group are torsion free**, as they embed in the geometric characters. -/
theorem isMulTorsionFree_groupLike (hred : geometricallyReducedCommHopfAlgProperty k H)
    (hconn : geometricallyConnectedCommHopfAlgProperty k H) :
    IsMulTorsionFree (GroupLike k H) :=
  have := isMulTorsionFree_geometricCharacterGroup H hred hconn
  (groupLikeBaseChange_injective (R := k) (K := AlgebraicClosure k) (A := H)).isMulTorsionFree
    groupLikeBaseChange

variable [Algebra.FiniteType k H]

/-- **Rational characters form a lattice.** The characters over the base field of a geometrically
reduced, geometrically connected affine group of finite type form a free abelian group. Its rank
is finite by `TauCeti.GroupLike.instFiniteIntAdditive`. -/
theorem free_additive_groupLike (hred : geometricallyReducedCommHopfAlgProperty k H)
    (hconn : geometricallyConnectedCommHopfAlgProperty k H) :
    Module.Free ℤ (Additive (GroupLike k H)) := by
  have := isMulTorsionFree_groupLike H hred hconn
  have := IsAddTorsionFree.hasUniqueDiv (M := Additive (GroupLike k H))
  infer_instance

/-- **Rational characters form a lattice**, for a smooth geometrically connected affine group of
finite type. -/
theorem free_additive_groupLike_of_smooth (hsmooth : smoothCommHopfAlgProperty k H)
    (hconn : geometricallyConnectedCommHopfAlgProperty k H) :
    Module.Free ℤ (Additive (GroupLike k H)) :=
  free_additive_groupLike H (geometricallyReducedCommHopfAlgProperty_of_smooth k H hsmooth) hconn

/-- **Geometric characters form a lattice.** The geometric characters of a geometrically reduced,
geometrically connected affine group of finite type form a free abelian group. Its rank is finite
by `TauCeti.GroupLike.instFiniteIntAdditive`. -/
theorem free_additiveCharacterGroup (hred : geometricallyReducedCommHopfAlgProperty k H)
    (hconn : geometricallyConnectedCommHopfAlgProperty k H) :
    Module.Free ℤ (additiveCharacterGroup H) := by
  have := isAddTorsionFree_additiveCharacterGroup H hred hconn
  have := IsAddTorsionFree.hasUniqueDiv (M := additiveCharacterGroup H)
  infer_instance

/-- **Geometric characters form a lattice**, for a smooth geometrically connected affine group of
finite type. -/
theorem free_additiveCharacterGroup_of_smooth (hsmooth : smoothCommHopfAlgProperty k H)
    (hconn : geometricallyConnectedCommHopfAlgProperty k H) :
    Module.Free ℤ (additiveCharacterGroup H) :=
  free_additiveCharacterGroup H (geometricallyReducedCommHopfAlgProperty_of_smooth k H hsmooth)
    hconn

end CommHopfAlgCat

end TauCeti
