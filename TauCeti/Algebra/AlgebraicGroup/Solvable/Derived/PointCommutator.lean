/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.PointClosure
public import TauCeti.Algebra.AlgebraicGroup.Solvable.CharacterKernel
import TauCeti.Algebra.AlgebraicGroup.CharacterValue

/-!
# Commutators of points of a connected solvable group are unipotent

Let `G` be a reduced connected affine group of finite type over an algebraically closed field
whose group of rational points is solvable. Every character of `G` is trivial on a commutator of
points, and a point of `G` on which every character is trivial is unipotent
(`TauCeti.HopfAlgebra.isUnipotentPoint_of_forall_apply_groupLike_eq_one`). So every element of
the commutator subgroup of the group of points of `G` in any commutative algebra, reduced or
not, is unipotent.

Consequently, if the identity is the only unipotent rational point of `G`, then the rational
points commute; since they are dense, `G` is commutative.

These are the statements for the abstract commutator subgroup of a group of points.
`TauCeti.CommHopfAlgCat.isUnipotentPoint_derived_of_isSolvable` is the counterpart for the points
of the derived closed subgroup.

## Main declarations

* `TauCeti.HopfAlgebra.isUnipotentPoint_of_mem_commutator`: a product of commutators of points
  of a connected solvable group, valued in any commutative algebra, is unipotent.
* `TauCeti.HopfAlgebra.isCocomm_of_forall_isUnipotentPoint_eq_one`: a connected solvable group
  whose only unipotent rational point is the identity is commutative.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 10.6.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), Theorem 19.3.
-/

public section

open WithConv

namespace TauCeti

universe u v w

namespace HopfAlgebra

variable {k : Type u} {H : Type v} [Field k] [IsAlgClosed k] [CommRing H]
  [_root_.HopfAlgebra k H] [Algebra.FiniteType k H] [IsReduced H]
  [ConnectedSpace (PrimeSpectrum H)] [Group.IsSolvable (WithConv (H →ₐ[k] k))]

/-- In a reduced connected solvable affine group over an algebraically closed field, every
element of the commutator subgroup of the group of points valued in any commutative algebra is
unipotent. The coefficient algebra need not be reduced.

This is the statement for the abstract commutator subgroup of the group of points;
`TauCeti.CommHopfAlgCat.isUnipotentPoint_derived_of_isSolvable` is its counterpart for the points
of the derived closed subgroup. -/
theorem isUnipotentPoint_of_mem_commutator {A : Type w} [CommRing A] [Algebra k A]
    {g : WithConv (H →ₐ[k] A)} (hg : g ∈ commutator (WithConv (H →ₐ[k] A))) :
    IsUnipotentPoint g := by
  refine isUnipotentPoint_of_forall_apply_groupLike_eq_one fun x ↦ ?_
  -- The value of the character `x` is a homomorphism to the commutative group `Aˣ`.
  have hx : x.characterValue A g = 1 :=
    MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker (x.characterValue A) hg)
  simpa only [GroupLike.val_characterValue, Units.val_one] using congrArg Units.val hx

/-- A reduced connected solvable affine group over an algebraically closed field whose only
unipotent rational point is the identity is commutative. -/
theorem isCocomm_of_forall_isUnipotentPoint_eq_one
    (h : ∀ g : WithConv (H →ₐ[k] k), IsUnipotentPoint g → g = 1) :
    Coalgebra.IsCocomm k H := by
  rw [← CommHopfAlgCat.derivedDefiningIdeal_eq_augmentation_iff_isCocomm,
    CommHopfAlgCat.derivedDefiningIdeal_eq_vanishingIdeal_commutator,
    HopfIdeal.vanishingIdeal_eq_augmentation_iff, eq_bot_iff]
  exact fun g hg ↦ Subgroup.mem_bot.mpr (h g (isUnipotentPoint_of_mem_commutator hg))

end HopfAlgebra

end TauCeti
