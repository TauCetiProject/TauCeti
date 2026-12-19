/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.GroupTheory.PGroup
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.CharP
import TauCeti.Algebra.WithConv
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.RingTheory.FiniteType.AlgHom

/-!
# The dynamic unipotent subgroup in characteristic `p` is a `p`-group

Let `l : 𝔾ₘ → G` be a cocharacter of an affine group `G` of finite type over a field, with dynamic
parabolic `P(l)`, Levi subgroup `Z(l)` and unipotent subgroup `U(l)`. With values in a commutative
algebra `A` of characteristic `p`, every point of `U(l)` is unipotent, hence of `p`-power order:
`U(l)(A)` is a `p`-group, and so is each of its subgroups, for example its subgroup of points
fixed by a Frobenius endomorphism. The kernel of the limit homomorphism `P(l)(A) → Z(l)(A)` is the
same group, seen inside `P(l)(A)`.

When `A` is finite, for example a finite field `𝔽_q`, these groups are finite `p`-groups, so their
order is a power of `p` and is a unit in every ring in which `p` is a unit. For a reductive group
`G` over `𝔽_q` this is the statement that the group of rational points of the unipotent radical
of a parabolic subgroup is a finite `p`-group, whose order is invertible in every coefficient ring
in which `p` is invertible (Dudas–Michel, proof of Proposition 9.4).

## Main declarations

* `TauCeti.Cocharacter.isPGroup_unipotent`: `U(l)(A)` is a `p`-group when `A` has characteristic
  `p`.
* `TauCeti.Cocharacter.isPGroup_ker_limitToLevi`: so is the kernel of `P(l)(A) → Z(l)(A)`.
* `TauCeti.Cocharacter.isUnit_natCard_unipotent`: for finite `A` of prime characteristic `p`, the
  order of `U(l)(A)` is a unit in every semiring in which `p` is a unit.

## References

* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations*
  (2015), Proposition 9.4.
-/

public section

open WithConv

namespace TauCeti.Cocharacter

universe u w

variable {R H : Type u} {A : Type w} [Field R] [CommRing H] [_root_.HopfAlgebra R H]
  [Algebra.FiniteType R H] [CommRing A] [Algebra R A] (l : H →ₐc[R] LaurentPolynomial R)

/-- **The dynamic unipotent subgroup in characteristic `p` is a `p`-group.** For a cocharacter `l`
of an affine group of finite type over a field and a commutative algebra `A` of characteristic
`p`, every point of `U(l)` with values in `A` has `p`-power order. -/
theorem isPGroup_unipotent (p : ℕ) [CharP A p] : IsPGroup p (unipotent A l) :=
  HopfAlgebra.isPGroup_of_forall_isUnipotentPoint p fun _ hg ↦
    isUnipotentPoint_of_mem_unipotent l hg

/-- **The kernel of the limit homomorphism in characteristic `p` is a `p`-group.** For a
cocharacter `l` of an affine group of finite type over a field and a commutative algebra `A` of
characteristic `p`, the kernel of the limit homomorphism `P(l)(A) → Z(l)(A)` onto the Levi
subgroup is a `p`-group: it is the dynamic unipotent subgroup `U(l)(A)`. -/
theorem isPGroup_ker_limitToLevi (p : ℕ) [CharP A p] : IsPGroup p (limitToLevi A l).ker := by
  rw [← range_unipotentToParabolic_eq_ker_limitToLevi]
  exact (isPGroup_unipotent l p).of_surjective (unipotentToParabolic A l).rangeRestrict
    (unipotentToParabolic A l).rangeRestrict_surjective

/-- **The order of the dynamic unipotent subgroup over a finite ring of characteristic `p` is a
unit wherever `p` is.** For a cocharacter `l` of an affine group of finite type over a field, a
finite commutative algebra `A` of prime characteristic `p`, for example a finite field, and a
semiring `M` in which `p` is a unit, the order of `U(l)(A)` is a unit of `M`. -/
theorem isUnit_natCard_unipotent (p : ℕ) [Fact p.Prime] [CharP A p] [Finite A] {M : Type*}
    [Semiring M] (hp : IsUnit (p : M)) : IsUnit (Nat.card (unipotent A l) : M) :=
  (isPGroup_unipotent l p).isUnit_natCard hp

end TauCeti.Cocharacter
