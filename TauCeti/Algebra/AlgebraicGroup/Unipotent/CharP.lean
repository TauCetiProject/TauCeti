/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.GroupTheory.PGroup
public import TauCeti.Algebra.AlgebraicGroup.Frobenius.FiniteField
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.CharP
import TauCeti.Algebra.WithConv
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.RingTheory.FiniteType.AlgHom

/-!
# Unipotent groups in characteristic `p`: the points form a `p`-group

Let `H` be the coordinate algebra of a unipotent affine group `U` of finite type over a field `k`,
and let `K` be a commutative `k`-algebra of characteristic `p`. Every point of `U` with values in
`K` is unipotent, so it has `p`-power order: the group `U(K)` is a `p`-group. When `K` is finite,
for example a finite field, `U(K)` is a finite `p`-group, so its order is a power of `p` and is a
unit in every ring in which `p` is a unit. The same holds for the group `U(K)^F` of points fixed
by a Frobenius endomorphism `F`, when `U` is defined over a finite field and `K` is a domain, for
example an algebraic closure of that field.

This is the reason the unipotent radical `U` of a parabolic subgroup of a finite group of Lie type
in characteristic `p` has an averaging idempotent `|U|⁻¹ ∑ u` over every coefficient ring in which
`p` is invertible (Dudas–Michel, proof of Proposition 9.4).

## Main declarations

* `TauCeti.unipotentCommHopfAlgProperty.isPGroup_points`: the points of a unipotent group of finite
  type with values in a ring of characteristic `p` form a `p`-group.
* `TauCeti.unipotentCommHopfAlgProperty.isUnit_natCard_points`: over a finite ring of prime
  characteristic `p`, the number of points is a unit in every semiring in which `p` is a unit.
* `TauCeti.unipotentCommHopfAlgProperty.isUnit_natCard_fixedSubgroup_frobeniusPoints`: for a
  unipotent group over a finite field of characteristic `p`, the number of Frobenius-fixed points
  with values in a domain is a unit in every semiring in which `p` is a unit.

## References

* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations*
  (2015), Proposition 9.4.
-/

public section

open WithConv

namespace TauCeti

universe u v

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

namespace unipotentCommHopfAlgProperty

variable (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
  {K : Type v} [CommRing K] [Algebra k K]
include hH

/-- **The points of a unipotent group in characteristic `p` form a `p`-group.** For a unipotent
affine group of finite type over a field `k` and a commutative `k`-algebra `K` of characteristic
`p`, every point with values in `K` has `p`-power order. -/
theorem isPGroup_points (p : ℕ) [CharP K p] : IsPGroup p (WithConv (H →ₐ[k] K)) := fun g ↦
  (hH.isUnipotentPoint g).exists_pow_char_pow_eq_one p

/-- **The number of points of a unipotent group over a finite ring of characteristic `p` is a
unit wherever `p` is.** For a unipotent affine group of finite type over a field `k`, a finite
commutative `k`-algebra `K` of prime characteristic `p` and a semiring `M` in which `p` is a unit,
the order of the group of points with values in `K` is a unit of `M`. -/
theorem isUnit_natCard_points (p : ℕ) [Fact p.Prime] [CharP K p] [Finite K] {M : Type*}
    [Semiring M] (hp : IsUnit (p : M)) : IsUnit (Nat.card (WithConv (H →ₐ[k] K)) : M) :=
  (hH.isPGroup_points p).isUnit_natCard hp

/-- **The number of Frobenius-fixed points of a unipotent group is a unit wherever `p` is.** For
a unipotent affine group `U` of finite type over a finite field `k` of characteristic `p`, a
`k`-algebra `K` that is a domain, for example an algebraic closure of `k`, and `n ≠ 0`, the group
`U(K)^F` of points fixed by the `|k| ^ n`-Frobenius `F` is a finite `p`-group, so its order is a
unit of every semiring `M` in which `p` is a unit. -/
theorem isUnit_natCard_fixedSubgroup_frobeniusPoints [Fintype k] [IsDomain K] (p : ℕ)
    [Fact p.Prime] [CharP K p] {n : ℕ} (hn : n ≠ 0) {M : Type*} [Semiring M]
    (hp : IsUnit (p : M)) :
    IsUnit (Nat.card (fixedSubgroup
      (FiniteField.frobeniusPoints k n (H := H) (A := K))) : M) :=
  have := FiniteField.finite_fixedSubgroup_frobeniusPoints (K := k) (H := H) (A := K) hn
  ((hH.isPGroup_points p).to_subgroup _).isUnit_natCard hp

end unipotentCommHopfAlgProperty

end TauCeti
