/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs

/-!
# Finite semilattices are lattices

A finite meet-semilattice with a greatest element is a lattice: the join of `a` and `b` is the meet
of the finitely many common upper bounds of `a` and `b`, a set that contains `⊤`. Dually, a finite
join-semilattice with a least element is a lattice. This is how lattices such as the partitions of
a finite set are obtained, where the meet is easy to describe and the join is not.

The greatest element cannot be dropped: in the meet-semilattice `{⊥, a, b}` with `a` and `b`
incomparable, `a` and `b` have no upper bound in common.

## Main declarations

* `Finset.isLUB_inf_id_of_coe_eq_upperBounds`: in a meet-semilattice with a greatest element, a set
  with finitely many upper bounds has a least one, their meet. The semilattice may be infinite.
* `TauCeti.latticeOfSemilatticeInfOrderTop`, `TauCeti.latticeOfSemilatticeSupOrderBot`: the lattice
  structure on a finite meet-semilattice with a greatest element, and its dual.
* `TauCeti.latticeOfSemilatticeInfOrderTop_eq`, `TauCeti.inf_filter_le_and_le_eq_sup`: on a finite
  lattice the construction gives back the lattice, whose join is the meet of the common upper
  bounds.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Proposition 3.3.1.
* The construction and the existence argument are ported from
  `EnumerativeCombinatorics/Poset/Lattice/Basic.lean`
  (`latticeOfFiniteSemilatticeInf`, `isLatticePoset_of_finite_of_isMeetSemilatticePoset`,
  `isLatticePoset_of_finite_of_isJoinSemilatticePoset`) of Axiom Math's formalization of that book,
  https://github.com/AxiomMath/EnumerativeCombinatorics,
  commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0.
-/

public section

/-- In a meet-semilattice with a greatest element, if the upper bounds of a set `s` form a finite
set `t`, then the meet of `t` is the least upper bound of `s`. -/
@[to_dual /-- In a join-semilattice with a least element, if the lower bounds of a set `s` form a
finite set `t`, then the join of `t` is the greatest lower bound of `s`. -/]
theorem Finset.isLUB_inf_id_of_coe_eq_upperBounds {M : Type*} [SemilatticeInf M] [OrderTop M]
    (t : Finset M) {s : Set M} (ht : (t : Set M) = upperBounds s) : IsLUB s (t.inf id) :=
  isGLB_upperBounds.1 (ht ▸ t.isGLB_inf_id)

namespace TauCeti

/-- **A finite meet-semilattice with a greatest element is a lattice.** The order and the meet are
the given ones, and the join of `a` and `b` is the meet of their common upper bounds. -/
@[to_dual /-- **A finite join-semilattice with a least element is a lattice.** The order and the
join are the given ones, and the meet of `a` and `b` is the join of their common lower bounds. -/]
abbrev latticeOfSemilatticeInfOrderTop (M : Type*) [SemilatticeInf M] [OrderTop M] [Fintype M]
    [DecidableLE M] : Lattice M where
  __ := ‹SemilatticeInf M›
  __ := SemilatticeSup.ofIsLUB (fun a b => ({c | a ≤ c ∧ b ≤ c} : Finset M).inf id) fun a b =>
    Finset.isLUB_inf_id_of_coe_eq_upperBounds _ (by ext; simp)

/-- On a finite lattice with a greatest element, `latticeOfSemilatticeInfOrderTop` gives back the
lattice structure: the join is determined by the order. -/
@[to_dual /-- On a finite lattice with a least element, `latticeOfSemilatticeSupOrderBot` gives back
the lattice structure: the meet is determined by the order. -/]
theorem latticeOfSemilatticeInfOrderTop_eq (M : Type*) [L : Lattice M] [OrderTop M] [Fintype M]
    [DecidableLE M] : latticeOfSemilatticeInfOrderTop M = L :=
  Lattice.ext fun _ _ => Iff.rfl

/-- In a finite lattice, the meet of the common upper bounds of `a` and `b` is `a ⊔ b`. -/
@[to_dual (attr := simp) /-- In a finite lattice, the join of the common lower bounds of `a` and `b`
is `a ⊓ b`. -/]
theorem inf_filter_le_and_le_eq_sup {M : Type*} [Lattice M] [OrderTop M] [Fintype M] [DecidableLE M]
    (a b : M) : ({c | a ≤ c ∧ b ≤ c} : Finset M).inf id = a ⊔ b :=
  (Finset.isLUB_inf_id_of_coe_eq_upperBounds _ (by ext; simp)).unique isLUB_pair

end TauCeti
