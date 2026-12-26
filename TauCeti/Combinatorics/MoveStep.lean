/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Logic.Relation

/-!
# Steps by a set of moves

A set `M` of integer vectors `m : ι → ℤ` acts on `ℕ^ι` by steps `x ↦ x ± m`: `y` arises from `x`
by one step of `M` if `y = x + m` or `x = y + m` coordinatewise for some `m ∈ M`. The relation
uses no matrix and no polynomial. Markov bases of an integer matrix
(`TauCeti.Combinatorics.VectorPartition.MarkovBasis`) and the binomials of moves
(`TauCeti.RingTheory.MvPolynomial.Binomial.Move`) both use it.

## Main definitions

* `Set.IsMoveStep M x y`: `y = x + m` or `x = y + m` coordinatewise for some `m ∈ M`, the
  symmetric closure `Relation.SymmGen` of the steps `y = x + m`.

## Main statements

* `Set.isMoveStep_iff`: the unfolded form of `Set.IsMoveStep`.
* `Set.IsMoveStep.symm`: the relation `Set.IsMoveStep M` is symmetric.
* `Set.IsMoveStep.add_right`: adding `w` to both ends of a step of `M` gives a step of `M`.
* `Set.IsMoveStep.of_forall_mem_or_neg_mem`: steps of `N` are steps of `M` if `N ⊆ M` up to sign.

## References

* Diaconis and Sturmfels (1998), for the fundamental theorem of Markov bases.
-/

public section

variable {ι : Type*}

namespace Set

/-- `y` arises from `x` by adding or subtracting one vector of `M`: the symmetric closure of the
relation "`y = x + m` coordinatewise for some `m ∈ M`". -/
def IsMoveStep (M : Set (ι → ℤ)) (x y : ι → ℕ) : Prop :=
  Relation.SymmGen (fun u v : ι → ℕ => ∃ m ∈ M, ∀ j, (v j : ℤ) = u j + m j) x y

variable {M : Set (ι → ℤ)} {x y : ι → ℕ}

/-- `y` arises from `x` by one step of `M` exactly when some `m ∈ M` has `y = x + m` or
`x = y + m` coordinatewise. -/
theorem isMoveStep_iff :
    M.IsMoveStep x y ↔ ∃ m ∈ M, (∀ j, (y j : ℤ) = x j + m j) ∨ ∀ j, (x j : ℤ) = y j + m j := by
  simp only [IsMoveStep, Relation.SymmGen, and_or_left, exists_or]

/-- The relation `M.IsMoveStep` is symmetric. -/
@[symm]
theorem IsMoveStep.symm (h : M.IsMoveStep x y) : M.IsMoveStep y x :=
  Relation.SymmGen.symm h

/-- Adding the same vector `w` to both ends of a step of `M` gives a step of `M`. -/
theorem IsMoveStep.add_right (h : M.IsMoveStep x y) (w : ι → ℕ) :
    M.IsMoveStep (x + w) (y + w) := by
  obtain ⟨m, hm, h⟩ := isMoveStep_iff.1 h
  refine isMoveStep_iff.2 ⟨m, hm, h.imp (fun h j => ?_) fun h j => ?_⟩ <;>
    rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, Nat.cast_add, h j, add_right_comm]

/-- If `M` contains every vector of `N` up to sign, then a step of `N` is a step of `M`. -/
theorem IsMoveStep.of_forall_mem_or_neg_mem {N : Set (ι → ℤ)} (h : N.IsMoveStep x y)
    (hNM : ∀ m ∈ N, m ∈ M ∨ -m ∈ M) : M.IsMoveStep x y := by
  obtain ⟨m, hm, h⟩ := isMoveStep_iff.1 h
  exact isMoveStep_iff.2 <| (hNM m hm).elim (⟨m, ·, h⟩) (⟨-m, ·, h.symm.imp
    (fun h j => by simp [h j]) fun h j => by simp [h j]⟩)

end Set
