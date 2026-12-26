/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Submonoids of ordered monoids of functions

A submonoid of nonnegative functions on a finite type contains a function of largest support: add
up one function for each point at which some function of the submonoid does not vanish. This is how
strictly positive elements of monoids and cones of nonnegative vectors are found.

## Main statements

* `Submonoid.exists_mem_forall_mulSupport_subset`,
  `AddSubmonoid.exists_mem_forall_support_subset`: the existence of an element of largest support.
-/

public section

/-- A submonoid of `ι → M` whose elements are all at least `1` contains an element whose
multiplicative support contains that of every other element. -/
@[to_additive /-- An additive submonoid of `ι → M` whose elements are all nonnegative contains an
element whose support contains the support of every other element. -/]
theorem Submonoid.exists_mem_forall_mulSupport_subset {ι M : Type*} [Finite ι] [CommMonoid M]
    [PartialOrder M] [IsOrderedMonoid M] (S : Submonoid (ι → M)) (hS : ∀ x ∈ S, 1 ≤ x) :
    ∃ x ∈ S, ∀ y ∈ S, Function.mulSupport y ⊆ Function.mulSupport x := by
  classical
  have := Fintype.ofFinite ι
  have h (i : ι) : ∃ x ∈ S, (∃ y ∈ S, y i ≠ 1) → x i ≠ 1 := by
    by_cases hi : ∃ y ∈ S, y i ≠ 1
    · exact hi.imp fun y hy => ⟨hy.1, fun _ => hy.2⟩
    · exact ⟨1, S.one_mem, fun h => absurd h hi⟩
  choose x hxS hx using h
  refine ⟨∏ i, x i, S.prod_mem fun i _ => hxS i, fun y hy i hi h0 => hx i ⟨y, hy, hi⟩ ?_⟩
  rw [Finset.prod_apply] at h0
  exact (Finset.prod_eq_one_iff_of_one_le fun j _ => hS _ (hxS j) i).1 h0 i (Finset.mem_univ i)
