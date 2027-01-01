/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets

/-!
# Uniform margins for finitely many strict inequalities

In a nontrivial linearly ordered additive group, finitely many strict inequalities `f i < g i`
hold with a common positive margin `δ`: `f i + δ ≤ g i` for every `i`. For a nonempty index type
the margin is the least gap `g i - f i`; for an empty one any positive element works.

## Main results

* `TauCeti.exists_pos_forall_add_le_of_forall_lt`: finitely many strict inequalities hold with a
  uniform positive margin.
* `Finset.exists_pos_forall_add_lt_of_mem`: strictly ordered pairs in a finite set have a
  common positive step that preserves the strict inequality.
-/

public section

namespace TauCeti

variable {ι α : Type*} [Finite ι] [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
  [Nontrivial α]

/-- Finitely many strict inequalities `f i < g i` hold with a uniform positive margin:
`f i + δ ≤ g i` for some `δ > 0` and every `i`. -/
theorem exists_pos_forall_add_le_of_forall_lt {f g : ι → α} (h : ∀ i, f i < g i) :
    ∃ δ > 0, ∀ i, f i + δ ≤ g i := by
  cases isEmpty_or_nonempty ι
  · obtain ⟨δ, hδ⟩ := exists_zero_lt (α := α)
    exact ⟨δ, hδ, isEmptyElim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i ↦ g i - f i
    exact ⟨g i₀ - f i₀, sub_pos.2 (h i₀), fun i ↦ le_sub_iff_add_le'.1 (hi₀ i)⟩

end TauCeti

/-- In a nontrivial, densely linearly ordered commutative additive monoid with order
cancellation and additive differences, a finite set `T` admits a positive step smaller than the
gap between any two strictly ordered elements of `T`. -/
theorem Finset.exists_pos_forall_add_lt_of_mem {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedCancelAddMonoid α] [Nontrivial α] [DenselyOrdered α] [ExistsAddOfLE α]
    (T : Finset α) : ∃ ε > 0, ∀ a ∈ T, ∀ b ∈ T, a < b → a + ε < b := by
  obtain ⟨ε, hε, h⟩ := Pi.exists_forall_pos_add_lt
    (x := fun p : {p : T × T // (p.1 : α) < p.2} => (p.val.1 : α))
    (y := fun p => (p.val.2 : α)) fun p => p.property
  exact ⟨ε, hε, fun a ha b hb hab => h ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩⟩
