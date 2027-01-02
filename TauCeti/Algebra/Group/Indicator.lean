/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Notation.Indicator

/-!
# Indicator functions of disjoint sets and of coordinate vectors

For disjoint sets `U` and `V`, the function `U.indicator f + V.indicator g` is `f` on `U` and `g`
on `V`. The function `Pi.single i a` is its own indicator on every set that contains `i`. Mathlib's
bundled homomorphism `Set.indicatorHom` takes a function to its indicator.

## Main results

* `Disjoint.indicator_add_indicator_apply_of_mem_left`: on `U`, `U.indicator f + V.indicator g`
  is `f`.
* `Disjoint.indicator_add_indicator_apply_of_mem_right`: on `V`, `U.indicator f + V.indicator g`
  is `g`.
* `Set.indicator_single_of_mem`: `s.indicator (Pi.single i a) = Pi.single i a` for `i ∈ s`.
* `Set.mulIndicatorHom_apply`, `Set.indicatorHom_apply`: the values of Mathlib's bundled
  homomorphisms `Set.mulIndicatorHom` and `Set.indicatorHom`.
-/

public section

open Set

variable {X β : Type*} [AddZeroClass β] {U V : Set X}

/-- On the first of two disjoint sets `U` and `V`, the function `U.indicator f + V.indicator g` is
`f`. -/
theorem Disjoint.indicator_add_indicator_apply_of_mem_left (hd : Disjoint U V) (f g : X → β)
    {x : X} (hx : x ∈ U) : (U.indicator f + V.indicator g) x = f x := by
  rw [Pi.add_apply, indicator_of_mem hx, indicator_of_notMem (hd.notMem_of_mem_left hx), add_zero]

/-- On the second of two disjoint sets `U` and `V`, the function `U.indicator f + V.indicator g`
is `g`. -/
theorem Disjoint.indicator_add_indicator_apply_of_mem_right (hd : Disjoint U V) (f g : X → β)
    {x : X} (hx : x ∈ V) : (U.indicator f + V.indicator g) x = g x := by
  rw [Pi.add_apply, indicator_of_mem hx, indicator_of_notMem (hd.notMem_of_mem_right hx), zero_add]

/-- A function supported at the point `i` is its own indicator on every set that contains `i`. -/
theorem Set.indicator_single_of_mem {ι M : Type*} [Zero M] [DecidableEq ι] {s : Set ι} {i : ι}
    (hi : i ∈ s) (a : M) : s.indicator (Pi.single i a) = Pi.single i a :=
  indicator_eq_self.2 (Pi.support_single_subset.trans (singleton_subset_iff.2 hi))

/-- The homomorphism `Set.mulIndicatorHom M s` sends a function to its multiplicative indicator on
`s`. -/
@[to_additive (attr := simp) /-- The homomorphism `Set.indicatorHom M s` sends a function to its
indicator on `s`. -/]
theorem Set.mulIndicatorHom_apply {α M : Type*} [MulOneClass M] (s : Set α) (f : α → M) :
    Set.mulIndicatorHom M s f = s.mulIndicator f :=
  rfl
