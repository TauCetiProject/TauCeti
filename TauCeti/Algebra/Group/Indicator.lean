/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.Set.Prod

/-!
# Sums and products of indicator functions

For disjoint sets `U` and `V`, the function `U.indicator f + V.indicator g` is `f` on `U` and `g`
on `V`. An indicator on a product strip `s ×ˢ univ` evaluates pointwise to the `s`-indicator of
the corresponding section (`Set.indicator_prod_univ`).

## Main results

* `Disjoint.indicator_add_indicator_apply_of_mem_left`: on `U`, `U.indicator f + V.indicator g`
  is `f`.
* `Disjoint.indicator_add_indicator_apply_of_mem_right`: on `V`, `U.indicator f + V.indicator g`
  is `g`.
* `Set.indicator_prod_univ`: pointwise reduction of `(s ×ˢ univ).indicator f` to an
  `s`-indicator.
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

/-- An indicator on a product strip `s ×ˢ univ` evaluates at `(a, b)` to the `s`-indicator of
the `b`-section at `a`. -/
theorem Set.indicator_prod_univ {α β γ : Type*} [Zero γ] (s : Set α) (f : α × β → γ)
    (a : α) (b : β) :
    (s ×ˢ (univ : Set β)).indicator f (a, b) = s.indicator (fun r ↦ f (r, b)) a := by
  rw [Set.prod_univ, ← Set.indicator_comp_right (fun r ↦ (r, b))]
  rfl
