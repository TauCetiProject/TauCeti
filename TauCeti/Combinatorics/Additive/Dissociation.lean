/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Additive.Dissociation

/-!
# Signed products over a dissociated set

Mathlib's `MulDissociated s` says that distinct finite subsets of `s` have distinct products.
Equivalently, no signed product `∏ a ∈ t, a ^ ε a` with `ε a ∈ {1, -1}` over a nonempty finite
`t ⊆ s` is trivial. This file records the form with the signs given by a subset `u ⊆ t`, which is
the form in which such products occur when a Riesz product is expanded.

## Main results

* `MulDissociated.prod_div_prod_sdiff_ne_one`: `(∏ a ∈ u, a) / ∏ a ∈ t \ u, a ≠ 1` for
  `u ⊆ t ⊆ s` with `t` nonempty.
-/

public section

open Finset

/-- For a dissociated set `s` and finite sets `u ⊆ t ⊆ s` with `t` nonempty, the product of the
elements of `u` and the inverses of the elements of `t \ u` is not `1`. -/
@[to_additive /-- For a dissociated set `s` and finite sets `u ⊆ t ⊆ s` with `t` nonempty, the sum
of the elements of `u` and the negatives of the elements of `t \ u` is not `0`. -/]
theorem MulDissociated.prod_div_prod_sdiff_ne_one {α : Type*} [CommGroup α] [DecidableEq α]
    {s : Set α} (hs : MulDissociated s) {t u : Finset α} (ht : (t : Set α) ⊆ s) (hu : u ⊆ t)
    (ht0 : t.Nonempty) : (∏ a ∈ u, a) / ∏ a ∈ t \ u, a ≠ 1 := by
  rw [Ne, div_eq_one]
  exact hs.ne ((coe_subset.2 hu).trans ht) ((coe_subset.2 sdiff_subset).trans ht)
    (sdiff_ne_right.2 (.inl ht0.ne_empty)).symm
