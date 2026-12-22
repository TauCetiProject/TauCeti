/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Finite sums of singleton multisets and maps of nonempty products

Summing `{g a}` in `Multiset β` over `a ∈ s` recovers the mapped underlying multiset `s.val.map g`
(`Finset.sum_multiset_map_singleton`), complementing Mathlib's `Finset.sum_multiset_singleton`.

A multiplicative map commutes with products over a nonempty finset, even if it does not preserve
`1` (`TauCeti.map_prod_of_nonempty`, and additively `TauCeti.map_sum_of_nonempty`). This is the
`Finset` form of Mathlib's `map_multiset_ne_zero_prod`, and complements `map_prod`, which needs a
monoid homomorphism but no nonemptiness.
-/

public section

namespace Finset

/-- Summing singleton multisets `{g a}` over `a ∈ s` produces `s.val.map g`. -/
@[simp]
theorem sum_multiset_map_singleton {ι β : Type*} (s : Finset ι) (g : ι → β) :
    ∑ a ∈ s, ({g a} : Multiset β) = s.val.map g := by
  rw [sum_eq_multiset_sum, ← Multiset.sum_map_singleton (s.val.map g), Multiset.map_map,
    Function.comp_def]

end Finset

namespace TauCeti

/-- A multiplicative map commutes with products over a nonempty finset. Unlike `map_prod`, the
map need not preserve `1`. -/
@[to_additive /-- An additive map commutes with sums over a nonempty finset. Unlike `map_sum`,
the map need not preserve `0`. -/]
theorem map_prod_of_nonempty {ι M N G : Type*} [CommMonoid M] [CommMonoid N] [FunLike G M N]
    [MulHomClass G M N] (g : G) (f : ι → M) {s : Finset ι} (hs : s.Nonempty) :
    g (∏ i ∈ s, f i) = ∏ i ∈ s, g (f i) := by
  rw [Finset.prod_eq_multiset_prod, map_multiset_ne_zero_prod g (by simpa using hs.ne_empty),
    Multiset.map_map]
  rfl

end TauCeti
