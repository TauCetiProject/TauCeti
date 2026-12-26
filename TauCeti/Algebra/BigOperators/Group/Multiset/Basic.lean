/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs

/-!
# Products of constant images over a multiset

If `f` takes the constant value `b` on the elements of a multiset `s`, then the product of the
images of `s` is `b ^ card s` (`Multiset.prod_map_eq_pow_card`), and their sum is `card s • b`
(`Multiset.sum_map_eq_card_nsmul`). These are the multiset counterparts of
`Finset.prod_eq_pow_card` and `Finset.sum_eq_card_nsmul`.
-/

public section

namespace Multiset

variable {α M : Type*} [CommMonoid M]

/-- If `f x = b` for every `x ∈ s`, then `∏_{x ∈ s} f x = b ^ card s`. -/
@[to_additive sum_map_eq_card_nsmul
  /-- If `f x = b` for every `x ∈ s`, then `∑_{x ∈ s} f x = card s • b`. -/]
theorem prod_map_eq_pow_card {f : α → M} {b : M} {s : Multiset α} (h : ∀ x ∈ s, f x = b) :
    (s.map f).prod = b ^ card s := by
  rw [map_congr rfl h, map_const', prod_replicate]

end Multiset
