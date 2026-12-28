/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Comparing two sums by reading a rectangular array in two ways

Let `α` and `β` be finite types, and let an array indexed by `β × α` have entries that can be
written both as values `f (p b a)` of a function on `α` and as values `g (q b a)` of a function on
`β`. If every row `a ↦ p b a` runs once through `α` and every column `b ↦ q b a` runs once through
`β`, then summing the array by rows and by columns gives
`card β • ∑ a, f a = card α • ∑ b, g b`
(`Fintype.card_nsmul_sum_eq_card_nsmul_sum_of_bijective`, and
`Fintype.prod_pow_card_eq_prod_pow_card_of_bijective` for products).

For instance, let a group `G` act transitively on `α` from the left and on `β` from the right, and
let `u : G → α` and `v : G → β` be the orbit maps of two base points, with sections `s` and `r`.
Then `p b a = u (r b * s a)` and `q b a = v (r b * s a)` satisfy the two conditions, so the identity
compares the sums of two functions `f` and `g` with `f ∘ u = g ∘ v`.
-/

public section

namespace Fintype

/-- **Double counting.** If `f (p b a) = g (q b a)` for all `b` and `a`, where every row `p b` is a
bijection of `α` and every column `b ↦ q b a` is a bijection of `β`, then the products of `f` and
`g` agree after raising each to the cardinality of the other index type. -/
@[to_additive card_nsmul_sum_eq_card_nsmul_sum_of_bijective
/-- **Double counting.** If `f (p b a) = g (q b a)` for all `b` and `a`, where every row `p b` is a
bijection of `α` and every column `b ↦ q b a` is a bijection of `β`, then the sums of `f` and `g`
agree after scaling each by the cardinality of the other index type. -/]
theorem prod_pow_card_eq_prod_pow_card_of_bijective {α β M : Type*} [Fintype α] [Fintype β]
    [CommMonoid M] {p : β → α → α} {q : β → α → β} (hp : ∀ b, Function.Bijective (p b))
    (hq : ∀ a, Function.Bijective fun b ↦ q b a) {f : α → M} {g : β → M}
    (hfg : ∀ b a, f (p b a) = g (q b a)) :
    (∏ a, f a) ^ card β = (∏ b, g b) ^ card α := by
  calc (∏ a, f a) ^ card β
      = ∏ b, ∏ a, f (p b a) := by
        simp only [(hp _).prod_comp f, Finset.prod_const, Finset.card_univ]
    _ = ∏ a, ∏ b, g (q b a) := by simp only [hfg, Finset.prod_comm (s := Finset.univ (α := β))]
    _ = (∏ b, g b) ^ card α := by
        simp only [(hq _).prod_comp g, Finset.prod_const, Finset.card_univ]

end Fintype
