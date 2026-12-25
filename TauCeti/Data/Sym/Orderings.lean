/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Data.Nat.Choose.Multinomial
public import TauCeti.Data.Sym.Basic

/-!
# The number of orderings of an unordered tuple

The ordered tuples `f : Fin n → α` underlying an unordered tuple `s : Sym α n` are counted by the
multinomial coefficient `Multiset.countPerms` of the multiplicities of `s`. For `α = Fin 2` it is a
binomial coefficient. The type `α` may be infinite.

## Main results

* `Sym.natCard_ofFn_eq_countPerms`: the number of orderings of `s` is `(s : Multiset α).countPerms`.
* `TauCeti.countPerms_symFinTwoEquiv_symm`: the unordered `n`-tuple over `Fin 2` with `i` entries
  `0` has `n.choose i` orderings.
-/

public section

namespace Sym

variable {α : Type*} {n : ℕ}

/-- The number of ordered tuples underlying `s` is the multinomial coefficient of the
multiplicities of `s`. -/
theorem natCard_ofFn_eq_countPerms [DecidableEq α] (s : Sym α n) :
    Nat.card {f : Fin n → α // ofFn f = s} = (s : Multiset α).countPerms := by
  simpa only [Fin.univ_val_map, ← coe_ofFn, coe_inj] using
    Nat.card_subtype_map_univ_eq_countPerms (X := Fin n) (s := (s : Multiset α)) (by simp)

end Sym

namespace TauCeti

/-- The unordered `n`-tuple over `Fin 2` with `i` entries `0` has `n.choose i` orderings. -/
theorem countPerms_symFinTwoEquiv_symm (n : ℕ) (i : Fin (n + 1)) :
    ((symFinTwoEquiv n).symm i : Multiset (Fin 2)).countPerms = n.choose i := by
  rw [Multiset.countPerms, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _),
    Finset.univ_fin2, Nat.binomial_eq_choose Fin.zero_ne_one]
  simp [Multiset.count_replicate, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.isLt)]

end TauCeti
