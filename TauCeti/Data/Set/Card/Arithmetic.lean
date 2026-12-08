/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Set.Card
import TauCeti.Data.Set.Card

/-!
# Counting by fibres in `ℕ∞`

For a map `f : α → β` to a finite type, the extended number of elements of `α` is the sum over
`b : β` of the extended numbers of elements of the fibres `{a | f a = b}`
(`ENat.card_eq_sum_encard_fiberwise`). This is the extended analogue of Mathlib's
`Finset.card_eq_sum_card_fiberwise`, and it needs no finiteness of `α`: both sides are `⊤` when
`α` is infinite. It is the equality case of Mathlib's `Set.encard_iUnion_le_of_fintype` for the
partition of `α` into fibres, through `Finset.set_encard_biUnion`.

The degree sum of a graph is of this form: the darts of a graph are partitioned by their sources,
and the marks of a marked curve by the components carrying them.
-/

public section

namespace ENat

/-- **Counting by fibres in `ℕ∞`.** For a map `f : α → β` to a finite type, the extended number of
elements of `α` is the sum over `b : β` of the extended numbers of elements of the fibres
`{a | f a = b}`. Unlike `Finset.card_eq_sum_card_fiberwise`, this needs no finiteness of `α`: both
sides are `⊤` when `α` is infinite. -/
theorem card_eq_sum_encard_fiberwise {α β : Type*} [Fintype β] (f : α → β) :
    ENat.card α = ∑ b, {a | f a = b}.encard := by
  rw [← Finset.set_encard_biUnion _ fun b _ b' _ hbb' =>
    Set.disjoint_left.2 fun a (ha : f a = b) (ha' : f a = b') => hbb' (ha.symm.trans ha')]
  simp [Set.iUnion_ofPred]

end ENat
