/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Logic.Equiv.List

/-!
# Countability of sequence spaces

Sequence spaces such as Cantor space `ℕ → Bool` are uncountable, while their eventually constant
points form a countable set. Together these let a point of Cantor space be chosen outside any
countable family of translates of the eventually constant sequences, as in the proof of
Sierpiński's characterization of the rationals.

## Main results

* `Pi.uncountable_of_left`: a product of nontrivial types over an infinite index type is
  uncountable, by Cantor's diagonal argument.
* `TauCeti.countable_setOf_eventually_eq`: the sequences in a countable type that are eventually
  equal to a given value form a countable set.
-/

public section

open Filter Set

/-- A product of nontrivial types indexed by an infinite type is uncountable. -/
instance Pi.uncountable_of_left {ι : Type*} {π : ι → Type*} [∀ i, Nontrivial (π i)]
    [Infinite ι] : Uncountable (∀ i, π i) := by
  refine uncountable_iff_forall_not_surjective.2 fun u hu => ?_
  let e := Infinite.natEmbedding ι
  -- Cantor's diagonal argument along the embedding `e : ℕ ↪ ι`.
  have h (i : ι) : ∃ y : π i, ∀ n, e n = i → y ≠ u n i := by
    by_cases hi : ∃ n, e n = i
    · obtain ⟨n, rfl⟩ := hi
      obtain ⟨y, hy⟩ := exists_ne (u n (e n))
      exact ⟨y, fun m hm => by rwa [e.injective hm]⟩
    · exact ⟨Classical.arbitrary _, fun n hn => (hi ⟨n, hn⟩).elim⟩
  choose v hv using h
  obtain ⟨n, hn⟩ := hu v
  exact hv (e n) n rfl (by rw [hn])

namespace TauCeti

/-- The sequences in a countable type `α` that are eventually equal to `b` form a countable
set. -/
theorem countable_setOf_eventually_eq {α : Type*} [Countable α] (b : α) :
    {s : ℕ → α | ∀ᶠ n in atTop, s n = b}.Countable := by
  refine (countable_range fun l : List α => fun n => l.getD n b).mono fun s hs => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 hs
  refine ⟨List.ofFn fun i : Fin N => s i, funext fun n => ?_⟩
  by_cases hn : n < N
  · simp [List.getD_eq_getElem?_getD, hn]
  · simp [List.getD_eq_getElem?_getD, hn, hN n (by omega)]

end TauCeti
