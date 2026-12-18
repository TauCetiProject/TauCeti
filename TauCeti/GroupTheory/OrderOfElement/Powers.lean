/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement

/-!
# Powers of an element of order one less than the cardinality

In a monoid with zero, an element with multiplicative order `n` in a monoid of size
`n + 1` has exactly the nonzero elements as its powers.
-/

public section

namespace Submonoid

/-- If the order of an element is one less than the size of a monoid with zero,
its powers are all the nonzero elements. -/
theorem powers_eq_compl_zero_of_orderOf_add_one_eq_natCard {M : Type*}
    [MonoidWithZero M] {x : M} (h : orderOf x + 1 = Nat.card M) :
    (powers x : Set M) = {0}ᶜ := by
  have : Finite M := Nat.finite_of_card_ne_zero (h ▸ Nat.succ_ne_zero _)
  rcases subsingleton_or_nontrivial M with hM | hM
  · simp [Subsingleton.orderOf_eq] at h
  have hx : IsOfFinOrder x := by
    rw [← orderOf_ne_zero_iff]
    have := Finite.one_lt_card (α := M)
    omega
  have hp : (powers x : Set M).ncard = orderOf x := by
    exact (Nat.card_congr (finEquivPowers hx).symm).trans (Nat.card_fin _)
  have hc : ({0}ᶜ : Set M).ncard = orderOf x :=
    Set.ncard_compl_of_ncard_eq_add {0} (by simpa only [Set.ncard_singleton] using h.symm)
  refine Set.eq_of_subset_of_ncard_le ?_ (hc.trans hp.symm).le (Set.toFinite _)
  intro y hy
  obtain ⟨n, rfl⟩ := (mem_powers_iff y x).mp (SetLike.mem_coe.mp hy)
  simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using (hx.isUnit.pow n).ne_zero

end Submonoid
