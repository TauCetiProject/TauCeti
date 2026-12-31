/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index

/-!
# Subgroups of coprime index

If two subgroups `H` and `K` of a group have coprime indices, then indices multiply over their
intersection, `[G : H ∩ K] = [G : H] [G : K]`, and so `K` has the same index in `H` as in the whole
group, `[H : H ∩ K] = [G : K]`. Both indices divide `[G : H ∩ K]`, which gives one inequality, and
Mathlib's `Subgroup.index_inf_le` gives the other.

This is how Hall subgroups for different sets of primes meet: a Hall subgroup for the primes
other than `p` meets every subgroup of index prime to `p` in a Hall subgroup of that subgroup.

No finiteness is assumed: an infinite index is read as `0`, which is coprime only to `1`, and then
the other subgroup is the whole group.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- Indices multiply over the intersection of two subgroups of coprime index:
`[G : H ∩ K] = [G : H] [G : K]`. -/
@[to_additive /-- Indices multiply over the intersection of two additive subgroups of coprime
index: `[G : H ∩ K] = [G : H] [G : K]`. -/]
theorem index_inf_eq_index_mul_index_of_coprime (h : Nat.Coprime H.index K.index) :
    (H ⊓ K).index = H.index * K.index := by
  refine le_antisymm index_inf_le ?_
  rcases eq_or_ne (H ⊓ K).index 0 with h0 | h0
  · rw [h0, Nat.le_zero, mul_eq_zero]
    by_contra! hne
    exact index_inf_ne_zero hne.1 hne.2 h0
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
      (h.mul_dvd_of_dvd_of_dvd (index_dvd_of_le inf_le_left) (index_dvd_of_le inf_le_right))

/-- If `[G : H]` and `[G : K]` are coprime, then `K` has the same index in `H` as in the whole
group: `[H : H ∩ K] = [G : K]`. -/
@[to_additive /-- If `[G : H]` and `[G : K]` are coprime, then the additive subgroup `K` has the
same index in `H` as in the whole group: `[H : H ∩ K] = [G : K]`. -/]
theorem relIndex_eq_index_of_coprime (h : Nat.Coprime H.index K.index) :
    K.relIndex H = K.index := by
  rcases eq_or_ne H.index 0 with h0 | h0
  · rw [h0, Nat.coprime_zero_left] at h
    rw [h, index_eq_one.mp h, relIndex_top_left]
  · refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h0) ?_
    rw [← index_inf, inf_comm, index_inf_eq_index_mul_index_of_coprime h, mul_comm]

end Subgroup
