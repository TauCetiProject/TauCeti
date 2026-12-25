/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.Data.Finset.Powerset
import TauCeti.Data.Nat.Choose.Bounds

/-!
# Double counting with sets of `k + 1` elements

`Finset.sum_card_filter_le_mul_card_add_mul_choose` bounds the number of related pairs of a
relation between two finite sets `s` and `t`: if at most `c` elements of `t` are related to all
elements of any given set of `k + 1` elements of `s`, then at most
`k * #t + c * (#s).choose (k + 1)` pairs are related. For the membership relation between points
and curves this bounds the number of incidences.

The bound counts the pairs of a set of `k + 1` elements of `s` and an element of `t` related to
all of them: an element related to `d` elements of `s` occurs in `d.choose (k + 1)` such pairs,
and `d ≤ k + d.choose (k + 1)`.

## References

* H. Kaplan, J. Matoušek and M. Sharir, *Simple proofs of classical theorems in discrete geometry
  via the Guth–Katz polynomial partitioning technique*, Discrete Comput. Geom. 48 (2012),
  499–517; in the numbering of arXiv:1102.5391v1, Lemma 4.2, which bounds the incidences of points
  and curves in the plane under conditions of this kind.
-/

public section

namespace Finset

variable {α β : Type*}

/-- **Double counting with sets of `k + 1` elements.** Let `r` be a relation between the elements
of a finite set `s` and those of a finite set `t`. If, for every set `T` of `k + 1` elements of
`s`, at most `c` elements of `t` are related to all elements of `T`, then the number of pairs
`(a, b)` with `a ∈ s`, `b ∈ t` and `r a b`, counted as the sum over `b ∈ t` of the number of such
`a`, is at most `k * #t + c * (#s).choose (k + 1)`. -/
theorem sum_card_filter_le_mul_card_add_mul_choose (r : α → β → Prop) [∀ a b, Decidable (r a b)]
    {s : Finset α} {t : Finset β} {k c : ℕ}
    (h : ∀ T ∈ s.powersetCard (k + 1), #{b ∈ t | ∀ a ∈ T, r a b} ≤ c) :
    ∑ b ∈ t, #{a ∈ s | r a b} ≤ k * #t + c * (#s).choose (k + 1) := by
  -- Count the pairs of a set `T` and an element `b` related to all of `T` in two ways.
  have hcomm : ∑ b ∈ t, #{T ∈ s.powersetCard (k + 1) | ∀ a ∈ T, r a b} =
      ∑ T ∈ s.powersetCard (k + 1), #{b ∈ t | ∀ a ∈ T, r a b} := by
    simpa only [bipartiteAbove, bipartiteBelow] using
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s.powersetCard (k + 1)) (t := t)
        fun T b => ∀ a ∈ T, r a b).symm
  -- An element `b` related to `d` elements of `s` is related to all elements of
  -- `d.choose (k + 1) ≥ d - k` sets of `k + 1` elements of `s`.
  calc ∑ b ∈ t, #{a ∈ s | r a b}
      ≤ ∑ b ∈ t, (k + #{T ∈ s.powersetCard (k + 1) | ∀ a ∈ T, r a b}) :=
        sum_le_sum fun b _ => by
          rw [← powersetCard_filter, card_powersetCard]
          exact Nat.le_add_choose_succ _ k
    _ = k * #t + ∑ T ∈ s.powersetCard (k + 1), #{b ∈ t | ∀ a ∈ T, r a b} := by
        rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_comm, hcomm]
    _ ≤ k * #t + c * (#s).choose (k + 1) := by
        rw [mul_comm c, ← card_powersetCard, ← Nat.nsmul_eq_mul]
        exact Nat.add_le_add_left (sum_le_card_nsmul _ _ c h) _

end Finset
