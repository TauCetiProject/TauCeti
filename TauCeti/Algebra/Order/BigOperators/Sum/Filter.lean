/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.WithBot
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Finite sums over filters

This file records elementary consequences of a finite family being zero away from an initial
interval.  They are useful whenever a filtered finite sum is evaluated after all of its nonzero
terms have been passed.

It also gives positivity of the sum of a positive family over all indices except one, when the
index type has at least two elements.

`Finset.exists_two_mul_sum_filter_le` gives a weighted median of a finite family: the total
weight strictly above, and strictly below, a suitable level is at most half the total weight.
Its proof is adapted from B. Braams, `lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>),
`ASGT/StandIns/KernelsAndSpectralMethods/Cheeger.lean` (`exists_weighted_median`),
with AI assistance (Claude).

If a sum over `s` takes the value `hi` at the indices with `P` and the value `lo ≤ hi` at the
other indices, and at most a proportion `p` of the indices of `s` satisfy `P`, then the sum is
at most `#s * (p * hi + (1 - p) * lo)` (`Finset.sum_ite_le_card_mul_of_card_filter_le`).

If the partial sums of a family over a finite set in a linear order stay below `C₀` at the points
before a threshold `r`, then the sum up to `r` is at most `C₀` plus one term
(`Finset.sum_filter_lt_le_add`).
-/

public section

namespace Finset

/-- For a positive family on a finite type with at least two elements, the sum over all indices
other than a given one is positive. -/
theorem sum_filter_ne_pos {ι M : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [AddCommMonoid M] [Preorder M] [AddLeftStrictMono M] {a : ι → M}
    (ha : ∀ i, 0 < a i) (i : ι) : 0 < ∑ j with j ≠ i, a j := by
  obtain ⟨j, hj⟩ := exists_ne i
  suffices ∀ t : Finset ι, t.Nonempty → 0 < ∑ k ∈ t, a k from this _ ⟨j, by simpa using hj⟩
  intro t ht
  induction ht using Finset.Nonempty.cons_induction with
  | singleton k => simpa using ha k
  | cons k t hk _ ih => rw [sum_cons]; exact (ha k).trans (lt_add_of_pos_right _ ih)

/-- **A weighted median.** For nonnegative weights on a finite set, every function into a
nonempty linear order has a level such that the weight strictly above it, and the weight strictly
below it, are each at most half the total weight. The weights may all vanish. -/
theorem exists_two_mul_sum_filter_le {ι α R : Type*} [LinearOrder α] [Nonempty α]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (s : Finset ι) {w : ι → R}
    (hw : ∀ i ∈ s, 0 ≤ w i) (f : ι → α) :
    ∃ c : α, 2 * ∑ i ∈ s with c < f i, w i ≤ ∑ i ∈ s, w i ∧
      2 * ∑ i ∈ s with f i < c, w i ≤ ∑ i ∈ s, w i := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨Classical.arbitrary α, by simp, by simp⟩
  have hsplit (c : α) : (∑ i ∈ s with c < f i, w i) =
      ∑ i ∈ s, w i - ∑ i ∈ s with f i ≤ c, w i := by
    have h := sum_filter_add_sum_filter_not s (fun i ↦ f i ≤ c) w
    simp only [not_le] at h
    linarith
  -- Choose the least value whose sublevel set has at least half the total weight.
  set T := {k ∈ s | ∑ i ∈ s, w i ≤ 2 * ∑ i ∈ s with f i ≤ f k, w i}
  have hT : T.Nonempty := by
    obtain ⟨k, hks, hk⟩ := s.exists_max_image f hs
    refine ⟨k, mem_filter.2 ⟨hks, ?_⟩⟩
    rw [filter_true_of_mem fun i hi ↦ hk i hi]
    linarith [sum_nonneg hw]
  obtain ⟨k, hkT, hk⟩ := T.exists_min_image f hT
  refine ⟨f k, by rw [hsplit]; linarith [(mem_filter.1 hkT).2], ?_⟩
  rcases (s.filter fun i ↦ f i < f k).eq_empty_or_nonempty with he | hne
  · rw [he, sum_empty, mul_zero]
    exact sum_nonneg hw
  -- The largest value below `f k` has a sublevel set of less than half the total weight.
  obtain ⟨j, hj, hjmax⟩ := (s.filter fun i ↦ f i < f k).exists_max_image f hne
  have hjT : ¬ ∑ i ∈ s, w i ≤ 2 * ∑ i ∈ s with f i ≤ f j, w i := fun h ↦
    absurd (hk j (mem_filter.2 ⟨(mem_filter.1 hj).1, h⟩)) (not_le.2 (mem_filter.1 hj).2)
  have hmono : (∑ i ∈ s with f i < f k, w i) ≤ ∑ i ∈ s with f i ≤ f j, w i :=
    sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ mem_filter.2 ⟨(mem_filter.1 hi).1, hjmax i hi⟩)
      (fun i hi _ ↦ hw i (mem_filter.1 hi).1)
  linarith

/-- A two-valued sum is at most `#s` times the mixture of its two values with the weight `p` on
the larger value, if at most a proportion `p` of the indices take the larger value. -/
theorem sum_ite_le_card_mul_of_card_filter_le {ι K : Type*} [Ring K] [PartialOrder K]
    [IsOrderedRing K] (s : Finset ι) (P : ι → Prop) [DecidablePred P] {p lo hi : K}
    (hlh : lo ≤ hi) (hP : (#{i ∈ s | P i} : K) ≤ p * #s) :
    ∑ i ∈ s, (if P i then hi else lo) ≤ #s * (p * hi + (1 - p) * lo) := by
  rw [sum_ite_eq_card_nsmul_add, nsmul_eq_mul, nsmul_eq_mul]
  calc (#s : K) * lo + #{i ∈ s | P i} * (hi - lo) ≤ #s * lo + p * #s * (hi - lo) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hP (sub_nonneg.2 hlh)) _
    _ = #s * (p * hi + (1 - p) * lo) := by
      rw [← Nat.cast_comm, mul_assoc, ← mul_add, mul_sub, sub_mul, one_mul,
        add_sub_left_comm]

variable {ι α M : Type*} [DecidableEq α] [AddCommMonoid M] {a : ι → α} {e : ι → M} {p q : α}

/-- If all nonzero terms of a finite family have indices at or to the left of `p`, then its sum
over the terms indexed by `q` vanishes whenever `q ≤ p` fails, for instance when `p < q`. -/
theorem sum_filter_eq_zero_of_forall_ne_zero_le [LE α] (s : Finset ι) (hqp : ¬q ≤ p)
    (ha : ∀ i ∈ s, e i ≠ 0 → a i ≤ p) :
    ∑ i ∈ s with a i = q, e i = 0 :=
  sum_filter_eq_zero_of_ne fun i hi hei hq ↦ hqp (hq ▸ ha i hi hei)

/-- If all nonzero terms of a finite family have indices at or to the left of `p`, then a filtered
sum at or beyond `p` is bounded below by any negative `c` that also bounds the sum at `p` from
below. -/
theorem lt_sum_filter_of_lt_zero_of_forall_ne_zero_le [PartialOrder α] [LT M] (s : Finset ι)
    {c : M} (hc : c < 0) (hp : c < ∑ i ∈ s with a i = p, e i)
    (ha : ∀ i ∈ s, e i ≠ 0 → a i ≤ p) (hpq : p ≤ q) :
    c < ∑ i ∈ s with a i = q, e i := by
  obtain rfl | hpq := hpq.eq_or_lt
  · exact hp
  · rwa [sum_filter_eq_zero_of_forall_ne_zero_le s hpq.not_ge ha]

/-- **Sums stopped at a threshold.** If the partial sums `∑ s ∈ G with s < u, f s` over the points
`u` of `G` before `r` are at most `C₀`, then the sum of `f` over the points of `G` before `r` is at
most `C₀` plus a bound `C` of the terms. -/
theorem sum_filter_lt_le_add {ι M : Type*} [LinearOrder ι] [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {G : Finset ι} {f : ι → M} {C₀ C : M} (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hf : ∀ s ∈ G, f s ≤ C) {r : WithTop ι}
    (hr : ∀ u ∈ G, u < r → ∑ s ∈ G with s < u, f s ≤ C₀) :
    ∑ s ∈ G with WithTop.some s < r, f s ≤ C₀ + C := by
  rcases {s ∈ G | WithTop.some s < r}.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
    exact add_nonneg hC₀ hC
  -- split off the last point `p` before `r`
  obtain ⟨hpG, hpr⟩ := mem_filter.1 (max'_mem _ h)
  have hmax (s : ι) (hs : s ∈ G) (hsr : s < r) : s ≤ max' _ h :=
    le_max' _ s (mem_filter.2 ⟨hs, hsr⟩)
  generalize max' _ h = p at *
  have hsplit : {s ∈ G | WithTop.some s < r} = insert p {s ∈ G | s < p} := by
    ext s
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hs, hsr⟩
      exact (hmax s hs hsr).eq_or_lt.imp_right fun h ↦ ⟨hs, h⟩
    · rintro (rfl | ⟨hs, hsp⟩)
      · exact ⟨hpG, hpr⟩
      · exact ⟨hs, (WithTop.coe_lt_coe.2 hsp).trans hpr⟩
  rw [hsplit, sum_insert (by simp), add_comm]
  exact add_le_add (hr p hpG hpr) (hf p hpG)

end Finset
