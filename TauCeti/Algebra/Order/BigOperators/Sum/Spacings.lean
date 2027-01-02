/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Sub.Unbundled.Basic
public import Mathlib.Data.Finset.Max
public import TauCeti.Order.LeftStep
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel
import TauCeti.Data.Finset.Basic

/-!
# Spacings of a finite set

A finite set in a canonically ordered additive monoid determines consecutive intervals
starting at zero. Their lengths telescope to the largest element, with the empty set
giving a total length of zero.

For positive levels in a linearly ordered additive monoid with
`ExistsAddOfLE`, the widths can be chosen to recover every level by partial sums
(`Finset.exists_pos_sum_ite_le_eq`).

More generally, in a linear order with a bottom element, let `φ` be a function of two points with
`φ ⊥ ⊥ = 0`. The sum over the points `d` of a finite set `s` of the terms `φ (s.leftStep d) d`,
where `s.leftStep d` is the previous point, is the sum of `φ` over the consecutive pairs of the
increasing enumeration of `insert ⊥ s` (`Finset.sum_leftStep_eq_sum_range`).

In an additive commutative group the increments of any function between the consecutive points of a
finite set telescope in the same way. `Finset.sum_sub_leftStep` states this for the points strictly
before a time `t`, followed by `t` itself: this is the partition of `[⊥, t]` cut out by the set.
Summation by parts along this partition, for a bilinear map, is
`Finset.sum_map_sub_leftStep_sub_leftStep`.
-/

public section

namespace Finset

/-- Summing the gaps from each element of `s` to its strict predecessor, with zero as the
predecessor of the least element, gives the supremum of `s`. -/
theorem sum_tsub_sup_filter_lt {α : Type*} [AddCommMonoid α] [LinearOrder α] [OrderBot α]
    [CanonicallyOrderedAdd α] [Sub α] [OrderedSub α] (s : Finset α) :
    ∑ x ∈ s, (x - (s.filter (· < x)).sup id) = s.sup id := by
  induction s using induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hle : s.sup id ≤ a := Finset.sup_le fun x hx ↦ (ha x hx).le
    have hlt : (insert a s).filter (· < a) = s := by
      simp [filter_insert, filter_true_of_mem ha]
    rw [sum_insert (fun h ↦ (ha a h).false), hlt, sup_insert, id_eq, sup_eq_left.mpr hle]
    refine (congrArg (a - s.sup id + ·) (Eq.trans ?_ ih)).trans (tsub_add_cancel_of_le hle)
    refine sum_congr rfl fun x hx ↦ ?_
    simp [filter_insert, not_lt.mpr (ha x hx).le]

open Function in
/-- A finite set of positive levels admits positive widths whose partial sums are the levels.
Each width measures the gap from the preceding level, starting at zero. -/
theorem exists_pos_sum_ite_le_eq {R : Type*} [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] [ExistsAddOfLE R] (s : Finset R) (hs : ∀ t ∈ s, 0 < t) :
    ∃ b : R → R, (∀ t ∈ s, 0 < b t) ∧ ∀ t ∈ s, (∑ u ∈ s, if u ≤ t then b u else 0) = t := by
  classical
  induction s using induction_on_max with
  | empty => exact ⟨0, by simp⟩
  | insert a s hmax ih =>
    obtain ⟨b, hb, he⟩ := ih fun t ht ↦ hs t (mem_insert_of_mem ht)
    have hlt : ∑ u ∈ s, b u < a := by
      rcases s.eq_empty_or_nonempty with rfl | hn
      · simpa using hs a (mem_insert_self ..)
      have hm := s.max'_mem hn
      have hsum := he _ hm
      rw [sum_congr rfl (g := b) (fun u hu ↦ ite_eq_left (s.le_max' u hu))] at hsum
      exact hsum.trans_lt (hmax _ hm)
    obtain ⟨v, hv, hgap⟩ := exists_pos_add_of_lt' hlt
    have hne : ∀ t ∈ s, t ≠ a := fun t ht ↦ (hmax t ht).ne
    refine ⟨update b a v, ?_, ?_⟩
    · intro t ht
      rcases mem_insert.1 ht with rfl | ht
      · simpa using hv
      · simpa [hne t ht] using hb t ht
    intro t ht
    rw [sum_insert (fun ha ↦ hne a ha rfl)]
    rcases mem_insert.1 ht with rfl | ht
    · rw [ite_eq_left le_rfl, update_self, add_comm]
      apply Eq.trans _ hgap
      refine congrArg (· + v) (sum_congr rfl fun u hu ↦ ?_)
      simp [(hmax u hu).le, hne u hu]
    · rw [ite_eq_right (hmax t ht).not_ge, zero_add]
      exact (sum_congr rfl fun u hu ↦ by rw [update_of_ne (hne u hu)]).trans (he t ht)

/-- Let `u 0 < u 1 < ⋯ < u n` be the points of `insert ⊥ s`, and let `φ` be a function of two points
with `φ ⊥ ⊥ = 0`. The sum over `d ∈ s` of `φ` at the left step of `d` and at `d` is the sum of `φ`
over the consecutive points `u i` and `u (i + 1)`. -/
theorem sum_leftStep_eq_sum_range {ι M : Type*} [LinearOrder ι] [OrderBot ι] [AddCommMonoid M]
    (s : Finset ι) {u : ℕ → ι} {n : ℕ} (hu : StrictMonoOn u (Set.Iic n))
    (hus : u '' Set.Iic n = insert ⊥ (s : Set ι)) {φ : ι → ι → M} (hφ : φ ⊥ ⊥ = 0) :
    ∑ d ∈ s, φ (s.leftStep d) d = ∑ i ∈ range n, φ (u i) (u (i + 1)) := by
  have hu0 : u 0 = ⊥ := by
    obtain ⟨m, hm, h⟩ := hus.ge (Set.mem_insert ⊥ _)
    exact le_bot_iff.1 ((hu.monotoneOn n.zero_le hm m.zero_le).trans_eq h)
  have himg : insert ⊥ s = (range (n + 1)).image u := coe_injective <| by
    rw [coe_insert, ← hus, coe_image, Nat.range_succ_eq_Iic, coe_Iic]
  calc ∑ d ∈ s, φ (s.leftStep d) d
    _ = ∑ d ∈ insert ⊥ s, φ (s.leftStep d) d :=
      (sum_insert_of_eq_zero_if_notMem fun _ ↦ by rw [leftStep_bot, hφ]).symm
    _ = ∑ i ∈ range (n + 1), φ (s.leftStep (u i)) (u i) := by
      rw [himg, sum_image (by rw [Nat.range_succ_eq_Iic, coe_Iic]; exact hu.injOn)]
    _ = ∑ i ∈ range n, φ (u i) (u (i + 1)) := by
      rw [sum_range_succ', hu0, leftStep_bot, hφ, add_zero]
      exact sum_congr rfl fun i hi ↦ by rw [s.leftStep_eq_of_strictMonoOn hu hus (mem_range.1 hi)]

/-- **Telescoping along a finite set stopped at `t`.** The increments of `f` between each point of
`s` strictly below `t` and its strict predecessor in `insert ⊥ s`, together with the last increment
up to `t`, add up to `f t - f ⊥`. -/
theorem sum_sub_leftStep {ι M : Type*} [LinearOrder ι] [OrderBot ι] [AddCommGroup M]
    (s : Finset ι) (f : ι → M) (t : ι) :
    ∑ d ∈ insert t (s.filter (· < t)), (f d - f (s.leftStep d)) = f t - f ⊥ := by
  induction h : (s.filter (· < t)).card using Nat.strong_induction_on generalizing t with
  | _ n ih =>
  rw [sum_insert (by simp)]
  rcases (s.filter (· < t)).eq_empty_or_nonempty with he | hne
  · simp [he, leftStep_def]
  -- The left step `p` at `t` is the largest point of `s` before `t`; split off the last interval.
  obtain ⟨p, hp, hpt⟩ := exists_mem_eq_sup _ hne id
  rw [← leftStep_def, id_eq] at hpt
  obtain ⟨hps, hplt⟩ := mem_filter.1 hp
  have hfilter : s.filter (· < t) = insert p (s.filter (· < p)) :=
    filter_lt_eq_insert_of_forall_lt (α := ιᵒᵈ) (S := s) (s := t) (c := p) (t₂ := p) hps hplt
      (fun x hx hxt ↦ hpt ▸ le_leftStep hx hxt) hplt.le fun _ _ h ↦ h
  have hcard : (s.filter (· < p)).card < n := by
    rw [← h, hfilter, card_insert_of_notMem (by simp)]
    exact Nat.lt_succ_self _
  rw [hfilter, ih _ hcard p rfl, hpt, sub_add_sub_cancel]

/-- **Summation by parts along a finite set stopped at `t`.** For a bilinear map `C`, the sum of the
values of `C` at the increments of `u` and `x` along the partition of `[⊥, t]` cut out by `s` is the
increment of `C (u ·) (x ·)` minus the sums of the values of `C` at the left value of one function
and the increment of the other one. -/
theorem sum_map_sub_leftStep_sub_leftStep {ι R M N P : Type*} [LinearOrder ι] [OrderBot ι]
    [CommSemiring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N]
    [Module R P] (s : Finset ι) (C : M →ₗ[R] N →ₗ[R] P) (u : ι → M) (x : ι → N) (t : ι) :
    ∑ d ∈ insert t (s.filter (· < t)), C (u d - u (s.leftStep d)) (x d - x (s.leftStep d)) =
      C (u t) (x t) - C (u ⊥) (x ⊥) -
        ∑ d ∈ insert t (s.filter (· < t)), C (u (s.leftStep d)) (x d - x (s.leftStep d)) -
        ∑ d ∈ insert t (s.filter (· < t)), C (u d - u (s.leftStep d)) (x (s.leftStep d)) := by
  rw [← s.sum_sub_leftStep (fun r ↦ C (u r) (x r)) t, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ ↦ ?_
  simp only [map_sub, LinearMap.sub_apply]
  abel

end Finset
