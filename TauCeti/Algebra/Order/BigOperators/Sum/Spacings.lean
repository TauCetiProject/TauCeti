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

More generally, in a linear order with a bottom element, let `φ` be a function of two points with
`φ ⊥ ⊥ = 0`. The sum over the points `d` of a finite set `s` of the terms `φ (s.leftStep d) d`,
where `s.leftStep d` is the previous point, is the sum of `φ` over the consecutive pairs of the
increasing enumeration of `insert ⊥ s` (`Finset.sum_leftStep_eq_sum_range`).

In an additive commutative group the increments of any function between the consecutive points of a
finite set telescope in the same way. `Finset.sum_sub_leftStep` states this for the points strictly
before a time `t`, followed by `t` itself: this is the partition of `[⊥, t]` cut out by the set.
Summation by parts along this partition, for a bilinear map, is
`Finset.sum_map_sub_leftStep_sub_leftStep`.

The sums of a function `φ` of two points, vanishing on the diagonal, along these partitions of
`[⊥, t]` are studied as functions of `t`: they can be computed by adding the points of the finite
set one at a time (`Finset.sum_insert_leftStep_insert_of_forall_lt`), between two consecutive points
only the last term varies (`Finset.sum_insert_leftStep_of_leftStep_le`), and stopping the function
`φ` at a point `u` stops the sum at `u` (`Finset.sum_insert_leftStep_min`).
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

section Diagonal

variable {ι M : Type*} [LinearOrder ι] [OrderBot ι] [AddCommMonoid M] {φ : ι → ι → M}

/-- **Adding a largest point.** Let `m` be larger than all the points of `s`, and let `φ` vanish on
the diagonal. The sum of `φ` along the partition of `[⊥, t]` cut out by `insert m s` is the sum
along the partition of `[⊥, min t m]` cut out by `s`, plus the value of `φ` at `min t m` and `t`. -/
theorem sum_insert_leftStep_insert_of_forall_lt {s : Finset ι} {m : ι} (hs : ∀ d ∈ s, d < m)
    (hφ : ∀ a, φ a a = 0) (t : ι) :
    ∑ d ∈ insert t ((insert m s).filter (· < t)), φ ((insert m s).leftStep d) d =
      ∑ d ∈ insert (min t m) (s.filter (· < min t m)), φ (s.leftStep d) d + φ (min t m) t := by
  rcases le_or_gt t m with h | h
  · rw [min_eq_left h, hφ, add_zero, filter_insert, ite_eq_right h.not_gt]
    refine sum_congr rfl fun d hd ↦ ?_
    rw [leftStep_insert_of_le]
    grind
  · have hst : (insert m s).filter (· < t) = insert m s := filter_true_of_mem (by grind)
    rw [min_eq_right h.le, filter_true_of_mem hs, hst, sum_insert (by grind),
      leftStep_insert_of_forall_lt hs h, add_comm]
    congr 1
    refine sum_congr rfl fun d hd ↦ ?_
    rw [leftStep_insert_of_le]
    grind

/-- **The sum between two consecutive points.** If `r` lies between the left step of `s` at `t` and
`t`, then the sums of `φ` along the partitions of `[⊥, r]` and `[⊥, t]` cut out by `s` differ only
in their last terms, for `φ` vanishing on the diagonal. -/
theorem sum_insert_leftStep_of_leftStep_le {s : Finset ι} {r t : ι} (hr : s.leftStep t ≤ r)
    (hrt : r ≤ t) (hφ : ∀ a, φ a a = 0) :
    ∑ d ∈ insert r (s.filter (· < r)), φ (s.leftStep d) d =
      ∑ d ∈ s.filter (· < t), φ (s.leftStep d) d + φ (s.leftStep t) r := by
  rcases hr.eq_or_lt with rfl | hr'
  · -- At the left step itself, which is a point of `s` or `⊥`, the last term vanishes.
    rw [hφ, add_zero]
    have hsub : s.filter (· < t) ⊆ insert (s.leftStep t) (s.filter (· < s.leftStep t)) := by
      intro d hd
      have := le_leftStep (mem_filter.1 hd).1 (mem_filter.1 hd).2
      grind
    refine (sum_subset hsub fun d hd hd' ↦ ?_).symm
    have hd : d = s.leftStep t := by grind
    rcases mem_insert.1 (s.leftStep_mem_insert_bot t) with h | h
    · rw [hd, h, leftStep_bot, hφ]
    · have : s.leftStep t = t := hrt.antisymm (not_lt.1 fun h' ↦ hd' (by grind))
      rcases eq_or_ne t ⊥ with rfl | ht
      · rw [hd, leftStep_bot, leftStep_bot, hφ]
      · exact absurd this (leftStep_lt ht).ne
  · have hfilter : s.filter (· < r) = s.filter (· < t) := filter_congr fun d hd ↦
      ⟨fun h ↦ h.trans_le hrt, fun h ↦ (le_leftStep hd h).trans_lt hr'⟩
    rw [sum_insert (by simp), add_comm, leftStep_def s r, leftStep_def s t, hfilter]

/-- **Stopping a sum along a finite set.** If `φ` vanishes on the diagonal, then the sum of
`φ (min · u) (min · u)` along the partition of `[⊥, t]` cut out by `s` is the sum of `φ` along the
partition of `[⊥, min t u]`. The point `u` need not belong to `s`. -/
theorem sum_insert_leftStep_min (s : Finset ι) (hφ : ∀ a, φ a a = 0) (u t : ι) :
    ∑ d ∈ insert t (s.filter (· < t)), φ (min (s.leftStep d) u) (min d u) =
      ∑ d ∈ insert (min t u) (s.filter (· < min t u)), φ (s.leftStep d) d := by
  induction s using induction_on_max generalizing t with
  | empty => simp
  | insert m s hs ih =>
    rw [sum_insert_leftStep_insert_of_forall_lt (φ := fun a b ↦ φ (min a u) (min b u)) hs
        (fun _ ↦ hφ _), sum_insert_leftStep_insert_of_forall_lt hs hφ, ih, min_right_comm t m u]

end Diagonal

end Finset
