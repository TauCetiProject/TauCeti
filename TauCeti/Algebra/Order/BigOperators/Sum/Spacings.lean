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
import TauCeti.Data.Finset.Sort

/-!
# Spacings of a finite set

A finite set in a canonically ordered additive monoid determines consecutive intervals
starting at zero. Their lengths telescope to the largest element, with the empty set
giving a total length of zero.

More generally, in a linear order with a bottom element, let `φ` be a function of two points with
`φ ⊥ ⊥ = 0`. The sum over the points `d` of a finite set `s` of the terms `φ (s.leftStep d) d`,
where `s.leftStep d` is the previous point, is the sum of `φ` over the consecutive pairs of the
increasing enumeration of `insert ⊥ s` (`Finset.sum_leftStep_eq_sum_range`). The same holds for
the partition of `[⊥, t]` cut out by `s`, whose points are those of `s` strictly before `t`,
followed by `t` itself (`Finset.sum_insert_filter_leftStep_eq_sum_range`).

If `φ` vanishes on the whole diagonal, the enumeration may repeat points
(`Finset.sum_leftStep_eq_sum_range_of_monotoneOn`). In particular, stopping at `r ≤ t` a grid of the
partition of `[⊥, t]` gives the sum along the partition of `[⊥, r]`
(`Finset.sum_insert_filter_leftStep_eq_sum_range_min`).

In an additive commutative group the increments of any function between the consecutive points of a
finite set telescope in the same way. `Finset.sum_sub_leftStep` states this for the points strictly
before a time `t`, followed by `t` itself: this is the partition of `[⊥, t]` cut out by the set.
Summation by parts along this partition, for a bilinear map, is
`Finset.sum_map_sub_leftStep_sub_leftStep`. `Finset.exists_strictMonoOn_sum_leftStep_eq_sum_range`
enumerates the partition as a strictly increasing grid from `⊥` to `t`.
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
      refine sum_congr rfl fun i hi ↦ ?_
      have hin := mem_range.1 hi
      rw [s.leftStep_eq_of_monotoneOn hu.monotoneOn hus hin (hu hin.le hin i.lt_succ_self)]

/-- **Sums along a finite set stopped at `t`.** Let `u 0 < u 1 < ⋯ < u n` be the points of `⊥`, of
`s` strictly below `t`, and `t`, and let `φ` be a function of two points with `φ ⊥ ⊥ = 0`. The
sum of `φ` at the left step along `s` of `d` and at `d`, over the points `d` of the partition of
`[⊥, t]` cut out by `s`, is the sum of `φ` over the consecutive points `u i` and `u (i + 1)`. -/
theorem sum_insert_filter_leftStep_eq_sum_range {ι M : Type*} [LinearOrder ι] [OrderBot ι]
    [AddCommMonoid M] (s : Finset ι) (t : ι) {u : ℕ → ι} {n : ℕ} (hu : StrictMonoOn u (Set.Iic n))
    (hus : u '' Set.Iic n = insert ⊥ ((insert t (s.filter (· < t)) : Finset ι) : Set ι))
    {φ : ι → ι → M} (hφ : φ ⊥ ⊥ = 0) :
    ∑ d ∈ insert t (s.filter (· < t)), φ (s.leftStep d) d =
      ∑ i ∈ range n, φ (u i) (u (i + 1)) := by
  refine (sum_congr rfl fun d hd ↦ ?_).trans
    ((insert t (s.filter (· < t))).sum_leftStep_eq_sum_range hu hus hφ)
  rw [s.leftStep_insert_filter_lt]
  obtain rfl | h := mem_insert.1 hd
  exacts [le_rfl, (mem_filter.1 h).2.le]

/-- Let `u 0 ≤ u 1 ≤ ⋯ ≤ u n` run through the points of `insert ⊥ s`, possibly with repetitions, and
let `φ` be a function of two points vanishing on the diagonal. The sum over `d ∈ s` of `φ` at the
left step of `d` and at `d` is the sum of `φ` over the consecutive points `u i` and `u (i + 1)`. -/
theorem sum_leftStep_eq_sum_range_of_monotoneOn {ι M : Type*} [LinearOrder ι] [OrderBot ι]
    [AddCommMonoid M] (s : Finset ι) {u : ℕ → ι} {n : ℕ} (hu : MonotoneOn u (Set.Iic n))
    (hus : u '' Set.Iic n = insert ⊥ (s : Set ι)) {φ : ι → ι → M} (hφ : ∀ a, φ a a = 0) :
    ∑ d ∈ s, φ (s.leftStep d) d = ∑ i ∈ range n, φ (u i) (u (i + 1)) := by
  have hu0 : u 0 = ⊥ := by
    obtain ⟨m, hm, h⟩ := hus.ge (Set.mem_insert ⊥ _)
    exact le_bot_iff.1 ((hu n.zero_le hm m.zero_le).trans_eq h)
  -- Only the strict steps of `u` and the points of `s` other than `⊥` contribute.
  rw [← sum_erase s (a := ⊥) (by rw [leftStep_bot, hφ]),
    ← sum_filter_of_ne (s := range n) (p := fun i ↦ u i < u (i + 1)) fun i hi h ↦
      (hu (mem_range.1 hi).le (mem_range.1 hi) i.le_succ).lt_of_ne fun he ↦ h (he ▸ hφ _)]
  refine (sum_bij (fun i _ ↦ u (i + 1)) (fun i hi ↦ ?_) (fun i hi j hj h ↦ ?_)
    (fun d hd ↦ ?_) fun i hi ↦ ?_).symm
  · obtain ⟨hin, hlt⟩ := mem_filter.1 hi
    refine mem_erase.2 ⟨(bot_le.trans_lt hlt).ne', ?_⟩
    exact (hus.le (Set.mem_image_of_mem u (mem_range.1 hin))).resolve_left
      (bot_le.trans_lt hlt).ne'
  · obtain ⟨hin, hilt⟩ := mem_filter.1 hi
    obtain ⟨hjn, hjlt⟩ := mem_filter.1 hj
    rw [mem_range] at hin hjn
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd ((hu hin hjn.le hij).trans_lt hjlt) h.not_lt
    · exact hij
    · exact absurd ((hu hjn hin.le hij).trans_lt hilt) h.not_gt
  · classical
    obtain ⟨hd0, hds⟩ := mem_erase.1 hd
    have hex : ∃ m, m ≤ n ∧ u m = d := hus.ge (Set.mem_insert_of_mem ⊥ (mem_coe.2 hds))
    obtain ⟨hmn, hmd⟩ := Nat.find_spec hex
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) fun h ↦
      hd0 (hmd ▸ h ▸ hu0)
    rw [hi] at hmn hmd
    have hin : i ≤ n := i.le_succ.trans hmn
    refine ⟨i, mem_filter.2 ⟨mem_range.2 hmn, ?_⟩, hmd⟩
    exact (hu hin hmn i.le_succ).lt_of_ne fun he ↦
      Nat.find_min hex (hi ▸ i.lt_succ_self) ⟨hin, he.trans hmd⟩
  · obtain ⟨hin, hlt⟩ := mem_filter.1 hi
    rw [s.leftStep_eq_of_monotoneOn hu hus (mem_range.1 hin) hlt]

/-- **Stopping a grid.** Let `u 0 ≤ u 1 ≤ ⋯ ≤ u n` run through `⊥`, the points of `s` strictly
below `t`, and `t`, let `r ≤ t`, and let `φ` be a function of two points vanishing on the diagonal.
The sum of `φ` along the partition of `[⊥, r]` cut out by `s` is the sum of `φ` over the consecutive
points `min (u i) r` and `min (u (i + 1)) r` of the grid stopped at `r`. -/
theorem sum_insert_filter_leftStep_eq_sum_range_min {ι M : Type*} [LinearOrder ι] [OrderBot ι]
    [AddCommMonoid M] (s : Finset ι) {r t : ι} (hrt : r ≤ t) {u : ℕ → ι} {n : ℕ}
    (hu : MonotoneOn u (Set.Iic n))
    (hus : u '' Set.Iic n = insert ⊥ ((insert t (s.filter (· < t)) : Finset ι) : Set ι))
    {φ : ι → ι → M} (hφ : ∀ a, φ a a = 0) :
    ∑ d ∈ insert r (s.filter (· < r)), φ (s.leftStep d) d =
      ∑ i ∈ range n, φ (min (u i) r) (min (u (i + 1)) r) := by
  have hstop : (insert t (s.filter (· < t))).image (min · r) = insert r (s.filter (· < r)) := by
    ext d
    simp only [mem_image, mem_insert, mem_filter]
    grind
  have himg : (fun i ↦ min (u i) r) '' Set.Iic n =
      insert ⊥ ((insert r (s.filter (· < r)) : Finset ι) : Set ι) := by
    rw [← Set.image_image (min · r), hus, Set.image_insert_eq, ← coe_image, hstop,
      min_eq_left bot_le]
  refine (sum_congr rfl fun d hd ↦ ?_).trans
    ((insert r (s.filter (· < r))).sum_leftStep_eq_sum_range_of_monotoneOn
      (hu.min monotoneOn_const) himg hφ)
  rw [s.leftStep_insert_filter_lt]
  obtain rfl | h := mem_insert.1 hd
  exacts [le_rfl, (mem_filter.1 h).2.le]

/-- **The partition of `[⊥, t]` cut out by a finite set, as a grid.** There are points
`u 0 < u 1 < ⋯ < u n` with `u 0 = ⊥` and `u n = t` such that, for every function `φ` of two points
with `φ ⊥ ⊥ = 0`, the sum of `φ (s.leftStep d) d` over the points `d` of `s` strictly before `t` and
`d = t` is the sum of `φ` over the consecutive points `u i` and `u (i + 1)`. -/
theorem exists_strictMonoOn_sum_leftStep_eq_sum_range {ι M : Type*} [LinearOrder ι] [OrderBot ι]
    [AddCommMonoid M] (s : Finset ι) (t : ι) :
    ∃ (n : ℕ) (u : ℕ → ι), StrictMonoOn u (Set.Iic n) ∧ u 0 = ⊥ ∧ u n = t ∧
      ∀ φ : ι → ι → M, φ ⊥ ⊥ = 0 →
        ∑ d ∈ insert t (s.filter (· < t)), φ (s.leftStep d) d =
          ∑ i ∈ range n, φ (u i) (u (i + 1)) := by
  set D := insert t (s.filter (· < t))
  have hDt : ∀ d ∈ insert ⊥ D, d ≤ t := by grind
  obtain ⟨u, -, hu, -, himg, h0, hn⟩ :=
    (insert ⊥ D).exists_strictMonoOn_Iic_surj (insert_nonempty ⊥ D)
  refine ⟨_, u, hu, h0.trans (le_bot_iff.1 (min'_le _ _ (mem_insert_self _ _))),
    hn.trans (le_antisymm (max'_le _ _ _ hDt) (le_max' _ _ (by grind))), fun φ hφ ↦ ?_⟩
  rw [← D.sum_leftStep_eq_sum_range hu (himg.trans (coe_insert _ _)) hφ]
  refine sum_congr rfl fun d hd ↦ ?_
  -- At the points of the partition, the left steps of `s` and of the partition agree.
  have hdt : d ≤ t := hDt d (mem_insert_of_mem hd)
  refine congrArg (φ · d) (eq_of_forall_ge_iff fun c ↦ ?_)
  simp only [leftStep_le_iff]
  grind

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
