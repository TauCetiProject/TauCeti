/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Finset.Max
import Mathlib.Order.SuccPred.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Integer intervals: translation boundaries and absolute-value balls

The symmetric interval `[-n, n]` has `2 n + 1` elements (`Int.card_Icc_neg_natCast_natCast`), so
there are `2 n + 1` integers of absolute value at most `n` (`Int.natCard_abs_le`), every finite
set `s` of integers lies in `[-n, n]` for `n = s.sup Int.natAbs`
(`Finset.subset_Icc_neg_sup_natAbs`), and every member `k` of `[c - n, c + n]` satisfies
`|k| ≤ |c| + n` (`Int.natAbs_le_of_mem_Icc_sub_add`).
Likewise the window `[k - L, k + L)` has `2 L` elements (`Int.card_Ico_sub_add`), each at distance
at most `L` from `k` (`Int.abs_sub_le_of_mem_Ico`).
For `0 < n`, the `k < d` with `a < b + k n` form the interval `[((a - b) / n + 1).toNat, d)`
(`Int.filter_range_lt_add_mul_eq_Ico`), so twice their number is
`2 #{k < d | a < b + k n} = d - |(a - b) / n + 1| + |(a - b - d n) / n + 1|`
(`Int.two_mul_card_filter_range_lt_add_mul`).
Enlarging a centered step-`2` block of center `c` from length `n ≥ 0` to `n + 1` increases its
clamped upper-tail count `max 0 (min n ⌊(c + n - x) / 2⌋)` by an amount bounded between the
indicators `x < L` and `x < U` whenever `[c - n, c + n] ⊆ [L, U]`
(`Int.max_min_add_one_sub_max_min_mem_Icc`).
A property holding at `a` and at every `j ∈ (a, n]` also holds at each predecessor `j - 1`
(`TauCeti.forall_mem_Ioc_sub_one`).
For `0 < n`, reduction modulo `n` lands in `[0, n)` (`Int.mapsTo_emod_Ico`). For `k ≤ n` and a
predicate `P`, some `m ∈ [k, n]` is the first index from `k` on at which `P` fails, or `n` if `P`
holds on all of `[k, n)` (`Int.exists_forall_Ico_and_not`). For `0 < d`, the
indices `k : ℕ` of the terms `x - k d` of a descending progression that lie in a set bounded below
have a greatest element whenever there is one (`Int.isGreatest_sSup_sub_mul_mem`), and the term
with that greatest index is the least element of the set in its residue class modulo `d`
(`Int.isLeast_sub_sSup_mul_mem`). Every integer `r ≥ m` is `n + m` for some `n : ℕ`
(`Int.natCast_add_surjective`).
Translating a finite integer interval by `k` changes at most `2 * k.natAbs` of its elements.
This bound is independent of the endpoints, including when the interval is empty. It gives
vanishing relative boundary for intervals whose lengths tend to infinity.

A function invariant under adjacent integer steps on an interval is constant there
(`TauCeti.eq_of_forall_eq_add_one`). With zero extension from the intersection of two intervals,
`TauCeti.eq_ite_of_forall_eq_add_one` also describes when this constant must vanish.

`Finset.cast_card_le_of_forall_sub_le` bounds the cardinality of a finite integer set by one
plus an upper bound on its diameter, including when that bound is measured in an ordered
additive group with an integer cast. If distinct elements are moreover at least `A > 0` apart,
`Finset.cast_card_le_div_add_one_of_le_sub` divides the diameter bound by `A`.

For an integer `c` and a natural number `N`, the reflection `a ↦ c - a` carries the integer
interval `[c - N, c]` onto `{0, …, N}`. `Finset.filterIccSubEquivFilterRange` is this bijection,
restricted to the integers satisfying a predicate `p` on one side and to the natural numbers `j`
with `p (c - j)` on the other. With `p` a residue condition, it reindexes a sum over the degrees
`c - j` of a graded object concentrated in the degrees `0, …, N` by those degrees `j`. Without a
predicate, `Finset.sum_Icc_sub_eq_sum_range` reindexes a sum over `[c - N, c]` along `j ↦ c - j`.
`Int.finSuccEquivIccSub` identifies `Fin (N + 1)` with `[c - N, c]` by the same reflection,
with forward and inverse evaluation lemmas.

For a cutoff `Y` in an ordered ring with a floor, the integers `c` with `|c| < Y` form the
interval `(-⌈Y⌉, ⌈Y⌉)` (`TauCeti.setOf_abs_intCast_lt_eq_Ioo`, with the membership form
`TauCeti.mem_Ioo_neg_ceil_ceil_iff`). They are therefore finitely many,
and at most `3 Y` of them once `Y ≥ 1`. This is the one-coefficient count behind boxes of integer
polynomials with real coefficient bounds.

The only integer in the half-open interval `(q - 1, q]` of an ordered ring is `q`
(`TauCeti.intCast_mem_Ioc_sub_one_iff`), the only natural number in `(q, q + 1]` is `q + 1`
(`TauCeti.natCast_mem_Ioc_intCast_iff`), and the cut values `q ↦ q - c` are monotone
(`TauCeti.monotone_intCast_sub`).

## Attribution

`Int.max_min_add_one_sub_max_min_mem_Icc` is adapted from
`New.Data.max_min_succ_sub_max_min_mem_Icc` in `src/New/UpperBound/Objects/Parameters.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Finset
open scoped symmDiff

namespace Int

/-- An unordered pair of consecutive integers determines its lower endpoint. -/
theorem finset_pair_add_one_injective :
    Function.Injective fun i : ℤ ↦ ({i, i + 1} : Finset ℤ) := by
  intro i j h
  have h' := Set.pair_eq_pair_iff.1 (by simpa using congrArg (SetLike.coe (B := ℤ)) h)
  omega

/-- Translating a finite integer interval by `k` changes at most `2 * |k|` elements. -/
theorem card_image_add_left_Icc_symmDiff_le (k a b : ℤ) :
    #(((Icc a b).image (k + ·)) ∆ Icc a b) ≤ 2 * k.natAbs := by
  have hcard : #((Icc a b).image (k + ·)) = #(Icc a b) :=
    card_image_of_injective _ (add_right_injective k)
  have hdiff : #((Icc a b).image (k + ·) \ Icc a b) =
      #(Icc a b \ (Icc a b).image (k + ·)) := card_sdiff_comm hcard
  have hbound : #(Icc a b \ (Icc a b).image (k + ·)) ≤ k.natAbs := by
    rcases le_total 0 k with hk | hk
    · have hsub : Icc a b \ (Icc a b).image (k + ·) ⊆ Ico a (a + k) := by
        intro x hx
        rw [Finset.image_add_left_Icc a b k] at hx
        simp only [mem_sdiff, mem_Icc, mem_Ico] at hx ⊢
        omega
      have := card_le_card hsub
      rw [card_Ico] at this
      omega
    · have hsub : Icc a b \ (Icc a b).image (k + ·) ⊆ Ioc (b + k) b := by
        intro x hx
        rw [Finset.image_add_left_Icc a b k] at hx
        simp only [mem_sdiff, mem_Icc, mem_Ioc] at hx ⊢
        omega
      have := card_le_card hsub
      rw [card_Ioc] at this
      omega
  rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff, hdiff]
  omega

/-- The symmetric interval `[-n, n]` of integers has `2 n + 1` elements. -/
theorem card_Icc_neg_natCast_natCast (n : ℕ) : #(Icc (-(n : ℤ)) n) = 2 * n + 1 := by
  rw [card_Icc]
  omega

/-- There are `2 n + 1` integers of absolute value at most `n`. -/
theorem natCard_abs_le (n : ℕ) : Nat.card {a : ℤ // |a| ≤ n} = 2 * n + 1 := by
  rw [← card_Icc_neg_natCast_natCast, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ by rw [abs_le, Finset.mem_Icc])

/-- A member `k` of `Finset.Icc (c - n) (c + n)` satisfies `(k.natAbs : ℤ) ≤ |c| + n`. -/
theorem natAbs_le_of_mem_Icc_sub_add {n : ℕ} {c k : ℤ}
    (hk : k ∈ Finset.Icc (c - n) (c + n)) : (k.natAbs : ℤ) ≤ |c| + n := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.1 hk
  have h₁ := neg_abs_le c
  have h₂ := le_abs_self c
  omega

/-- The window `[k - L, k + L)` of integers has `2 L` elements. -/
theorem card_Ico_sub_add (k : ℤ) (L : ℕ) : #(Ico (k - L) (k + L)) = 2 * L := by
  rw [card_Ico]
  omega

/-- A member `j` of `Finset.Ico (k - L) (k + L)` satisfies `|j - k| ≤ L`. -/
theorem abs_sub_le_of_mem_Ico {L : ℕ} {k j : ℤ} (hj : j ∈ Ico (k - L) (k + L)) :
    |j - k| ≤ L := by
  rw [mem_Ico] at hj
  rw [abs_sub_le_iff]
  omega

/-- For `0 < n`, the `k < d` with `a < b + k n` form the interval
`[((a - b) / n + 1).toNat, d)`. -/
theorem filter_range_lt_add_mul_eq_Ico {n : ℤ} (hn : 0 < n) (d : ℕ) (a b : ℤ) :
    ((range d).filter fun k : ℕ => a < b + k * n) = Ico ((a - b) / n + 1).toNat d := by
  ext k
  simp only [mem_filter, mem_range, mem_Ico]
  rw [← sub_lt_iff_lt_add', ← Int.ediv_lt_iff_lt_mul hn]
  omega

/-- For `0 < n`, the `k < d` with `a < b + k n` are those with `(a - b) / n < k`, and twice their
number is `d - |(a - b) / n + 1| + |(a - b - d n) / n + 1|`. -/
theorem two_mul_card_filter_range_lt_add_mul {n : ℤ} (hn : 0 < n) (d : ℕ) (a b : ℤ) :
    2 * (#((range d).filter fun k : ℕ => a < b + k * n) : ℤ) =
      d - |(a - b) / n + 1| + |(a - b - d * n) / n + 1| := by
  have hsub : (a - b - d * n) / n = (a - b) / n - d := by
    rw [sub_eq_add_neg _ ((d : ℤ) * n), ← neg_mul, Int.add_mul_ediv_right _ _ hn.ne',
      ← sub_eq_add_neg]
  rw [filter_range_lt_add_mul_eq_Ico hn, Nat.card_Ico, hsub]
  rcases abs_cases ((a - b) / n + 1) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases abs_cases ((a - b) / n - d + 1) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    omega

/-- Enlarging a centered step-`2` block of center `c` from length `n` to `n + 1` increases its
clamped upper-tail count `max 0 (min n ⌊(c + n - x) / 2⌋)` by an amount bounded between the
indicators `x < L` and `x < U`, whenever `[c - n, c + n] ⊆ [L, U]`. -/
theorem max_min_add_one_sub_max_min_mem_Icc {x c n L U : ℤ} (hn : 0 ≤ n)
    (hL : L ≤ c - n) (hU : c + n ≤ U) :
    max 0 (min (n + 1) ((c + n + 1 - x) / 2)) - max 0 (min n ((c + n - x) / 2)) ∈
      Set.Icc (if x < L then (1 : ℤ) else 0) (if x < U then (1 : ℤ) else 0) := by
  grind

/-- For a positive modulus `n`, reduction modulo `n` maps every set of integers into the interval
`[0, n)` of canonical representatives. -/
theorem mapsTo_emod_Ico {n : ℤ} (hn : 0 < n) (s : Set ℤ) : Set.MapsTo (· % n) s (Set.Ico 0 n) :=
  fun b _ => ⟨emod_nonneg b hn.ne', emod_lt_of_pos b hn⟩

/-- For `0 < d` and a set `A` of integers bounded below, if some term `x - k d` with `k : ℕ` lies
in `A`, then the supremum of these `k` is the greatest of them. -/
theorem isGreatest_sSup_sub_mul_mem {A : Set ℤ} {d x : ℤ} (hd : 0 < d) (hbdd : BddBelow A)
    (hne : {k : ℕ | x - k * d ∈ A}.Nonempty) :
    IsGreatest {k : ℕ | x - k * d ∈ A} (sSup {k : ℕ | x - k * d ∈ A}) := by
  obtain ⟨L, hL⟩ := hbdd
  have hbdd' : BddAbove {k : ℕ | x - k * d ∈ A} := by
    refine ⟨(x - L).toNat, fun k hk => ?_⟩
    have h1 := hL hk
    have h2 : (k : ℤ) ≤ k * d := le_mul_of_one_le_right (by positivity) hd
    omega
  exact ⟨Nat.sSup_mem hne hbdd', fun _ hk => le_csSup hbdd' hk⟩

/-- For `0 < d` and a set `A` of integers bounded below, if some term `x - k d` with `k : ℕ` lies
in `A`, then the term with the greatest such `k` is the least element of `A` in its residue class
modulo `d`. -/
theorem isLeast_sub_sSup_mul_mem {A : Set ℤ} {d x : ℤ} (hd : 0 < d) (hbdd : BddBelow A)
    (hne : {k : ℕ | x - k * d ∈ A}.Nonempty) :
    IsLeast {y ∈ A | y ≡ x - sSup {k : ℕ | x - k * d ∈ A} * d [ZMOD d]}
      (x - sSup {k : ℕ | x - k * d ∈ A} * d) := by
  obtain ⟨hk, hmax⟩ := isGreatest_sSup_sub_mul_mem hd hbdd hne
  set k := sSup {k : ℕ | x - k * d ∈ A}
  refine ⟨⟨hk, ModEq.rfl⟩, fun y ⟨hy, hmod⟩ => ?_⟩
  -- An element of `A` below `x - k d` in its class would be `x - (k + j) d` with `0 < j`.
  by_contra! hlt
  obtain ⟨j, hj⟩ := modEq_iff_dvd.mp hmod
  have hj0 : 0 < j := pos_of_mul_pos_right (hj ▸ sub_pos.mpr hlt) hd.le
  have hy' : x - ((k + j.toNat : ℕ) : ℤ) * d = y := by
    push_cast
    rw [toNat_of_nonneg hj0.le]
    linear_combination hj
  have hjk : k + j.toNat ∈ {k : ℕ | x - k * d ∈ A} := by
    simpa only [Set.mem_ofPred_eq, hy'] using hy
  have := hmax hjk
  omega

/-- Some `m ∈ [k, n]` is the first index from `k` on at which `P` fails, or `n` if `P` holds on
all of `[k, n)`. -/
theorem exists_forall_Ico_and_not (P : ℤ → Prop) {k n : ℤ} (hkn : k ≤ n) :
    ∃ m ∈ Icc k n, (∀ i ∈ Ico k m, P i) ∧ (m < n → ¬ P m) := by
  induction hkn using Succ.rec with
  | rfl => exact ⟨k, by simp, by simp, by simp⟩
  | succ n hkn ih =>
    obtain ⟨m, hm, hPm, hmn⟩ := ih
    rw [mem_Icc] at hm
    rw [Order.succ_eq_add_one]
    by_cases hlt : m < n
    · exact ⟨m, mem_Icc.2 ⟨hm.1, by omega⟩, hPm, fun _ ↦ hmn hlt⟩
    obtain rfl : m = n := by omega
    by_cases hP : P m
    · refine ⟨m + 1, mem_Icc.2 ⟨by omega, le_rfl⟩, fun i hi ↦ ?_, by omega⟩
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 (mem_Ico.1 hi).2) with h | rfl
      · exact hPm i (mem_Ico.2 ⟨(mem_Ico.1 hi).1, h⟩)
      · exact hP
    · exact ⟨m, mem_Icc.2 ⟨hm.1, by omega⟩, hPm, fun _ ↦ hP⟩

/-- Every integer `r ≥ m` is `n + m` for some `n : ℕ`: the map `n ↦ n + m` from `ℕ` to the
integers at least `m` is surjective. -/
theorem natCast_add_surjective (m : ℤ) :
    Function.Surjective fun n : ℕ ↦ (⟨n + m, by lia⟩ : {r : ℤ // m ≤ r}) :=
  fun r ↦ ⟨(r.val - m).toNat, Subtype.ext (by have := r.property; lia)⟩

end Int

/-- A finite set of integers whose pairwise differences are at most `d` has at most `d + 1`
elements. -/
theorem Finset.cast_card_le_of_forall_sub_le {R : Type*} [AddCommGroupWithOne R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] (s : Finset ℤ) {d : R} (hd : -1 ≤ d)
    (h : ∀ m ∈ s, ∀ n ∈ s, m ≤ n → (n : R) - m ≤ d) : (#s : R) ≤ d + 1 := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simpa using add_le_add_left hd 1
  have hlo := s.isLeast_min' hs
  have hhi := s.isGreatest_max' hs
  have hcard := card_le_card (t := Icc (s.min' hs) (s.max' hs))
    (fun n hn ↦ mem_Icc.mpr ⟨hlo.2 hn, hhi.2 hn⟩)
  have hendpoints : s.min' hs ≤ s.max' hs + 1 := by
    have := hlo.2 hhi.1
    omega
  have hcast : (#s : ℤ) ≤ (#(Icc (s.min' hs) (s.max' hs)) : ℤ) := by exact_mod_cast hcard
  rw [Int.card_Icc_of_le _ _ hendpoints] at hcast
  have hspan := h _ hlo.1 _ hhi.1 (hlo.2 hhi.1)
  calc
    (#s : R) ≤ (s.max' hs : R) + 1 - s.min' hs := by
      simpa only [Int.cast_natCast, Int.cast_add, Int.cast_one, Int.cast_sub] using
        (Int.cast_mono (R := R) hcast)
    _ = (s.max' hs : R) - s.min' hs + 1 := add_sub_right_comm ..
    _ ≤ d + 1 := add_le_add_left hspan 1

/-- A finite set of integers whose distinct elements are at least `A > 0` apart and whose
pairwise differences are at most `D`, where `-A ≤ D` (automatic when `s` is nonempty), has at
most `D / A + 1` elements. -/
theorem Finset.cast_card_le_div_add_one_of_le_sub {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorSemiring K] (s : Finset ℤ) {A D : K} (hA : 0 < A)
    (hD : -A ≤ D) (hsep : ∀ m ∈ s, ∀ n ∈ s, m < n → A ≤ (n : K) - m)
    (h : ∀ m ∈ s, ∀ n ∈ s, m ≤ n → (n : K) - m ≤ D) : (#s : K) ≤ D / A + 1 := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · have : -1 ≤ D / A := by rw [le_div_iff₀ hA]; linarith
    simp only [card_empty, Nat.cast_zero]
    linarith
  have hlo := s.isLeast_min' hs
  -- The scaled distance to the least element, rounded down, labels the elements injectively.
  let r (n : ℤ) : ℕ := ⌊((n : K) - s.min' hs) / A⌋₊
  have hnonneg (n : ℤ) (hn : n ∈ s) : 0 ≤ ((n : K) - s.min' hs) / A :=
    div_nonneg (sub_nonneg.mpr (Int.cast_le.mpr (hlo.2 hn))) hA.le
  have hDA : 0 ≤ D / A := div_nonneg (by simpa using h _ hlo.1 _ hlo.1 le_rfl) hA.le
  have hlt (m : ℤ) (hm : m ∈ s) (n : ℤ) (hn : n ∈ s) (hmn : m < n) : r m < r n := by
    have hstep : ((m : K) - s.min' hs) / A + 1 ≤ ((n : K) - s.min' hs) / A := by
      rw [div_add_one hA.ne', div_le_div_iff_of_pos_right hA]
      linarith [hsep m hm n hn hmn]
    have hfloor := Nat.floor_mono hstep
    rw [Nat.floor_add_one (hnonneg m hm)] at hfloor
    exact hfloor
  have hcard : #s ≤ #(range (⌊D / A⌋₊ + 1)) := by
    refine card_le_card_of_injOn r (fun n hn ↦ ?_) fun m hm n hn hmn ↦ ?_
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
        (div_le_div_of_nonneg_right (h _ hlo.1 n hn (hlo.2 hn)) hA.le)))
    · rcases lt_trichotomy m n with hlt' | rfl | hlt'
      · exact absurd hmn (hlt m hm n hn hlt').ne
      · rfl
      · exact absurd hmn (hlt n hn m hm hlt').ne'
  rw [card_range] at hcard
  calc (#s : K) ≤ (⌊D / A⌋₊ : K) + 1 := by exact_mod_cast hcard
    _ ≤ D / A + 1 := add_le_add_left (Nat.floor_le hDA) 1

namespace Finset

/-- Every finite set `s` of integers lies in the symmetric interval `[-n, n]` for
`n = s.sup Int.natAbs`. -/
theorem subset_Icc_neg_sup_natAbs (s : Finset ℤ) :
    s ⊆ Icc (-(s.sup Int.natAbs : ℕ) : ℤ) (s.sup Int.natAbs : ℕ) := fun i hi ↦
  mem_Icc.2 <| by
    have : i.natAbs ≤ s.sup Int.natAbs := le_sup (f := Int.natAbs) hi
    omega

section Reflection

variable (c : ℤ) (N : ℕ) (p : ℤ → Prop) [DecidablePred p]

/-- **Reflection of an integer interval.** The map `a ↦ (c - a).toNat` is a bijection from the
integers of `[c - N, c]` satisfying `p` onto the natural numbers `j ≤ N` with `p (c - j)`, with
inverse `j ↦ c - j`. -/
@[expose] def filterIccSubEquivFilterRange :
    ({a ∈ Icc (c - N) c | p a} : Finset ℤ) ≃ ({j ∈ range (N + 1) | p (c - j)} : Finset ℕ) where
  toFun a := ⟨(c - a).toNat, by
    obtain ⟨ha, hp⟩ := mem_filter.1 a.property
    obtain ⟨ha₁, ha₂⟩ := mem_Icc.1 ha
    refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
    rwa [show c - ((c - a).toNat : ℤ) = a by omega]⟩
  invFun j := ⟨c - j, by
    obtain ⟨hj, hp⟩ := mem_filter.1 j.property
    have := mem_range.1 hj
    exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hp⟩⟩
  left_inv a := by
    obtain ⟨-, ha₂⟩ := mem_Icc.1 (mem_filter.1 a.property).1
    exact Subtype.ext (by dsimp only; omega)
  right_inv j := Subtype.ext (by dsimp only; omega)

/-- **Reflection of a product over an integer interval.** The product over the integers of
`[c - N, c]` is the product over `j ≤ N` of the factors at `c - j`. -/
@[to_additive /-- **Reflection of a sum over an integer interval.** The sum over the integers of
`[c - N, c]` is the sum over `j ≤ N` of the terms at `c - j`. -/]
theorem prod_Icc_sub_eq_prod_range {M : Type*} [CommMonoid M] (f : ℤ → M) :
    ∏ a ∈ Icc (c - N) c, f a = ∏ j ∈ range (N + 1), f (c - j) :=
  prod_nbij' (fun a ↦ (c - a).toNat) (fun j ↦ c - j)
    (fun a ha ↦ mem_range.2 (by have := mem_Icc.1 ha; omega))
    (fun j hj ↦ mem_Icc.2 (by have := mem_range.1 hj; omega))
    (fun a ha ↦ by have := mem_Icc.1 ha; omega) (fun j _ ↦ by omega)
    fun a ha ↦ congrArg f (by have := mem_Icc.1 ha; omega)

variable {c N p}

/-- `Finset.filterIccSubEquivFilterRange` sends `a` to `(c - a).toNat`. -/
@[simp]
theorem coe_filterIccSubEquivFilterRange_apply (a : ({a ∈ Icc (c - N) c | p a} : Finset ℤ)) :
    (filterIccSubEquivFilterRange c N p a : ℕ) = (c - a).toNat :=
  rfl

/-- The inverse of `Finset.filterIccSubEquivFilterRange` sends `j` to `c - j`. -/
@[simp]
theorem coe_filterIccSubEquivFilterRange_symm_apply
    (j : ({j ∈ range (N + 1) | p (c - j)} : Finset ℕ)) :
    ((filterIccSubEquivFilterRange c N p).symm j : ℤ) = c - j :=
  rfl

end Reflection

end Finset

namespace Int

/-- Reflection identifies `Fin (N + 1)` with the inclusive integer interval `[c - N, c]`. -/
def finSuccEquivIccSub (c : ℤ) (N : ℕ) : Fin (N + 1) ≃ Set.Icc (c - (N : ℤ)) c :=
  ((Fin.equivSubtype : Fin (N + 1) ≃ {r : ℕ // r < N + 1}).trans
    (Equiv.subtypeEquivRight (fun _ : ℕ ↦ by simp) :
      {r : ℕ // r < N + 1} ≃ ({_r ∈ Finset.range (N + 1) | True} : Finset ℕ))).trans
    ((Finset.filterIccSubEquivFilterRange c N (fun _ ↦ True)).symm.trans
      (Equiv.subtypeEquivRight (fun _ : ℤ ↦ by simp [Set.mem_Icc]) :
        ({_a ∈ Finset.Icc (c - N) c | True} : Finset ℤ) ≃ Set.Icc (c - (N : ℤ)) c))

/-- The reflection sends the finite index `r` to `c - r`. -/
@[simp]
theorem coe_finSuccEquivIccSub_apply (c : ℤ) (N : ℕ) (r : Fin (N + 1)) :
    (finSuccEquivIccSub c N r : ℤ) = c - r.val := by
  unfold finSuccEquivIccSub
  rfl

/-- The inverse reflection sends an integer `a` in `[c - N, c]` to `(c - a).toNat`. -/
@[simp]
theorem coe_finSuccEquivIccSub_symm_apply (c : ℤ) (N : ℕ)
    (a : Set.Icc (c - (N : ℤ)) c) :
    ((finSuccEquivIccSub c N).symm a : ℕ) = (c - a.val).toNat := by
  unfold finSuccEquivIccSub
  rfl

end Int

namespace TauCeti

/-- The predecessor of an integer in `(a, n]` lies in `[a, n]`. -/
theorem sub_one_mem_Icc_of_mem_Ioc {a n j : ℤ} (hj : j ∈ Ioc a n) :
    j - 1 ∈ Icc a n :=
  mem_Icc.2 ⟨Int.le_sub_one_of_lt (mem_Ioc.1 hj).1,
    (Order.sub_one_wcovBy j).le.trans (mem_Ioc.1 hj).2⟩

/-- If `P` holds at `a` and at every `j ∈ (a, n]`, then it holds at `j - 1` for every
`j ∈ (a, n]`. -/
theorem forall_mem_Ioc_sub_one {P : ℤ → Prop} {a n : ℤ} (ha : P a) (h : ∀ j ∈ Ioc a n, P j) :
    ∀ j ∈ Ioc a n, P (j - 1) := by
  intro j hj
  have hP : ∀ k ∈ Icc a n, P k := by
    rw [← Ioc_sub_one_left_eq_Icc, ← insert_Ioc_left_eq_Ioc_sub_one
      ((mem_Ioc.1 hj).1.le.trans (mem_Ioc.1 hj).2)]
    simpa only [forall_mem_insert] using And.intro ha h
  exact hP _ (sub_one_mem_Icc_of_mem_Ioc hj)

/-- A function on the integers which is invariant under the step `a ↦ a + 1` throughout the
window `[lo, hi]` is constant on that window. -/
theorem eq_of_forall_eq_add_one {α : Sort*} {φ : ℤ → α} {lo hi : ℤ}
    (h : ∀ a, lo ≤ a → a < hi → φ a = φ (a + 1)) {a : ℤ} (hlo : lo ≤ a) (hhi : a ≤ hi) :
    φ a = φ lo := by
  induction a, hlo using Int.leInduction with
  | base => rfl
  | succ a ha ih => rw [← h a ha (by omega), ih (by omega)]

/-- A function on the integers which vanishes outside `[t, u] ∩ [s + 1, v + 1]` and is invariant
under the step `b ↦ b + 1` at every `b ∈ [t, u] ∩ [s, v]` is constant on `[t, v + 1]` when
`s < t ≤ v + 1 ≤ u`, and vanishes identically otherwise. -/
theorem eq_ite_of_forall_eq_add_one {α : Type*} [Zero α] {φ : ℤ → α} {s v t u : ℤ}
    (hsupp : ∀ b, φ b ≠ 0 → (t ≤ b ∧ b ≤ u) ∧ s ≤ b - 1 ∧ b - 1 ≤ v)
    (hstep : ∀ b, t ≤ b → b ≤ u → s ≤ b → b ≤ v → φ b = φ (b + 1)) (a : ℤ) :
    φ a = if (s < t ∧ t ≤ v + 1 ∧ v < u) ∧ (t ≤ a ∧ a ≤ u) ∧ s ≤ a - 1 ∧ a - 1 ≤ v then φ t
      else 0 := by
  -- `φ` is constant on the window `[max s t, min u v + 1]`.
  have hconst : ∀ b, max s t ≤ b → b ≤ min u v + 1 → φ b = φ (max s t) := fun b ↦
    eq_of_forall_eq_add_one fun c hc hc' ↦ hstep c (by omega) (by omega) (by omega) (by omega)
  split_ifs with h
  · rw [hconst a (by omega) (by omega), max_eq_right (by omega)]
  · -- If `φ a ≠ 0` then `a` lies in the window, at one of whose ends `φ` vanishes: at `s` when
    -- `t ≤ s`, and at `u + 1` when `u ≤ v`.
    by_contra ha
    have := hsupp a ha
    have hz : ∃ z, max s t ≤ z ∧ z ≤ min u v + 1 ∧ φ z = 0 := by
      by_cases hst : t ≤ s
      · exact ⟨s, by omega, by omega, by_contra fun hz ↦ by have := hsupp s hz; omega⟩
      · exact ⟨u + 1, by omega, by omega, by_contra fun hz ↦ by have := hsupp (u + 1) hz; omega⟩
    obtain ⟨z, hz₁, hz₂, hz₃⟩ := hz
    exact ha (by rw [hconst a (by omega) (by omega), ← hconst z hz₁ hz₂, hz₃])

/-- **The only integer in `(q - 1, q]` is `q`**, in any strictly ordered ring. -/
theorem intCast_mem_Ioc_sub_one_iff {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    {m q : ℤ} : (m : K) ∈ Set.Ioc ((q : K) - 1) q ↔ m = q := by
  rw [Set.mem_Ioc, ← Int.cast_one, ← Int.cast_sub, Int.cast_lt, Int.cast_le]
  omega

/-- `TauCeti.intCast_mem_Ioc_sub_one_iff` for the interval `(q - 1, (q + 1) - 1]`, the band `q` of
the cut values `q ↦ q - 1` (`TauCeti.monotone_intCast_sub`) as a filtration indexed by `q` writes
it. -/
theorem intCast_mem_Ioc_sub_one_add_one_sub_one_iff {K : Type*} [Ring K] [LinearOrder K]
    [IsStrictOrderedRing K] {m q : ℤ} :
    (m : K) ∈ Set.Ioc ((q : K) - 1) (((q + 1 : ℤ) : K) - 1) ↔ m = q := by
  rw [Int.cast_add, Int.cast_one, add_sub_cancel_right, intCast_mem_Ioc_sub_one_iff]

/-- **Integers in the same band `(q - 1, q]` are equal**: if `f C` and `f D` both lie in the band
`q` of the cut values `q ↦ q - 1`, their casts agree. -/
theorem intCast_eq_intCast_of_mem_Ioc_sub_one {K : Type*} [Ring K] [LinearOrder K]
    [IsStrictOrderedRing K] {ι : Type*} (f : ι → ℤ) (q : ℤ) (C D : ι)
    (hC : (f C : K) ∈ Set.Ioc ((q : K) - 1) (((q + 1 : ℤ) : K) - 1))
    (hD : (f D : K) ∈ Set.Ioc ((q : K) - 1) (((q + 1 : ℤ) : K) - 1)) : (f C : K) = f D := by
  rw [intCast_mem_Ioc_sub_one_add_one_sub_one_iff] at hC hD
  rw [hC, hD]

/-- **The only natural number in `(q, q + 1]` is `q + 1`**, in any strictly ordered ring. -/
theorem natCast_mem_Ioc_intCast_iff {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    (m : ℕ) (q : ℤ) : (m : K) ∈ Set.Ioc (q : K) ((q + 1 : ℤ) : K) ↔ (m : ℤ) = q + 1 := by
  rw [Set.mem_Ioc, ← Int.cast_natCast, Int.cast_lt, Int.cast_le]
  omega

/-- The map `q ↦ q - c` from the integers to an ordered ring is monotone. -/
theorem monotone_intCast_sub {K : Type*} [Ring K] [PartialOrder K] [IsOrderedRing K] (c : K) :
    Monotone fun q : ℤ ↦ (q : K) - c :=
  fun _ _ h ↦ sub_le_sub_right (Int.cast_mono h) c

section Ring

variable {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- An integer has absolute value less than `Y` exactly when it lies in `(-⌈Y⌉, ⌈Y⌉)`. -/
theorem mem_Ioo_neg_ceil_ceil_iff {c : ℤ} {Y : K} :
    c ∈ Finset.Ioo (-⌈Y⌉) ⌈Y⌉ ↔ |(c : K)| < Y := by
  simp [abs_lt, Int.lt_ceil, neg_lt]

/-- The integers of absolute value less than `Y` are the interval `(-⌈Y⌉, ⌈Y⌉)`. -/
theorem setOf_abs_intCast_lt_eq_Ioo (Y : K) :
    {c : ℤ | |(c : K)| < Y} = ↑(Finset.Ioo (-⌈Y⌉) ⌈Y⌉) := by
  ext c
  rw [Set.mem_ofPred_eq, Finset.mem_coe, mem_Ioo_neg_ceil_ceil_iff]

/-- There are finitely many integers of absolute value less than `Y`. -/
theorem finite_setOf_abs_intCast_lt (Y : K) : {c : ℤ | |(c : K)| < Y}.Finite := by
  rw [setOf_abs_intCast_lt_eq_Ioo]
  exact Finset.finite_toSet _

end Ring

/-- For `Y ≥ 1`, there are at most `3 Y` integers of absolute value less than `Y`. -/
theorem ncard_setOf_abs_intCast_lt_le {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorRing K] {Y : K} (hY : 1 ≤ Y) :
    ({c : ℤ | |(c : K)| < Y}.ncard : K) ≤ 3 * Y := by
  have hceil : (1 : ℤ) ≤ ⌈Y⌉ := Int.one_le_ceil_iff.mpr (zero_lt_one.trans_le hY)
  rw [setOf_abs_intCast_lt_eq_Ioo, Set.ncard_coe_finset, Int.card_Ioo, ← Int.cast_natCast,
    Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.ceil_lt_add_one Y]

end TauCeti
