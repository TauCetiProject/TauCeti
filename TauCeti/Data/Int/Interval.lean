/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Data.Finset.Card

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
For `0 < n`, reduction modulo `n` lands in `[0, n)` (`Int.mapsTo_emod_Ico`). For `0 < d`, the
indices `k : ℕ` of the terms `x - k d` of a descending progression that lie in a set bounded below
have a greatest element whenever there is one (`Int.isGreatest_sSup_sub_mul_mem`), and the term
with that greatest index is the least element of the set in its residue class modulo `d`
(`Int.isLeast_sub_sSup_mul_mem`). Every integer `r ≥ m` is `n + m` for some `n : ℕ`
(`Int.natCast_add_surjective`).
Translating a finite integer interval by `k` changes at most `2 * k.natAbs` of its elements.
This bound is independent of the endpoints, including when the interval is empty. It gives
vanishing relative boundary for intervals whose lengths tend to infinity.

A function invariant under adjacent integer steps on `[lo, a]` takes the same value at `a` and
`lo` (`TauCeti.eq_of_forall_eq_add_one`). With zero extension from the intersection of two
intervals, `TauCeti.eq_ite_of_forall_eq_add_one` also describes when this constant must vanish.

`Finset.cast_card_le_of_forall_sub_le` bounds the cardinality of a finite integer set by one
plus an upper bound on its diameter, including when that bound is measured in an ordered
additive group with an integer cast.

For an integer `c` and a natural number `N`, the reflection `a ↦ c - a` carries the integer
interval `[c - N, c]` onto `{0, …, N}`. `Finset.filterIccSubEquivFilterRange` is this bijection,
restricted to the integers satisfying a predicate `p` on one side and to the natural numbers `j`
with `p (c - j)` on the other. With `p` a residue condition, it reindexes a sum over the degrees
`c - j` of a graded object concentrated in the degrees `0, …, N` by those degrees `j`. Without a
predicate, `Finset.sum_Icc_sub_eq_sum_range` reindexes a sum over `[c - N, c]` along `j ↦ c - j`.
`Int.finSuccEquivIccSub` identifies `Fin (N + 1)` with `[c - N, c]` by the same reflection,
with forward and inverse evaluation lemmas.

For a cutoff `Y` in a linearly ordered floor ring, the integers `c` with `|c| < Y` form the
interval `(-⌈Y⌉, ⌈Y⌉)` (`TauCeti.setOf_abs_intCast_lt_eq_Ioo`, with the membership form
`TauCeti.mem_Ioo_neg_ceil_ceil_iff`). They are finitely many in any Archimedean lattice-ordered
additive group with `1 ≠ 0` (`TauCeti.finite_setOf_abs_intCast_lt`). In any lattice-ordered
additive group with `0 ≤ 1`, every finite set of integers `c` with `|c| ≤ Y` has at most `2 Y + 1`
elements once `-1 ≤ 2 Y` (`Finset.cast_card_le_of_forall_abs_intCast_le`). Hence in a
lattice-ordered ring there are at most `3 Y` integers with `|c| < Y` once `Y ≥ 1`, provided they are
finitely many (`TauCeti.ncard_setOf_abs_intCast_lt_le`, whose `Set.ncard` is `0` otherwise). This is
the one-coefficient count behind boxes of integer polynomials with real coefficient bounds.

In any partially ordered additive group with `0 < 1`, the only integer in `(q - 1, q]` is `q`
(`TauCeti.intCast_mem_Ioc_sub_one_iff`) and the only natural number in `(q, q + 1]` is `q + 1`
(`TauCeti.natCast_mem_Ioc_intCast_iff`); in any preordered additive group with `0 ≤ 1`, the cut
values `q ↦ q - c` are monotone (`TauCeti.monotone_intCast_sub`).

## Attribution

`Int.max_min_add_one_sub_max_min_mem_Icc` is adapted from
`New.Data.max_min_succ_sub_max_min_mem_Icc` in `src/New/UpperBound/Objects/Parameters.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Finset
open scoped symmDiff

namespace Finset

/-- A finite set of integers whose pairwise differences are at most `d` has at most `d + 1`
elements, where `-1 ≤ d` (automatic when the set is nonempty). The inequality compares the image of
`#s` in `R` with `d + 1`, so it says nothing if `1 = 0` in `R`. -/
theorem cast_card_le_of_forall_sub_le {R : Type*} [AddCommGroupWithOne R] [Preorder R]
    [AddLeftMono R] [ZeroLEOneClass R] (s : Finset ℤ) {d : R} (hd : -1 ≤ d)
    (h : ∀ m ∈ s, ∀ n ∈ s, m ≤ n → (n : R) - m ≤ d) : (#s : R) ≤ d + 1 := by
  simpa only [nsmul_one] using card_nsmul_le_add_of_le_sub s (Int.cast : ℤ → R) (A := 1) hd
    (fun m _ n _ hmn ↦ by
      have hk : (1 : ℤ) + (n - m - 1).toNat = n - m := by omega
      have hnonneg : (0 : R) ≤ ((n - m - 1).toNat : R) := by
        simpa only [nsmul_one] using nsmul_nonneg (zero_le_one (α := R)) (n - m - 1).toNat
      have h1 : (1 : R) ≤ ((1 : ℤ) : R) + ((n - m - 1).toNat : R) := by
        simpa only [Int.cast_one] using le_add_of_nonneg_right (a := (1 : R)) hnonneg
      rwa [← Int.cast_natCast, ← Int.cast_add, hk, Int.cast_sub] at h1) h

/-- A finite set of integers of absolute value at most `Y` has at most `2 Y + 1` elements, where
`-1 ≤ 2 Y` (automatic when the set is nonempty).

Like `Finset.cast_card_le_of_forall_sub_le`, this compares the image of `#s` in `K` with the bound,
so it says nothing if `1 = 0` in `K`. It applies to every finite set of such integers, also when
there are infinitely many of them in total. -/
theorem cast_card_le_of_forall_abs_intCast_le {K : Type*} [AddCommGroupWithOne K] [Lattice K]
    [AddLeftMono K] [ZeroLEOneClass K] (s : Finset ℤ) {Y : K} (hY : -1 ≤ 2 • Y)
    (h : ∀ c ∈ s, |(c : K)| ≤ Y) : (#s : K) ≤ 2 • Y + 1 :=
  s.cast_card_le_of_forall_sub_le hY fun m hm n hn _ ↦ by
    rw [sub_eq_add_neg, two_nsmul]
    exact add_le_add ((le_abs_self _).trans (h n hn)) ((neg_le_abs _).trans (h m hm))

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
  (rfl)

/-- The inverse of `Finset.filterIccSubEquivFilterRange` sends `j` to `c - j`. -/
@[simp]
theorem coe_filterIccSubEquivFilterRange_symm_apply
    (j : ({j ∈ range (N + 1) | p (c - j)} : Finset ℕ)) :
    ((filterIccSubEquivFilterRange c N p).symm j : ℤ) = c - j :=
  (rfl)

end Reflection

end Finset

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
theorem natAbs_le_of_mem_Icc_sub_add {n c k : ℤ}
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
theorem abs_sub_le_of_mem_Ico {L k j : ℤ} (hj : j ∈ Ico (k - L) (k + L)) :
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

/-- Every integer `r ≥ m` is `n + m` for some `n : ℕ`: the map `n ↦ n + m` from `ℕ` to the
integers at least `m` is surjective. -/
theorem natCast_add_surjective (m : ℤ) :
    Function.Surjective fun n : ℕ ↦ (⟨n + m, by lia⟩ : {r : ℤ // m ≤ r}) :=
  fun r ↦ ⟨(r.val - m).toNat, Subtype.ext (by have := r.property; lia)⟩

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
  simp [finSuccEquivIccSub]

/-- The inverse reflection sends an integer `a` in `[c - N, c]` to `(c - a).toNat`. -/
@[simp]
theorem coe_finSuccEquivIccSub_symm_apply (c : ℤ) (N : ℕ)
    (a : Set.Icc (c - (N : ℤ)) c) :
    ((finSuccEquivIccSub c N).symm a : ℕ) = (c - a.val).toNat := by
  simp [finSuccEquivIccSub]

end Int

namespace TauCeti

/-- The predecessor of an integer in `(a, n]` lies in `[a, n]`. -/
theorem sub_one_mem_Icc_of_mem_Ioc {a n j : ℤ} (hj : j ∈ Ioc a n) :
    j - 1 ∈ Icc a n := by
  rw [mem_Ioc] at hj
  rw [mem_Icc]
  omega

/-- If `P` holds at `a` and at every `j ∈ (a, n]`, then it holds at `j - 1` for every
`j ∈ (a, n]`. -/
theorem forall_mem_Ioc_sub_one {P : ℤ → Prop} {a n : ℤ} (ha : P a) (h : ∀ j ∈ Ioc a n, P j) :
    ∀ j ∈ Ioc a n, P (j - 1) := by
  intro j hj
  rw [mem_Ioc] at hj
  rcases (Int.le_sub_one_of_lt hj.1).eq_or_lt with hja | hja
  · exact hja ▸ ha
  · exact h (j - 1) (mem_Ioc.2 ⟨hja, by omega⟩)

/-- A function on the integers which is invariant under the step `b ↦ b + 1` on `[lo, a)` takes
the same value at `a` and at `lo`. -/
theorem eq_of_forall_eq_add_one {α : Sort*} {φ : ℤ → α} {lo a : ℤ} (hlo : lo ≤ a)
    (h : ∀ b, lo ≤ b → b < a → φ b = φ (b + 1)) : φ a = φ lo := by
  induction a, hlo using Int.leInduction with
  | base => rfl
  | succ a ha ih =>
    rw [← h a ha (by omega), ih fun b hb hba ↦ h b hb (by omega)]

/-- A function on the integers which vanishes outside `[t, u] ∩ [s + 1, v + 1]` and is invariant
under the step `b ↦ b + 1` at every `b ∈ [t, u] ∩ [s, v]` is constant on `[t, v + 1]` when
`s < t ≤ v + 1 ≤ u`, and vanishes identically otherwise. -/
theorem eq_ite_of_forall_eq_add_one {α : Type*} [Zero α] {φ : ℤ → α} {s v t u : ℤ}
    (hsupp : ∀ b, φ b ≠ 0 → (t ≤ b ∧ b ≤ u) ∧ s ≤ b - 1 ∧ b - 1 ≤ v)
    (hstep : ∀ b, t ≤ b → b ≤ u → s ≤ b → b ≤ v → φ b = φ (b + 1)) (a : ℤ) :
    φ a = if (s < t ∧ t ≤ v + 1 ∧ v < u) ∧ (t ≤ a ∧ a ≤ u) ∧ s ≤ a - 1 ∧ a - 1 ≤ v then φ t
      else 0 := by
  -- `φ` is constant on the window `[max s t, min u v + 1]`.
  have hconst : ∀ b, max s t ≤ b → b ≤ min u v + 1 → φ b = φ (max s t) := fun b hb hb' ↦
    eq_of_forall_eq_add_one hb fun c hc hc' ↦ hstep c (by omega) (by omega) (by omega) (by omega)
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

section OrderedAddCommGroupWithOne

variable {K : Type*} [AddCommGroupWithOne K]

/-- The map `q ↦ q - c` from the integers to a preordered additive group with `0 ≤ 1` is
monotone. -/
theorem monotone_intCast_sub [Preorder K] [AddLeftMono K] [ZeroLEOneClass K] (c : K) :
    Monotone fun q : ℤ ↦ (q : K) - c := by
  intro a b hab
  have hk : a + (b - a).toNat = b := by omega
  have hnonneg : (0 : K) ≤ ((b - a).toNat : K) := by
    simpa only [nsmul_one] using nsmul_nonneg (zero_le_one (α := K)) (b - a).toNat
  have hle : (a : K) ≤ b := by
    have := le_add_of_nonneg_right (a := (a : K)) hnonneg
    rwa [← Int.cast_natCast, ← Int.cast_add, hk] at this
  exact sub_le_sub_right hle c

/-- **The only integer in `(q - 1, q]` is `q`**, in any partially ordered additive group with
`0 < 1`. -/
theorem intCast_mem_Ioc_sub_one_iff [PartialOrder K] [AddLeftMono K] [ZeroLEOneClass K]
    [NeZero (1 : K)] {m q : ℤ} :
    (m : K) ∈ Set.Ioc ((q : K) - 1) q ↔ m = q := by
  rw [Set.mem_Ioc, ← Int.cast_one, ← Int.cast_sub, Int.cast_lt, Int.cast_le]
  omega

/-- `TauCeti.intCast_mem_Ioc_sub_one_iff` for the interval `(q - 1, (q + 1) - 1]`, the band `q` of
the cut values `q ↦ q - 1` (`TauCeti.monotone_intCast_sub`) as a filtration indexed by `q` writes
it. -/
theorem intCast_mem_Ioc_sub_one_add_one_sub_one_iff [PartialOrder K] [AddLeftMono K]
    [ZeroLEOneClass K] [NeZero (1 : K)] {m q : ℤ} :
    (m : K) ∈ Set.Ioc ((q : K) - 1) (((q + 1 : ℤ) : K) - 1) ↔ m = q := by
  rw [Int.cast_add, Int.cast_one, add_sub_cancel_right, intCast_mem_Ioc_sub_one_iff]

/-- **Integers in the same band `(q - 1, q]` are equal**: if `f C` and `f D` both lie in the band
`q` of the cut values `q ↦ q - 1`, their casts agree. -/
theorem intCast_eq_intCast_of_mem_Ioc_sub_one [Preorder K] [AddLeftMono K] {ι : Type*}
    (f : ι → ℤ) (q : ℤ) (C D : ι)
    (hC : (f C : K) ∈ Set.Ioc ((q : K) - 1) (((q + 1 : ℤ) : K) - 1))
    (hD : (f D : K) ∈ Set.Ioc ((q : K) - 1) (((q + 1 : ℤ) : K) - 1)) : (f C : K) = f D := by
  rw [Int.cast_add, Int.cast_one, add_sub_cancel_right] at hC hD
  have hltq : (q : K) - 1 < q := hC.1.trans_le hC.2
  have h1 : (0 : K) < 1 := lt_iff_le_not_ge.2
    ⟨by simpa using add_le_add_right (add_le_add_left hltq.le (1 : K)) (-(q : K)),
     fun h10 ↦ hltq.not_ge (by simpa using add_le_add_right h10 ((q : K) - 1))⟩
  have : ZeroLEOneClass K := ⟨h1.le⟩
  have hmono : Monotone (Int.cast : ℤ → K) := fun a b hab ↦ by
    simpa only [sub_zero] using monotone_intCast_sub (0 : K) hab
  have huniq (m : ℤ) (hm : (m : K) ∈ Set.Ioc ((q : K) - 1) q) : m = q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (m : K) ≤ (q : K) - 1 := by
        simpa only [Int.cast_sub, Int.cast_one] using hmono (Int.le_sub_one_of_lt hlt)
      exact hm.1.not_ge hle
    · have hlt' : (q : K) < m := by
        have hstep : (q : K) < (q : K) + 1 := lt_iff_le_not_ge.2
          ⟨le_add_of_nonneg_right h1.le,
           fun h ↦ h1.not_ge (by simpa using add_le_add_right h (-(q : K)))⟩
        have hle : ((q + 1 : ℤ) : K) ≤ m := hmono (Int.add_one_le_of_lt hgt)
        rw [Int.cast_add, Int.cast_one] at hle
        exact hstep.trans_le hle
      exact hlt'.not_ge hm.2
  rw [huniq _ hC, huniq _ hD]

/-- **The only natural number in `(q, q + 1]` is `q + 1`**, in any partially ordered additive
group with `0 < 1`. -/
theorem natCast_mem_Ioc_intCast_iff [PartialOrder K] [AddLeftMono K] [ZeroLEOneClass K]
    [NeZero (1 : K)] (m : ℕ) (q : ℤ) :
    (m : K) ∈ Set.Ioc (q : K) ((q + 1 : ℤ) : K) ↔ (m : ℤ) = q + 1 := by
  rw [Set.mem_Ioc, ← Int.cast_natCast, Int.cast_lt, Int.cast_le]
  omega

end OrderedAddCommGroupWithOne

section AbsIntCast

/-- An integer has absolute value less than `Y` exactly when it lies in `(-⌈Y⌉, ⌈Y⌉)`. -/
theorem mem_Ioo_neg_ceil_ceil_iff {K : Type*} [Ring K] [LinearOrder K] [FloorRing K]
    {c : ℤ} {Y : K} :
    c ∈ Finset.Ioo (-⌈Y⌉) ⌈Y⌉ ↔ |(c : K)| < Y := by
  have habs : |(c : K)| = ((|c| : ℤ) : K) := by
    rw [abs, ← Int.cast_neg, ← Int.gc_coe_floor.monotone_l.map_max]
    rfl
  rw [habs, ← Int.lt_ceil, Finset.mem_Ioo, abs_lt]

/-- The integers of absolute value less than `Y` are the interval `(-⌈Y⌉, ⌈Y⌉)`. -/
theorem setOf_abs_intCast_lt_eq_Ioo {K : Type*} [Ring K] [LinearOrder K] [FloorRing K] (Y : K) :
    {c : ℤ | |(c : K)| < Y} = ↑(Finset.Ioo (-⌈Y⌉) ⌈Y⌉) := by
  ext c
  rw [Set.mem_ofPred_eq, Finset.mem_coe, mem_Ioo_neg_ceil_ceil_iff]

/-- There are finitely many integers of absolute value less than `Y` in any Archimedean
lattice-ordered additive group with `1 ≠ 0`. -/
theorem finite_setOf_abs_intCast_lt {K : Type*} [AddCommGroupWithOne K] [Lattice K]
    [AddLeftMono K] [NeZero (1 : K)] [Archimedean K] (Y : K) :
    {c : ℤ | |(c : K)| < Y}.Finite := by
  -- In an Archimedean lattice-ordered group, `(1 : K)⁺` and `(1 : K)⁻` cannot both be nonzero,
  -- so `0 < 1` or `0 < -1`.
  have hsign : (0 : K) < 1 ∨ (0 : K) < -1 := by
    by_cases hp : (1 : K)⁺ = 0
    · exact Or.inr (neg_pos.2 (lt_of_le_of_ne (posPart_eq_zero.1 hp) (NeZero.ne 1)))
    · obtain ⟨n, hn⟩ := Archimedean.arch (1 : K)⁻ (lt_of_le_of_ne (posPart_nonneg 1) (Ne.symm hp))
      have hdisj : ∀ m : ℕ, (m • (1 : K)⁺) ⊓ (1 : K)⁻ = 0 := fun m ↦ by
        induction m with
        | zero => simp [negPart_nonneg]
        | succ m ih =>
          have h1 : (m • (1 : K)⁺ + (1 : K)⁺) ⊓ (1 : K)⁻ ≤
              (m • (1 : K)⁺ + (1 : K)⁺) ⊓ (m • (1 : K)⁺ + (1 : K)⁻) :=
            inf_le_inf_left _ (le_add_of_nonneg_left (nsmul_nonneg (posPart_nonneg 1) m))
          rw [← add_inf, posPart_inf_negPart_eq_zero, add_zero] at h1
          rw [succ_nsmul]
          exact le_antisymm ((le_inf h1 inf_le_right).trans ih.le)
            (le_inf (add_nonneg (nsmul_nonneg (posPart_nonneg 1) m) (posPart_nonneg 1))
              (negPart_nonneg 1))
      have hq : (1 : K)⁻ = 0 := by rw [← inf_eq_right.2 hn, hdisj n]
      exact Or.inl (lt_of_le_of_ne (negPart_eq_zero.1 hq) (Ne.symm (NeZero.ne 1)))
  -- Given `u ∈ {1, -1}` with `0 < u`, every `c` with `|(c : K)| < Y ≤ n • u` has `|c| < n`.
  have hbound {u : ℤ} (hu : u = 1 ∨ u = -1) (hu0 : (0 : K) < u) :
      {c : ℤ | |(c : K)| < Y}.Finite := by
    obtain ⟨n, hn⟩ := Archimedean.arch Y hu0
    have hnsmul (m : ℕ) : m • (u : K) = ((m * u : ℤ) : K) := by rcases hu with rfl | rfl <;> simp
    have hle_of_le {k : ℤ} (hk : (n : ℤ) ≤ k) : n • (u : K) ≤ (k * u : ℤ) := by
      have hstep : (n : ℤ) * u + (k - n).toNat * u = k * u := by
        have : (n : ℤ) + (k - n).toNat = k := by omega
        linear_combination u * this
      have hle := le_add_of_nonneg_right (a := n • (u : K)) (nsmul_nonneg hu0.le (k - n).toNat)
      rw [hnsmul n]
      rwa [hnsmul (k - n).toNat, hnsmul n, ← Int.cast_add, hstep] at hle
    have habs_u (z : ℤ) : ((z * u : ℤ) : K) ≤ |(z : K)| := by
      rcases hu with rfl | rfl
      · simpa only [mul_one] using le_abs_self (z : K)
      · simpa only [mul_neg_one, Int.cast_neg] using neg_le_abs (z : K)
    refine (Finset.Ioo (-(n : ℤ)) n).finite_toSet.subset fun c hc ↦ Finset.mem_coe.2 <|
      Finset.mem_Ioo.2 ⟨by_contra fun h ↦ (hc.trans_le hn).not_ge <|
          (hle_of_le (k := -c) (by omega)).trans (by
            simpa only [Int.cast_neg, abs_neg] using habs_u (-c)),
        by_contra fun h ↦ (hc.trans_le hn).not_ge <| (hle_of_le (by omega)).trans (habs_u c)⟩
  rcases hsign with h1 | h1
  · exact hbound (Or.inl rfl) (by simpa only [Int.cast_one] using h1)
  · exact hbound (Or.inr rfl) (by simpa only [Int.cast_neg, Int.cast_one] using h1)

/-- For `1 ≤ Y`, the number of integers of absolute value less than `Y` is at most `3 Y`, if there
are finitely many of them, as is the case in Archimedean `K`
(`TauCeti.finite_setOf_abs_intCast_lt`).

If there are infinitely many, as for `Y = X` in `ℤ[X]` ordered by the sign of the leading
coefficient, then `Set.ncard` is `0` by convention and the inequality says nothing about them; in
particular it does not imply finiteness. `Finset.cast_card_le_of_forall_abs_intCast_le` bounds every
finite set of such integers in either case. -/
theorem ncard_setOf_abs_intCast_lt_le {K : Type*} [NonAssocRing K] [Lattice K]
    [AddLeftMono K] [ZeroLEOneClass K] {Y : K} (hY : 1 ≤ Y) :
    ({c : ℤ | |(c : K)| < Y}.ncard : K) ≤ 3 * Y := by
  have hcard (s : Finset ℤ) (hs : ∀ c ∈ s, |(c : K)| < Y) : (#s : K) ≤ 3 * Y := by
    have h2Y : -1 ≤ 2 • Y :=
      (neg_nonpos.2 zero_le_one).trans (nsmul_nonneg (zero_le_one.trans hY) 2)
    calc (#s : K) ≤ 2 • Y + 1 :=
          s.cast_card_le_of_forall_abs_intCast_le h2Y fun c hc ↦ (hs c hc).le
      _ ≤ 2 • Y + Y := add_le_add_right hY _
      _ = 3 * Y := by rw [← succ_nsmul]; simp
  obtain hfin | hinf := {c : ℤ | |(c : K)| < Y}.finite_or_infinite
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact hcard _ fun c hc ↦ hfin.mem_toFinset.1 hc
  · simpa [hinf.ncard] using hcard ∅

end AbsIntCast

end TauCeti
