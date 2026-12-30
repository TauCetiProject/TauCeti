/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.NumberTheory.Admissible.Tuples

/-!
# Explicit admissible sets

Three families of admissible sets used in Maynard's theorems on small gaps between primes: the
first `k` primes above `k`, the set `{0, 2, 6, 8, 12}` of diameter `12`, and a set of `105`
numbers of diameter `600`.

## Main results

* `TauCeti.SieveMaynard.isAdmissible_image_nth_prime`: for every `k`, the first `k` primes
  greater than `k` form an admissible set, of `k` elements
  (`TauCeti.SieveMaynard.card_image_nth_prime`).
* `TauCeti.SieveMaynard.isAdmissible_zero_two_six_eight_twelve`: `{0, 2, 6, 8, 12}` is
  admissible.
* `Finset.isAdmissible_in_twelve_iff`: only two patterns fit five or more
  elements in an interval of length twelve, up to translation.
* `TauCeti.SieveMaynard.maynardTuple_def`, `TauCeti.SieveMaynard.zero_mem_maynardTuple`,
  `TauCeti.SieveMaynard.six_hundred_mem_maynardTuple`: the explicit set written out, and its two
  extreme elements.
* `TauCeti.SieveMaynard.isAdmissible_maynardTuple`: the explicit set of `105` numbers in
  `[0, 600]` is admissible.
* `TauCeti.SieveMaynard.exists_isAdmissible_card_eq_105`: there is an admissible set of `105`
  natural numbers contained in `[0, 600]`.

## References

* J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), §4: the proof of
  Theorem 1.1 for the primes above `k`, the proof of Theorem 1.4 for `{0, 2, 6, 8, 12}`, and
  footnote 2 for the set of `105` numbers, credited there to T. Engelsma and taken from
  A. Sutherland's tables.
-/

public section

open Finset

namespace TauCeti.SieveMaynard

/-- **The first `k` primes above `k` are admissible.** With the primes indexed from `0`, the set
`{p_(π(k) + i) : i < k}` consists of primes greater than `k`, so none of its elements is divisible
by a prime `p ≤ k`, and it has at most `k` elements. -/
theorem isAdmissible_image_nth_prime (k : ℕ) :
    IsAdmissible ((range k).image fun i ↦ Nat.nth Nat.Prime (Nat.primeCounting k + i)) := by
  refine isAdmissible_of_forall_not_dvd fun p hp hpk n hn hpn ↦ ?_
  obtain ⟨i, -, rfl⟩ := mem_image.1 hn
  have hcard : p ≤ k := hpk.trans (card_image_le.trans (card_range k).le)
  -- `π(k)` is the number of primes below `k + 1`, so the prime of index `π(k) + i` is at least
  -- `k + 1`.
  have hlt : k < Nat.nth Nat.Prime (Nat.primeCounting k + i) := by
    rw [← Nat.succ_le_iff, ← Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime,
      ← Nat.primeCounting', ← Nat.primeCounting_eq_primeCounting'_succ]
    exact Nat.le_add_right _ _
  have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime _)).1 hpn
  omega

/-- The set of the first `k` primes above `k` has `k` elements. -/
theorem card_image_nth_prime (k : ℕ) :
    #((range k).image fun i ↦ Nat.nth Nat.Prime (Nat.primeCounting k + i)) = k := by
  have hinj : Function.Injective fun i ↦ Nat.nth Nat.Prime (Nat.primeCounting k + i) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp (add_right_injective _)
  rw [card_image_of_injective _ hinj, card_range]

/-- Maynard's admissible set of `105` numbers with least element `0` and greatest element
`600`. -/
def maynardTuple : Finset ℕ :=
  {0, 10, 12, 24, 28, 30, 34, 42, 48, 52, 54, 64, 70, 72, 78, 82, 90, 94, 100, 112, 114, 118,
    120, 124, 132, 138, 148, 154, 168, 174, 178, 180, 184, 190, 192, 202, 204, 208, 220, 222,
    232, 234, 250, 252, 258, 262, 264, 268, 280, 288, 294, 300, 310, 322, 324, 328, 330, 334,
    342, 352, 358, 360, 364, 372, 378, 384, 390, 394, 400, 402, 408, 412, 418, 420, 430, 432,
    442, 444, 450, 454, 462, 468, 472, 478, 484, 490, 492, 498, 504, 510, 528, 532, 534, 538,
    544, 558, 562, 570, 574, 580, 582, 588, 594, 598, 600}

/-- The explicit set, written out: its `105` elements in increasing order. -/
theorem maynardTuple_def : maynardTuple =
    {0, 10, 12, 24, 28, 30, 34, 42, 48, 52, 54, 64, 70, 72, 78, 82, 90, 94, 100, 112, 114, 118,
      120, 124, 132, 138, 148, 154, 168, 174, 178, 180, 184, 190, 192, 202, 204, 208, 220, 222,
      232, 234, 250, 252, 258, 262, 264, 268, 280, 288, 294, 300, 310, 322, 324, 328, 330, 334,
      342, 352, 358, 360, 364, 372, 378, 384, 390, 394, 400, 402, 408, 412, 418, 420, 430, 432,
      442, 444, 450, 454, 462, 468, 472, 478, 484, 490, 492, 498, 504, 510, 528, 532, 534, 538,
      544, 558, 562, 570, 574, 580, 582, 588, 594, 598, 600} :=
  (rfl)

/-- `0` belongs to the explicit set; it is its least element. -/
@[simp]
theorem zero_mem_maynardTuple : 0 ∈ maynardTuple := by decide +kernel

/-- `600` belongs to the explicit set; it is its greatest element
(`le_of_mem_maynardTuple`). -/
@[simp]
theorem six_hundred_mem_maynardTuple : 600 ∈ maynardTuple := by decide +kernel

/-- The explicit set has `105` elements. -/
theorem card_maynardTuple : #maynardTuple = 105 := by decide +kernel

/-- Every element of the explicit set is at most `600`. -/
theorem le_of_mem_maynardTuple {h : ℕ} (hh : h ∈ maynardTuple) : h ≤ 600 := by
  revert h
  decide +kernel

/-- **Maynard's `105`-element set is admissible.** It misses a residue class modulo each of the
`27` primes up to `103`. -/
theorem isAdmissible_maynardTuple : IsAdmissible maynardTuple := by decide +kernel

/-- There is an admissible set of `105` natural numbers contained in `[0, 600]`. -/
theorem exists_isAdmissible_card_eq_105 :
    ∃ H : Finset ℕ, #H = 105 ∧ IsAdmissible H ∧ ∀ h ∈ H, h ≤ 600 :=
  ⟨maynardTuple, card_maynardTuple, isAdmissible_maynardTuple, fun _ ↦ le_of_mem_maynardTuple⟩

/-- **An admissible set of `5` numbers of diameter `12`.** The set `{0, 2, 6, 8, 12}` is
admissible: it misses `1` modulo `2`, `1` modulo `3` and `4` modulo `5`. -/
theorem isAdmissible_zero_two_six_eight_twelve : IsAdmissible {0, 2, 6, 8, 12} := by
  decide +kernel

/-! ### Optimality and equality cases for five shifts -/

/-- After normalization there are two possible patterns. Each choice of a missed residue
modulo two and a missed residue modulo three leaves at most five candidates. -/
theorem IsAdmissible.eq_or_eq_of_five_le_card_of_le_twelve {H : Finset ℕ} (hH : IsAdmissible H)
    (hc : 5 ≤ #H) (hb : ∀ x ∈ H, x ≤ 12) :
    H = {0, 2, 6, 8, 12} ∨ H = {0, 4, 6, 10, 12} := by
  obtain ⟨u, hu⟩ := (isAdmissible_def H).mp hH 2 Nat.prime_two
  obtain ⟨v, hv⟩ := (isAdmissible_def H).mp hH 3 Nat.prime_three
  let C (i j : ℕ) := (range 13).filter fun n ↦ n % 2 ≠ i ∧ n % 3 ≠ j
  have hs : H ⊆ C (u % 2) (v % 3) := fun x hx ↦
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hb x hx)), hu x hx, hv x hx⟩
  have h : ∀ i ∈ range 2, ∀ j ∈ range 3, 5 ≤ #(C i j) →
      C i j = {0, 2, 6, 8, 12} ∨ C i j = {0, 4, 6, 10, 12} := by
    decide +kernel
  have he := h _ (mem_range.mpr (Nat.mod_lt u (by decide : 0 < 2))) _
    (mem_range.mpr (Nat.mod_lt v (by decide : 0 < 3))) (hc.trans (card_le_card hs))
  have hn : #(C (u % 2) (v % 3)) = 5 := by
    rcases he with he | he <;> rw [he] <;> decide
  rwa [eq_of_subset_of_card_le hs (hn.le.trans hc)]

/-- The admissible sets of at least five elements in any interval of length twelve are
exactly the translates of Maynard's five shifts and of their reflection. -/
theorem _root_.Finset.isAdmissible_in_twelve_iff (H : Finset ℕ) (a : ℕ) :
    IsAdmissible H ∧ 5 ≤ #H ∧ (∀ x ∈ H, a ≤ x ∧ x ≤ a + 12) ↔
      H = ({0, 2, 6, 8, 12} : Finset ℕ).image (· + a) ∨
      H = ({0, 4, 6, 10, 12} : Finset ℕ).image (· + a) := by
  constructor
  · rintro ⟨hH, hc, hb⟩
    let G := H.image (· - a)
    have hg : G.image (· + a) = H := by
      simp only [G, image_image]
      exact (image_congr (g := fun x ↦ x)
        (fun x hx ↦ Nat.sub_add_cancel (hb x hx).1)).trans image_id'
    have ha := (isAdmissible_image_add_right_iff (H := G) a).mp (hg.symm ▸ hH)
    have hn : 5 ≤ #G := hc.trans (hg ▸ card_image_le (s := G) (f := (· + a)))
    have hu : ∀ x ∈ G, x ≤ 12 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have := hb y hy
      omega
    rw [← hg]
    exact (ha.eq_or_eq_of_five_le_card_of_le_twelve hn hu).imp
      (fun h ↦ by rw [h]) (fun h ↦ by rw [h])
  · have aux (G : Finset ℕ) (h : IsAdmissible G ∧ 5 ≤ #G ∧ ∀ x ∈ G, x ≤ 12) :
        IsAdmissible (G.image (· + a)) ∧ 5 ≤ #(G.image (· + a)) ∧
          ∀ x ∈ G.image (· + a), a ≤ x ∧ x ≤ a + 12 := by
      rw [isAdmissible_image_add_right_iff, card_image_of_injective _ (add_left_injective a)]
      refine ⟨h.1, h.2.1, fun x hx ↦ ?_⟩
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have := h.2.2 y hy
      omega
    rintro (rfl | rfl)
    · exact aux _ ⟨isAdmissible_zero_two_six_eight_twelve, by decide +kernel⟩
    · exact aux _ (by decide +kernel)

/-- An admissible set with at least five elements spans at least twelve units. -/
theorem IsAdmissible.exists_add_twelve_le {H : Finset ℕ} (hH : IsAdmissible H)
    (hc : 5 ≤ #H) : ∃ a ∈ H, ∃ b ∈ H, a + 12 ≤ b := by
  have hn : H.Nonempty := card_pos.mp (by omega)
  let a := H.min' hn
  refine ⟨a, min'_mem _ _, ?_⟩
  by_contra! h
  have he := (H.isAdmissible_in_twelve_iff a).mp
    ⟨hH, hc, fun x hx ↦ ⟨min'_le _ x hx, (h x hx).le⟩⟩
  have hm : 12 + a ∈ H := by
    rcases he with he | he <;> rw [he] <;> exact mem_image_of_mem _ (by decide)
  exact (h _ hm).ne (Nat.add_comm _ _)

/-! ### Examples -/

/-- The residue classes missed by the `105`-element set at the first six primes: `1` modulo `2`,
`2` modulo `3`, `1` modulo `5`, `4` modulo `7`, `7` modulo `11` and `6` modulo `13`. -/
example : ∀ h ∈ maynardTuple, h % 2 ≠ 1 ∧ h % 3 ≠ 2 ∧ h % 5 ≠ 1 ∧ h % 7 ≠ 4 ∧ h % 11 ≠ 7 ∧
    h % 13 ≠ 6 := by decide +kernel

/-- Membership in the explicit set is decided from `maynardTuple_def`: `12` belongs to it and
`2` does not. -/
example : 12 ∈ maynardTuple ∧ 2 ∉ maynardTuple := by
  rw [maynardTuple_def]
  decide +kernel

/-- `{0, 2, 4, 6, 8}` has diameter `8` but is not admissible. -/
example : ¬IsAdmissible {0, 2, 4, 6, 8} := by decide +kernel

/-- The first five primes above `5`, `{7, 11, 13, 17, 19}`, are admissible: the case `k = 5`. -/
example : IsAdmissible {7, 11, 13, 17, 19} := by decide +kernel

end TauCeti.SieveMaynard
