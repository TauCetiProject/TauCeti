/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Discrepancy.ArithmeticProgression

/-!
# Roth's discrepancy bound with an explicit progression

The triples indexing `arithProg n` can have zero step or run past the end of the interval.
`TauCeti.mem_range_arithProg_iff` identifies the sets they represent with ordinary arithmetic
progressions of positive step, with length equal to the cardinality of the set.

`TauCeti.exists_rpow_div_eight_le_abs_sum_range` consequently gives Roth's lower bound for
a colouring of the naturals with a start, positive step and positive length for which every
term lies below `n`. The bound and constant are those of
`TauCeti.rpow_div_eight_le_setSystemDisc_arithProg`.
-/

public section

namespace TauCeti

open Finset

variable {n : ℕ}

/-- A positive-step progression stops at the earlier of the prescribed length and the first
index whose term lies outside the interval. -/
theorem image_val_arithProg_of_pos (a d : Fin n) (ℓ : Fin (n + 1)) (hd : 0 < d.val) :
    (arithProg n (a, d, ℓ)).image Fin.val =
      (range (min ℓ.val ((n - 1 - a.val) / d.val + 1))).image (fun k ↦ a.val + k * d.val) := by
  have hcut (k : ℕ) : k < (n - 1 - a.val) / d.val + 1 ↔ a.val + k * d.val < n := by
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd]
    omega
  ext m
  constructor
  · intro hm
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
    obtain ⟨k, hk, h⟩ := mem_arithProg.mp hx
    exact mem_image.mpr ⟨k, mem_range.mpr (lt_min hk ((hcut k).mpr (h ▸ x.isLt))), h.symm⟩
  · intro hm
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
    obtain ⟨hℓ, hn⟩ := lt_min_iff.mp (mem_range.mp hk)
    exact mem_image.mpr ⟨⟨_, (hcut k).mp hn⟩, mem_arithProg.mpr ⟨k, hℓ, rfl⟩, rfl⟩

/-- The family contains exactly the arithmetic progressions in the interval when `n > 0`,
including the empty set and singletons. At `n = 0` even the index type is empty. -/
theorem mem_range_arithProg_iff {s : Finset (Fin n)} :
    s ∈ Set.range (arithProg n) ↔ 0 < n ∧ ∃ a d : ℕ, 0 < d ∧
      s.image Fin.val = (range s.card).image (fun k ↦ a + k * d) := by
  constructor
  · rintro ⟨⟨a, d, ℓ⟩, rfl⟩
    refine ⟨a.pos, ?_⟩
    have : NeZero n := ⟨a.pos.ne'⟩
    rcases Nat.eq_zero_or_pos d.val with hd | hd
    · obtain rfl : d = 0 := Fin.ext hd
      refine ⟨a.val, 1, one_pos, ?_⟩
      rw [arithProg_step_zero]
      split <;> simp
    refine ⟨a.val, d.val, hd, ?_⟩
    have he := image_val_arithProg_of_pos a d ℓ hd
    have hc := congrArg Finset.card he
    have hi : Function.Injective (fun k : ℕ ↦ a.val + k * d.val) :=
      (add_right_injective a.val).comp (mul_left_injective₀ hd.ne')
    rw [card_image_of_injective _ Fin.val_injective, card_image_of_injective _ hi,
      card_range] at hc
    rw [hc, he]
  · rintro ⟨hn, a, d, _, hs⟩
    have : NeZero n := ⟨hn.ne'⟩
    by_cases h0 : s.card = 0
    · exact ⟨(0, 0, 0), by simp [card_eq_zero.mp h0]⟩
    by_cases h1 : s.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
      exact ⟨(x, 0, 1), arithProg_length_one _ _⟩
    have hlt : a + d < n := by
      have hb : ∀ m ∈ s.image Fin.val, m < n := forall_mem_image.mpr fun x _ ↦ x.isLt
      rw [hs, forall_mem_image] at hb
      simpa using hb (mem_range.mpr (by omega : 1 < s.card))
    have hc : s.card ≤ n := by simpa using card_le_univ s
    refine ⟨(⟨a, by omega⟩, ⟨d, by omega⟩, ⟨s.card, by omega⟩), ?_⟩
    ext x
    rw [mem_arithProg, ← Fin.val_injective.mem_finset_image, hs]
    simp [eq_comm]

/-- Roth's lower bound on an initial interval, witnessed by a nonempty progression with
positive step and all terms below `n`. -/
theorem exists_rpow_div_eight_le_abs_sum_range (hn : 0 < n) (χ : ℕ → ℤˣ) :
    ∃ a d ℓ : ℕ, 0 < d ∧ 0 < ℓ ∧ (∀ k < ℓ, a + k * d < n) ∧
      (n : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ |∑ k ∈ range ℓ, ((χ (a + k * d) : ℤ) : ℝ)| := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨p, hp⟩ := (le_setSystemDisc_iff _).mp
    (rpow_div_eight_le_setSystemDisc_arithProg n) (fun x ↦ χ x.val)
  obtain ⟨_, a, d, hd, he⟩ := mem_range_arithProg_iff.mp (Set.mem_range_self p)
  refine ⟨a, d, (arithProg n p).card, hd, ?_, ?_, ?_⟩
  · by_contra! h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h), sum_empty, abs_zero] at hp
    exact hp.not_gt (by positivity)
  · intro k hk
    have hb : ∀ m ∈ (arithProg n p).image Fin.val, m < n :=
      forall_mem_image.mpr fun x _ ↦ x.isLt
    rw [he, forall_mem_image] at hb
    exact hb (mem_range.mpr hk)
  · have hi : Function.Injective (fun k : ℕ ↦ a + k * d) :=
      (add_right_injective a).comp (mul_left_injective₀ hd.ne')
    have hsum := sum_image (f := fun m ↦ ((χ m : ℤ) : ℝ))
      (s := arithProg n p) Fin.val_injective.injOn
    rw [he, sum_image hi.injOn] at hsum
    rwa [hsum]

end TauCeti
