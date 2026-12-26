/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Discrepancy.SetSystem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.OfFn
import TauCeti.Analysis.Polynomial.Fourier
import TauCeti.Analysis.Complex.Polynomial.PowSumAverage
import TauCeti.Data.Fin.Extend
import TauCeti.Data.Nat.ProgressionSum
import TauCeti.Data.Nat.Sqrt

/-!
# The arithmetic progressions in an interval

For a natural number `n`, the family `TauCeti.arithProg n` of arithmetic progressions in
`{0, ..., n - 1}` is indexed by triples `(a, d, ℓ)` with `a < n`, `d < n` and `ℓ ≤ n`: the set of
the triple is the set of points `x < n` of the form `a + k * d` with `k < ℓ`. With `d = 0` the set
of a triple is a single point or empty. For `n = 0` the index type is empty. For `n ≠ 0` the
sets of the family are exactly the arithmetic progressions contained in `{0, ..., n - 1}`: a
progression there with positive difference and at least two terms has difference below `n` and at
most `n` terms, and one with difference `0` and at least one term is a single point.

Roth's theorem gives a lower bound of order `n ^ (1 / 4)` for the discrepancy of this family; this
file proves it with the constant `1 / 8`. Fix a
colouring `χ`, let `F = ∑ x < n, χ x X ^ x`, and for `L = ⌊√n⌋ / 2 + 1` and `1 ≤ d ≤ 4 L - 1` let
`G_d = ∑ k < L, X ^ (k d)`. The coefficient of `X ^ m` in `F * G_d` is the signed colouring sum
of `χ` over a set of the family, and its absolute value is the imbalance of `χ` on that set.
Parseval's identity on the unit circle and Dirichlet's approximation theorem
give `L ^ 2 n / 4 ≤ ∑_d ∑_m (coefficient of X ^ m in F * G_d) ^ 2`, and the number of nonzero
terms is at most `2 n (4 L - 1)`, so for `0 < n` some set has imbalance at least
`n ^ (1 / 4) / 8`. For `n = 0` the family is empty and has discrepancy `0`.

## Main definitions

* `TauCeti.arithProg n`: the family of arithmetic progressions in `{0, ..., n - 1}`.

## Main statements

* `TauCeti.mem_arithProg`: membership in a set of the family.
* `TauCeti.arithProg_length_one`, `TauCeti.arithProg_length_zero`: a triple of length `1` gives a
  single point, and a triple of length `0` gives the empty set.
* `TauCeti.arithProg_step_zero`: a triple of difference `0` gives the empty set for length `0`
  and a single point otherwise.
* `TauCeti.image_val_arithProg_of_pos` gives the exact cutoff for a positive step.
* `TauCeti.mem_range_arithProg_iff` characterizes the sets in the family as progressions
  of positive step and length equal to the cardinality of the set when `0 < n`.
* `TauCeti.map_valEmbedding_arithProg`: when all its terms are below `n`, a triple `(a, d, ℓ)`
  gives the progression `a + k * d`, `k < ℓ`.
* `TauCeti.exists_le_map_valEmbedding_arithProg_eq_image`: every set of the family is an
  arithmetic progression with the start and difference of its triple.
* `TauCeti.exists_map_valEmbedding_arithProg_eq_image`: for `n ≠ 0`, every arithmetic progression
  contained in `{0, ..., n - 1}` is a set of the family.
* `TauCeti.mem_range_arithProg_iff_exists_map_valEmbedding`: for `n ≠ 0`, the sets of the
  family are exactly the arithmetic progressions contained in `{0, ..., n - 1}`.
* `TauCeti.sum_arithProg_eq_sum_range`: for a positive difference, the sum over the progression
  of `(a, d, ℓ)` is a sum over `k < ℓ`.
* `TauCeti.one_le_setSystemDisc_arithProg`: for `0 < n` the discrepancy of the family is at
  least `1`.
* `TauCeti.rpow_div_eight_le_setSystemDisc_arithProg`: Roth's lower bound
  `n ^ (1 / 4) / 8 ≤ setSystemDisc (arithProg n)`.
* `TauCeti.exists_rpow_div_eight_le_abs_sum_range` gives a nonempty progression of positive
  step witnessing Roth's bound for each colouring when `0 < n`.

## References

* J. Fox, M. W. Xu and Y. Zhou, *Discrepancy in modular arithmetic progressions*,
  arXiv:2104.03929v1 (2021), §1, p. 1 (statement of Roth's bound).
* L. Li and A. Nikolov, *Discrepancy of arithmetic progressions in boxes and convex bodies*,
  arXiv:2504.12598v2 (2026), §1, p. 2 (statement of Roth's bound).
* K. F. Roth, *Remark concerning integer sequences*, Acta Arith. 9 (1964), 257-260; attributed,
  not consulted.
-/

public section

namespace TauCeti

open Finset

/-- The arithmetic progressions in `{0, ..., n - 1}`: for a start `a < n`, a difference `d < n`
and a length `ℓ ≤ n`, the set of the points `x < n` of the form `a + k * d` with `k < ℓ`. -/
def arithProg (n : ℕ) (p : Fin n × Fin n × Fin (n + 1)) : Finset (Fin n) :=
  univ.filter fun x : Fin n => ∃ k ∈ range p.2.2, (x : ℕ) = p.1 + k * p.2.1

/-- Unfolding the arithmetic progression of an index triple. -/
theorem arithProg_def (n : ℕ) (p : Fin n × Fin n × Fin (n + 1)) :
    arithProg n p = univ.filter fun x : Fin n => ∃ k ∈ range p.2.2, (x : ℕ) = p.1 + k * p.2.1 :=
  (rfl)

/-- A point `x` lies in the arithmetic progression of the triple `p = (a, d, ℓ)` exactly when
`x = a + k * d` for some `k < ℓ`. -/
@[simp]
theorem mem_arithProg {n : ℕ} {p : Fin n × Fin n × Fin (n + 1)} {x : Fin n} :
    x ∈ arithProg n p ↔ ∃ k < (p.2.2 : ℕ), (x : ℕ) = p.1 + k * p.2.1 := by
  simp [arithProg_def]

/-- The arithmetic progression of length `1` with start `a` is the single point `a`. -/
@[simp]
theorem arithProg_length_one {n : ℕ} (a d : Fin n) : arithProg n (a, d, 1) = {a} := by
  have h1 : 1 < n + 1 := Nat.succ_lt_succ a.pos
  ext x
  simp [Fin.ext_iff, Nat.mod_eq_of_lt h1]

/-- The arithmetic progression of length `0` is empty. -/
@[simp]
theorem arithProg_length_zero {n : ℕ} (a d : Fin n) : arithProg n (a, d, 0) = ∅ := by
  ext x
  simp

/-- The arithmetic progression of difference `0` with start `a` is empty for length `0` and the
single point `a` for every positive length. -/
@[simp]
theorem arithProg_step_zero {n : ℕ} [NeZero n] (a : Fin n) (ℓ : Fin (n + 1)) :
    arithProg n (a, 0, ℓ) = if ℓ = 0 then ∅ else {a} := by
  split_ifs with h
  · rw [h, arithProg_length_zero]
  have hℓ : (ℓ : ℕ) ≠ 0 := fun h' ↦ h (Fin.ext h')
  ext x
  simp only [mem_arithProg, Fin.val_zero, mul_zero, add_zero, mem_singleton, Fin.ext_iff]
  exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨0, Nat.pos_of_ne_zero hℓ, hx⟩⟩

/-- A positive-step progression stops at the earlier of the prescribed length and the first
index whose term lies outside the interval. -/
theorem image_val_arithProg_of_pos {n : ℕ} (a d : Fin n) (ℓ : Fin (n + 1)) (hd : 0 < d.val) :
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
theorem mem_range_arithProg_iff {n : ℕ} {s : Finset (Fin n)} :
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
/-- If all the terms `a + k * d` with `k < ℓ` of the triple `p = (a, d, ℓ)` are below `n`, then
the values of the points of the progression of `p` are exactly these terms. -/
theorem map_valEmbedding_arithProg {n : ℕ} (p : Fin n × Fin n × Fin (n + 1))
    (h : ∀ k < (p.2.2 : ℕ), (p.1 : ℕ) + k * p.2.1 < n) :
    (arithProg n p).map Fin.valEmbedding =
      (range p.2.2).image fun k ↦ (p.1 : ℕ) + k * p.2.1 := by
  ext y
  simp only [mem_map, mem_arithProg, Fin.valEmbedding_apply, mem_image, mem_range]
  constructor
  · rintro ⟨x, ⟨k, hk, hx⟩, rfl⟩
    exact ⟨k, hk, hx.symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨_, h k hk⟩, ⟨k, hk, rfl⟩, rfl⟩

/-- Every set of `arithProg n` is an arithmetic progression: for the triple `p = (a, d, ℓ)`, the
values of its points are the terms `a + k * d` with `k < m`, for some `m ≤ ℓ`. -/
theorem exists_le_map_valEmbedding_arithProg_eq_image {n : ℕ} (p : Fin n × Fin n × Fin (n + 1)) :
    ∃ m ≤ (p.2.2 : ℕ), (arithProg n p).map Fin.valEmbedding =
      (range m).image fun k ↦ (p.1 : ℕ) + k * p.2.1 := by
  classical
  -- The terms below `n` with index below `ℓ` form an initial segment, of length `m`.
  let P : ℕ → Prop := fun k ↦ k < p.2.2 ∧ (p.1 : ℕ) + k * p.2.1 < n
  have hP : ∀ {j k}, j ≤ k → P k → P j := fun hjk hk ↦
    ⟨hjk.trans_lt hk.1, lt_of_le_of_lt (by gcongr) hk.2⟩
  have hex : ∃ k, ¬P k := ⟨p.2.2, fun h ↦ lt_irrefl _ h.1⟩
  have hlt : ∀ k, k < Nat.find hex ↔ P k := fun k ↦ by
    rw [Nat.lt_find_iff]
    exact ⟨fun h ↦ not_not.1 (h k le_rfl), fun h j hj ↦ not_not.2 (hP hj h)⟩
  refine ⟨Nat.find hex, Nat.find_min' hex fun h ↦ lt_irrefl _ h.1, ?_⟩
  ext y
  simp only [mem_map, mem_arithProg, Fin.valEmbedding_apply, mem_image, mem_range, hlt]
  constructor
  · rintro ⟨x, ⟨k, hk, hx⟩, rfl⟩
    exact ⟨k, ⟨hk, hx ▸ x.isLt⟩, hx.symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨_, hk.2⟩, ⟨k, hk.1, rfl⟩, rfl⟩

/-- Every arithmetic progression contained in `{0, ..., n - 1}` is a set of `arithProg n`: if all
the terms `a + k * d` with `k < m` are below `n`, they are the values of the points of a set of
the family. For `n = 0` the family is empty, so `n ≠ 0` is assumed. -/
theorem exists_map_valEmbedding_arithProg_eq_image {n : ℕ} [NeZero n] {a d m : ℕ}
    (h : ∀ k < m, a + k * d < n) :
    ∃ p, (arithProg n p).map Fin.valEmbedding = (range m).image fun k ↦ a + k * d := by
  rcases m with _ | _ | m
  · exact ⟨(0, 0, 0), by simp⟩
  · -- One term: the progression of difference `0` with one term.
    refine ⟨(⟨a, by simpa using h 0 one_pos⟩, 0, 1), ?_⟩
    rw [arithProg_length_one]
    simp
  · -- At least two terms: the start, the difference and the length are all at most `n`.
    have h1 := h 1 (by omega)
    have hm := h (m + 1) (by omega)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨(⟨a, by simpa using h1⟩, 0, 1), ?_⟩
      simp only [mul_zero, add_zero]
      rw [arithProg_length_one, image_const nonempty_range_add_one]
      simp
    have hmn : m + 2 < n + 1 := by nlinarith
    exact ⟨(⟨a, by omega⟩, ⟨d, by omega⟩, ⟨m + 2, hmn⟩),
      map_valEmbedding_arithProg _ fun k hk ↦ h k hk⟩

/-- The sets of `arithProg n`, for `n ≠ 0`, are exactly the arithmetic progressions contained in
`{0, ..., n - 1}`: the sets whose points have as values the terms `a + k * d` with `k < m`, for
some natural numbers `a`, `d` and `m`. -/
theorem mem_range_arithProg_iff_exists_map_valEmbedding {n : ℕ} [NeZero n]
    {s : Finset (Fin n)} :
    s ∈ Set.range (arithProg n) ↔
      ∃ a d m : ℕ, s.map Fin.valEmbedding = (range m).image fun k ↦ a + k * d := by
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨m, -, hm⟩ := exists_le_map_valEmbedding_arithProg_eq_image p
    exact ⟨_, _, m, hm⟩
  · rintro ⟨a, d, m, hs⟩
    have h : ∀ k < m, a + k * d < n := fun k hk ↦ by
      obtain ⟨x, -, hx⟩ := mem_map.1 (hs ▸ mem_image_of_mem (fun k ↦ a + k * d) (mem_range.2 hk))
      exact hx ▸ x.isLt
    obtain ⟨p, hp⟩ := exists_map_valEmbedding_arithProg_eq_image h
    exact ⟨p, map_injective Fin.valEmbedding (hp.trans hs.symm)⟩

/-- For `0 < n`, the discrepancy of the arithmetic progressions in `{0, ..., n - 1}` is at least
`1`: every colouring has imbalance `1` on a single point. -/
theorem one_le_setSystemDisc_arithProg {n : ℕ} (hn : 0 < n) :
    1 ≤ setSystemDisc (arithProg n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (le_setSystemDisc_iff _).2 fun x ↦ ⟨(⟨0, hn⟩, ⟨0, hn⟩, 1), ?_⟩
  rw [arithProg_length_one, sum_singleton, abs_unit_intCast]

open Polynomial

variable {M : Type*} [AddCommMonoid M]

/-- For a positive difference, the sum of `f` over the progression of `(a, d, ℓ)` is the sum of
the extension of `f` by `0` to `ℕ` over the points `a + k * d` with `k < ℓ`. -/
theorem sum_arithProg_eq_sum_range {n : ℕ} (f : Fin n → M)
    (p : Fin n × Fin n × Fin (n + 1)) (hd : 0 < (p.2.1 : ℕ)) :
    ∑ v ∈ arithProg n p, f v =
      ∑ k ∈ range p.2.2, Function.extend Fin.val f 0 (p.1 + k * p.2.1) := by
  rw [← sum_filter_of_ne (p := fun k ↦ (p.1 : ℕ) + k * p.2.1 < n) fun k _ hk ↦
    not_le.1 fun h ↦ hk (Fin.extend_val_apply_of_le f 0 h)]
  symm
  refine sum_bij (fun k hk ↦ ⟨p.1 + k * p.2.1, (mem_filter.1 hk).2⟩) (fun k hk ↦ ?_)
    (fun k₁ _ k₂ _ h ↦ ?_) (fun x hx ↦ ?_) (fun k hk ↦
      Fin.val_injective.extend_apply f 0 ⟨_, (mem_filter.1 hk).2⟩)
  · exact mem_arithProg.2 ⟨k, mem_range.1 (mem_filter.1 hk).1, rfl⟩
  · exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel (Fin.ext_iff.1 h))
  · obtain ⟨k, hk, hx⟩ := mem_arithProg.1 hx
    exact ⟨k, mem_filter.2 ⟨mem_range.2 hk, by rw [← hx]; exact x.isLt⟩, Fin.ext hx.symm⟩

/-- For `0 < n` and a positive step `d`, the sum of the extension of `f` by `0` over the points
`a + k * d` with `k < ℓ` is the sum of `f` over a set of `arithProg n`. -/
private theorem exists_sum_arithProg_eq_sum_range {n : ℕ} (hn : 0 < n) (f : Fin n → M) {d : ℕ}
    (hd : 0 < d) (a ℓ : ℕ) :
    ∃ p, ∑ v ∈ arithProg n p, f v = ∑ k ∈ range ℓ, Function.extend Fin.val f 0 (a + k * d) := by
  have hzero : ∀ k, n ≤ a + k * d → Function.extend Fin.val f 0 (a + k * d) = 0 :=
    fun k h ↦ Fin.extend_val_apply_of_le f 0 h
  by_cases ha : n ≤ a
  · refine ⟨(⟨0, hn⟩, ⟨0, hn⟩, 0), ?_⟩
    rw [arithProg_length_zero, sum_empty]
    exact (sum_eq_zero fun k _ ↦ hzero k (ha.trans (Nat.le_add_right a _))).symm
  have ha' : a < n := not_le.1 ha
  by_cases hdn : d < n
  · refine ⟨(⟨a, ha'⟩, ⟨d, hdn⟩, ⟨min ℓ n, by omega⟩), ?_⟩
    rw [sum_arithProg_eq_sum_range f _ hd]
    dsimp only
    refine sum_subset (fun k hk ↦ mem_range.2 ((mem_range.1 hk).trans_le (min_le_left _ _)))
      fun k hk hk' ↦ hzero k ?_
    have hnk : n ≤ k := by
      have := mem_range.1 hk
      have := mem_range.not.1 hk'
      omega
    exact (hnk.trans (Nat.le_mul_of_pos_right k hd)).trans (Nat.le_add_left _ _)
  rcases ℓ with _ | ℓ
  · exact ⟨(⟨0, hn⟩, ⟨0, hn⟩, 0), by simp⟩
  refine ⟨(⟨a, ha'⟩, ⟨0, hn⟩, 1), ?_⟩
  have hnd : n ≤ d := not_lt.1 hdn
  rw [arithProg_length_one, sum_singleton, sum_range_succ', zero_mul, add_zero,
    sum_eq_zero fun k _ ↦ hzero (k + 1) ?_, zero_add]
  · exact (Fin.val_injective.extend_apply f 0 ⟨a, ha'⟩).symm
  · exact (hnd.trans (Nat.le_mul_of_pos_left d k.succ_pos)).trans (Nat.le_add_left _ _)

/-- For `0 < n` and `0 < d`, the sum `∑ k < L, f (m - k * d)` of the extension of `f` by `0`,
over the terms with `k * d ≤ m`, is the sum of `f` over a set of `arithProg n`. -/
private theorem exists_sum_arithProg_eq {n : ℕ} (hn : 0 < n) (f : Fin n → M) (L : ℕ) {d : ℕ}
    (hd : 0 < d) (m : ℕ) :
    ∃ p, ∑ v ∈ arithProg n p, f v = ∑ k ∈ range L,
      if k * d ≤ m then Function.extend Fin.val f 0 (m - k * d) else 0 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨(⟨0, hn⟩, ⟨0, hn⟩, 0), by simp⟩
  set k₁ := min (L - 1) (m / d)
  have hk₁d : k₁ * d ≤ m :=
    (Nat.mul_le_mul_right d (min_le_right _ _)).trans (Nat.div_mul_le_self m d)
  have hk₁L : k₁ + 1 ≤ L := by omega
  have hmq : m < (m / d + 1) * d := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ m hd
  have hzero : ∀ k ∈ range L, k ∉ range (k₁ + 1) → ¬k * d ≤ m := fun k hk hk' h ↦ by
    have hqk : m / d + 1 ≤ k := by
      have := mem_range.1 hk
      have := mem_range.not.1 hk'
      omega
    exact lt_irrefl m (hmq.trans_le ((Nat.mul_le_mul_right d hqk).trans h))
  have hsplit : (∑ k ∈ range L, if k * d ≤ m then Function.extend Fin.val f 0 (m - k * d) else 0) =
      ∑ k ∈ range (k₁ + 1), Function.extend Fin.val f 0 (m - k * d) := by
    refine (sum_subset (fun k hk ↦ mem_range.2 ((mem_range.1 hk).trans_le hk₁L))
      fun k hk hk' ↦ ite_eq_right (hzero k hk hk')).symm.trans
      (sum_congr rfl fun k hk ↦ ite_eq_left ?_)
    have hk : k ≤ k₁ := Nat.lt_succ_iff.1 (mem_range.1 hk)
    exact (Nat.mul_le_mul_right d hk).trans hk₁d
  rw [hsplit, ← sum_range_reflect (fun k ↦ Function.extend Fin.val f 0 (m - k * d))]
  obtain ⟨p, hp⟩ := exists_sum_arithProg_eq_sum_range hn f hd (m - k₁ * d) (k₁ + 1)
  refine ⟨p, hp.trans (sum_congr rfl fun j hj ↦ congrArg (Function.extend Fin.val f 0) ?_)⟩
  have hj : j ≤ k₁ := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hjd : j * d ≤ k₁ * d := Nat.mul_le_mul_right d hj
  rw [Nat.add_sub_cancel, Nat.sub_mul]
  omega

/-- The Fourier step of Roth's theorem: if every set of `arithProg n` has imbalance at most `c`
under the real weights `f`, then
`L ^ 2 / 4 * ∑ v, f v ^ 2 ≤ c ^ 2 * ∑_{1 ≤ d ≤ 4 L - 1} (n + (L - 1) d)`. -/
private theorem sq_div_four_mul_le {n L : ℕ} (f : Fin n → ℝ) {c : ℝ}
    (hc : ∀ p, |∑ v ∈ arithProg n p, f v| ≤ c) :
    (L : ℝ) ^ 2 / 4 * ∑ v, f v ^ 2 ≤
      c ^ 2 * ∑ i ∈ range (4 * L - 1), ((n + (L - 1) * (i + 1) : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [univ_eq_empty, sum_empty, mul_zero]
    positivity
  set F : ℂ[X] := ofFn n fun v ↦ (f v : ℂ) with hF
  set G : ℕ → ℂ[X] := fun d ↦ ∑ k ∈ range L, X ^ (k * d) with hG
  have hnorm : ∀ r : ℝ, ‖(r : ℂ)‖ ^ 2 = r ^ 2 := fun r ↦ by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hFc : ∀ y, F.coeff y = Function.extend Fin.val f 0 y := by
    intro y
    rcases lt_or_ge y n with h | h
    · rw [hF, ofFn_coeff_eq_val_of_lt _ h, Fin.val_injective.extend_apply f 0 ⟨y, h⟩]
    · rw [hF, ofFn_coeff_eq_zero_of_ge _ h, Fin.extend_val_apply_of_le f 0 h, Pi.zero_apply,
        Complex.ofReal_zero]
  have hPc : ∀ d m, (F * G d).coeff m =
      ((∑ k ∈ range L,
        if k * d ≤ m then Function.extend Fin.val f 0 (m - k * d) else 0 : ℝ) : ℂ) := by
    intro d m
    simp only [hG, mul_sum, finsetSum_coeff, Complex.ofReal_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [coeff_mul_X_pow', hFc]
    split_ifs <;> simp
  have hvanish : ∀ d m, n + (L - 1) * d ≤ m → (F * G d).coeff m = 0 := by
    intro d m hm
    rw [hPc, sum_eq_zero fun k hk ↦ ?_, Complex.ofReal_zero]
    split_ifs with hkm
    · have : k * d ≤ (L - 1) * d := Nat.mul_le_mul_right d (by have := mem_range.1 hk; omega)
      exact Fin.extend_val_apply_of_le f 0 (by omega)
    · rfl
  have hupper : ∀ i ∈ range (4 * L - 1), Real.circleAverage
      (fun z ↦ ‖(F * G (i + 1)).eval z‖ ^ 2) 0 1 ≤ c ^ 2 * ((n + (L - 1) * (i + 1) : ℕ) : ℝ) := by
    intro i _
    rw [← sum_range_sq_norm_coeff_eq_circleAverage _ (hvanish (i + 1))]
    calc _ ≤ ∑ m ∈ range (n + (L - 1) * (i + 1)), c ^ 2 := sum_le_sum fun m _ ↦ by
          obtain ⟨p, hp⟩ := exists_sum_arithProg_eq hn f L i.succ_pos m
          rw [hPc, hnorm, ← hp, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hc p) 2
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  have hF2 : Real.circleAverage (fun z ↦ ‖F.eval z‖ ^ 2) 0 1 = ∑ v, f v ^ 2 := by
    rw [← sum_range_sq_norm_coeff_eq_circleAverage F (N := n) fun i hi ↦ by
      rw [hFc, Fin.extend_val_apply_of_le f 0 hi, Pi.zero_apply, Complex.ofReal_zero],
      ← Fin.sum_univ_eq_sum_range (fun y ↦ ‖F.coeff y‖ ^ 2) n]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [hFc, hnorm, Fin.val_injective.extend_apply]
  have hlower := sq_div_four_mul_circleAverage_le_sum_circleAverage F L
  rw [hF2] at hlower
  refine hlower.trans ((sum_le_sum hupper).trans_eq ?_)
  rw [mul_sum]

/-- The counting bound of Roth's proof: the sum of `n + (L - 1) (i + 1)` over `i < 4 L - 1` is at
most `2 n (4 L - 1)` when `2 L (L - 1) ≤ n`. -/
private theorem sum_range_add_mul_succ_le {n L : ℕ} (h : 2 * L * (L - 1) ≤ n) :
    ∑ i ∈ range (4 * L - 1), (n + (L - 1) * (i + 1)) ≤ 2 * n * (4 * L - 1) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  have hsum := Nat.sum_range_add_mul_succ_mul_two n (L - 1) (4 * L - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 4 * L)] at hsum
  nlinarith [Nat.mul_le_mul_left (4 * L - 1) h]

/-- Roth's lower bound: for every `n`, the discrepancy of the arithmetic progressions in
`{0, ..., n - 1}` is at least `n ^ (1 / 4) / 8`. -/
theorem rpow_div_eight_le_setSystemDisc_arithProg (n : ℕ) :
    (n : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ setSystemDisc (arithProg n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow]
  set c := (n : ℝ) ^ ((1 : ℝ) / 4) / 8 with hc
  have hc4 : c ^ 4 = n / 4096 := by
    rw [hc, div_pow, one_div, ← Nat.cast_ofNat (R := ℝ) (n := 4),
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by norm_num)]
    norm_num
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hsmall : n < 4096
  · refine le_trans ?_ (one_le_setSystemDisc_arithProg hn)
    have : c ^ 4 ≤ 1 ^ 4 := by
      rw [hc4, one_pow, div_le_one (by norm_num)]
      exact_mod_cast hsmall.le
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) this
  obtain ⟨L, hLL, hnL⟩ : ∃ L, 2 * L * (L - 1) ≤ n ∧ n < 4 * L ^ 2 :=
    ⟨Nat.sqrt n / 2 + 1, by simpa using Nat.two_mul_sqrt_div_two_add_one_mul_le n,
      Nat.lt_four_mul_sqrt_div_two_add_one_sq n⟩
  have hL1 : 1 ≤ L := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hnL
  have : Nonempty (Fin n × Fin n × Fin (n + 1)) := ⟨(⟨0, hn⟩, ⟨0, hn⟩, 0)⟩
  rw [le_setSystemDisc_iff]
  intro x
  by_contra hx
  simp only [not_exists, not_le] at hx
  have hx2 : ∑ v, ((x v : ℤ) : ℝ) ^ 2 = n := by
    calc ∑ v, ((x v : ℤ) : ℝ) ^ 2 = ∑ _v : Fin n, (1 : ℝ) :=
          sum_congr rfl fun v _ ↦ by rw [← sq_abs, abs_unit_intCast, one_pow]
      _ = n := by simp
  have hcore := sq_div_four_mul_le (L := L) (fun v ↦ ((x v : ℤ) : ℝ)) fun p ↦ (hx p).le
  rw [hx2] at hcore
  have hcount : (∑ i ∈ range (4 * L - 1), ((n + (L - 1) * (i + 1) : ℕ) : ℝ)) ≤
      2 * n * (4 * L - 1) := by
    have := (Nat.cast_le (α := ℝ)).2 (sum_range_add_mul_succ_le hLL)
    rw [Nat.cast_sum] at this
    refine this.trans_eq ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    norm_num
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hnLR : (n : ℝ) < 4 * L ^ 2 := by exact_mod_cast hnL
  have h1 : (L : ℝ) ^ 2 ≤ 8 * c ^ 2 * (4 * L - 1) := by
    have h := hcore.trans (mul_le_mul_of_nonneg_left hcount (sq_nonneg c))
    have h' : (L : ℝ) ^ 2 / 4 * n ≤ (8 * c ^ 2 * (4 * L - 1)) / 4 * n := by linarith
    have := le_of_mul_le_mul_right h' hnR
    linarith
  have h2 : (L : ℝ) ≤ 32 * c ^ 2 := by nlinarith [sq_nonneg c]
  have h3 : (L : ℝ) ^ 2 ≤ 1024 * c ^ 4 := by nlinarith
  rw [hc4] at h3
  nlinarith

/-- Roth's lower bound on an initial interval, witnessed by a nonempty progression with
positive step and all terms below `n`. -/
theorem exists_rpow_div_eight_le_abs_sum_range {n : ℕ} (hn : 0 < n) (χ : ℕ → ℤˣ) :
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
