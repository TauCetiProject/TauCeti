/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Rect.Partitions
import TauCeti.Combinatorics.Young.OfRowLens
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Young diagrams from column counts

A weight of `GL_n` is often given by its column counts: `c h` columns of height `h` for
`0 < h < n`. The Young diagram `YoungDiagram.ofColCounts n c` has these columns, sorted by
decreasing height; its row `i` has length `∑ h ∈ Ioo i n, c h`, the number of columns higher than
`i`.

In the rectangle with `n` rows and as many columns as the diagram, the complement of the diagram
of `c`, turned by a half-turn, is the diagram of the reflected counts `h ↦ c (n - h)`: a column
of height `h` leaves a column of height `n - h`.

## Main definitions

* `YoungDiagram.ofColCounts n c`: the Young diagram with `c h` columns of height `h`,
  `0 < h < n`.

## Main results

* `YoungDiagram.rowLen_ofColCounts`: its row lengths are `∑ h ∈ Ioo i n, c h`.
* `YoungDiagram.colLen_zero_ofColCounts_lt`: it has fewer than `n` rows.
* `YoungDiagram.colLen_zero_ofColCounts_le`, `YoungDiagram.card_ofColCounts_le`: bounds on its
  rows and cells from vanishing and bounded column counts.
* `YoungDiagram.card_filter_colLen_ofColCounts_eq`, `YoungDiagram.prod_colLen_ofColCounts`: the
  number of columns of height `p` is `c p`, and a product over columns groups by height.
* `YoungDiagram.rowLen_ofColCounts_add`: adding column counts adds the rows.
* `YoungDiagram.rectComplement_ofColCounts`: the half-turned complement of the diagram of `c` is
  the diagram of `h ↦ c (n - h)`.
-/

public section

open Finset

namespace YoungDiagram

/-- The Young diagram with `c h` columns of height `h` for `0 < h < n`, sorted by decreasing
height (the values of `c` at other heights are ignored). Its row `i` has length
`∑ h ∈ Ioo i n, c h`. -/
def ofColCounts (n : ℕ) (c : ℕ → ℕ) : YoungDiagram :=
  ofRowLensFin (n := n) (fun i ↦ ∑ h ∈ Ioo (i : ℕ) n, c h) fun _ _ hij ↦
    sum_le_sum_of_subset (Ioo_subset_Ioo_left hij)

/-- The row `i` of the diagram of the column counts `c` has length `∑ h ∈ Ioo i n, c h`, the
number of columns higher than `i`. -/
@[simp]
theorem rowLen_ofColCounts (n : ℕ) (c : ℕ → ℕ) (i : ℕ) :
    (ofColCounts n c).rowLen i = ∑ h ∈ Ioo i n, c h :=
  rowLen_ofRowLensFin_of_eq_zero_of_le (g := fun i ↦ ∑ h ∈ Ioo i n, c h) _
    (fun _ hi ↦ by rw [Ioo_eq_empty_of_le hi, sum_empty]) i

/-- If `c` vanishes at the heights in `(m, n)`, the diagram of the column counts `c` has at most
`m` rows. -/
theorem colLen_zero_ofColCounts_le {m n : ℕ} {c : ℕ → ℕ} (h : ∀ i ∈ Ioo m n, c i = 0) :
    (ofColCounts n c).colLen 0 ≤ m :=
  rowLen_eq_zero_iff.mp <| by
    rw [rowLen_ofColCounts]
    exact sum_eq_zero h

/-- The diagram of column counts has fewer than `n` rows, since its columns have heights below
`n`. -/
theorem colLen_zero_ofColCounts_lt {n : ℕ} (hn : 0 < n) (c : ℕ → ℕ) :
    (ofColCounts n c).colLen 0 < n := by
  have := colLen_zero_ofColCounts_le (m := n - 1) (n := n) (c := c) fun h hh ↦ by
    rw [mem_Ioo] at hh; omega
  omega

/-- If the diagram of the column counts `c` has at most `m` rows and `c h ≤ B` for `0 < h < n`,
then it has at most `m * (n * B)` cells. -/
theorem card_ofColCounts_le {m n B : ℕ} {c : ℕ → ℕ} (hm : (ofColCounts n c).colLen 0 ≤ m)
    (hB : ∀ h ∈ Ioo 0 n, c h ≤ B) : (ofColCounts n c).card ≤ m * (n * B) := by
  rw [card_eq_sum_range_rowLen _ hm]
  refine (sum_le_card_nsmul _ _ (n * B) fun i _ ↦ ?_).trans (by simp)
  rw [rowLen_ofColCounts]
  refine (sum_le_card_nsmul _ _ _ fun h hh ↦ hB h (Ioo_subset_Ioo_left (Nat.zero_le i) hh)).trans ?_
  rw [Nat.card_Ioo, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Adding column counts adds the rows of the diagrams. (Not `@[simp]`: `rowLen_ofColCounts`
already rewrites the left-hand side to a sum.) -/
theorem rowLen_ofColCounts_add (n : ℕ) (c c' : ℕ → ℕ) (i : ℕ) :
    (ofColCounts n fun h ↦ c h + c' h).rowLen i =
      (ofColCounts n c).rowLen i + (ofColCounts n c').rowLen i := by
  simp only [rowLen_ofColCounts, sum_add_distrib]

/-- The diagram of column counts fits into the rectangle with `n` rows and as many columns as the
diagram. -/
theorem ofColCounts_le_rect (n : ℕ) (c : ℕ → ℕ) :
    ofColCounts n c ≤ rect n ((ofColCounts n c).rowLen 0) :=
  -- Row `n` is the empty sum over `Ioo n n`, so there are at most `n` rows.
  le_rect_iff.mpr ⟨rowLen_eq_zero_iff.mp (by simp), le_rfl⟩

/-- The number of columns of height `p` in `ofColCounts n c` is `c p`, for `0 < p < n`. -/
theorem card_filter_colLen_ofColCounts_eq {n p : ℕ} (c : ℕ → ℕ) (hp0 : 0 < p) (hpn : p < n) :
    #{j : Fin ((ofColCounts n c).rowLen 0) | (ofColCounts n c).colLen j = p} = c p := by
  have hmem (j : Fin ((ofColCounts n c).rowLen 0)) :
      (ofColCounts n c).colLen j = p ↔
        (ofColCounts n c).rowLen p ≤ j ∧ (j : ℕ) < (ofColCounts n c).rowLen (p - 1) := by
    have hlt (i : ℕ) : i < (ofColCounts n c).colLen j ↔ (j : ℕ) < (ofColCounts n c).rowLen i := by
      rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
    constructor
    · intro h
      exact ⟨not_lt.mp fun h' ↦ (hlt p).mpr h' |>.ne' (by omega), (hlt (p - 1)).mp (by omega)⟩
    · rintro ⟨h1, h2⟩
      have h3 : p - 1 < (ofColCounts n c).colLen j := (hlt (p - 1)).mpr h2
      have h4 : ¬(p < (ofColCounts n c).colLen j) := fun h' ↦ not_lt.mpr h1 ((hlt p).mp h')
      omega
  have hsub : (ofColCounts n c).rowLen (p - 1) = c p + (ofColCounts n c).rowLen p := by
    have h1 : p - 1 + 1 = p := by omega
    rw [rowLen_ofColCounts, rowLen_ofColCounts, ← Ico_add_one_left_eq_Ioo (p - 1), h1,
      sum_eq_sum_Ico_succ_bot hpn, Ico_add_one_left_eq_Ioo]
  have hle : (ofColCounts n c).rowLen (p - 1) ≤ (ofColCounts n c).rowLen 0 :=
    (ofColCounts n c).rowLen_anti 0 (p - 1) (Nat.zero_le _)
  have hcard : #{j : Fin ((ofColCounts n c).rowLen 0) |
      (ofColCounts n c).rowLen p ≤ j ∧ (j : ℕ) < (ofColCounts n c).rowLen (p - 1)} =
      (Ico ((ofColCounts n c).rowLen p) ((ofColCounts n c).rowLen (p - 1))).card := by
    refine Finset.card_bij (fun j _ ↦ (j : ℕ)) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      fun m hm ↦ ?_
    · rw [mem_filter] at hj; exact mem_Ico.mpr hj.2
    · rw [mem_Ico] at hm
      exact ⟨⟨m, hm.2.trans_le hle⟩, mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩
  rw [Finset.filter_congr fun j _ ↦ hmem j, hcard, Nat.card_Ico, hsub, Nat.add_sub_cancel]

/-- Grouping a product over the columns of `ofColCounts n c` by column height `p < n` gives
`∏ p ∈ range n, f p ^ c p`, assuming `c 0 = 0`. -/
theorem prod_colLen_ofColCounts {M : Type*} [CommMonoid M] {n : ℕ} {c : ℕ → ℕ}
    (hn : 0 < n) (hc0 : c 0 = 0) (f : ℕ → M) :
    ∏ j ∈ range ((ofColCounts n c).rowLen 0), f ((ofColCounts n c).colLen j) =
      ∏ p ∈ range n, f p ^ c p := by
  rw [← Fin.prod_univ_eq_prod_range]
  have hlt : (ofColCounts n c).colLen 0 < n := colLen_zero_ofColCounts_lt hn c
  rw [← prod_fiberwise_of_maps_to' (t := range n)
    (g := fun j : Fin ((ofColCounts n c).rowLen 0) ↦ (ofColCounts n c).colLen j)
    (fun j _ ↦ mem_range.mpr (((ofColCounts n c).colLen_anti 0 j (Nat.zero_le _)).trans_lt hlt))]
  refine prod_congr rfl fun p hp ↦ ?_
  rw [prod_const]
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · have hempty : #{j : Fin ((ofColCounts n c).rowLen 0) | (ofColCounts n c).colLen j = 0} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro j _
      exact (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr j.isLt)).ne'
    rw [hempty, hc0, pow_zero]
  · rw [card_filter_colLen_ofColCounts_eq c hp0 (mem_range.mp hp)]

/-- **The complement of a diagram of column counts.** In the rectangle with `n` rows and as many
columns as the diagram of the column counts `c`, the half-turned complement of that diagram is
the diagram of the reflected column counts `h ↦ c (n - h)`. -/
theorem rectComplement_ofColCounts (n : ℕ) (c : ℕ → ℕ) :
    (rectComplement ⟨ofColCounts n c, ofColCounts_le_rect n c⟩).val =
      ofColCounts n fun h ↦ c (n - h) := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_ofColCounts n fun h ↦ c (n - h)]
  rcases lt_or_ge i n with hi | hi
  · have hrow := rowLen_rectComplement ⟨ofColCounts n c, ofColCounts_le_rect n c⟩ ⟨i, hi⟩
    simp only [Fin.val_rev, rowLen_ofColCounts] at hrow
    -- The columns of height less than `n - i` are the reflections of those of height above `i`.
    have hreflect : ∑ h ∈ Ioo i n, c (n - h) = ∑ h ∈ Ico 1 (n - i), c h := by
      rw [← Ico_add_one_left_eq_Ioo, sum_Ico_reflect c (i + 1) (Nat.le_succ n),
        Nat.add_sub_cancel_left, Nat.add_sub_add_right]
    -- The other columns are those higher than the reflected row `n - (i + 1)`.
    have hsplit : ∑ h ∈ Ioo 0 n, c h =
        ∑ h ∈ Ico 1 (n - i), c h + ∑ h ∈ Ioo (n - (i + 1)) n, c h := by
      have hstart : n - (i + 1) + 1 = n - i := by omega
      rw [← Ico_add_one_left_eq_Ioo 0, ← Ico_add_one_left_eq_Ioo (n - (i + 1)), hstart, zero_add]
      exact (sum_Ico_consecutive c (by omega) (Nat.sub_le n i)).symm
    rw [hrow, hsplit, hreflect, Nat.add_sub_cancel]
  · rw [Ioo_eq_empty_of_le hi, sum_empty, rowLen_eq_zero_iff]
    exact (le_rect_iff.mp (rectComplement _).property).1.trans hi

end YoungDiagram
