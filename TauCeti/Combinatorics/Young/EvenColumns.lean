/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.VerticalStrip

/-!
# Young diagrams with columns of even length

A Young diagram has all its columns of even length exactly when its rows come in equal pairs,
`μ₀ = μ₁`, `μ₂ = μ₃`, and so on (`YoungDiagram.forall_even_colLen_iff`). Every Young diagram `λ`
contains exactly one such diagram `μ` for which `λ / μ` is a horizontal strip
(`YoungDiagram.existsUnique_interlacedBy_forall_even_colLen`): its rows `2i` and `2i + 1` both have
length `λ_(2i+1)`. Indeed the interlacing `λ_(2i+1) ≤ μ_(2i)` and `μ_(2i+1) ≤ λ_(2i+1)` together
with `μ_(2i) = μ_(2i+1)` force this value. Transposing, every `λ` contains exactly one diagram `μ`
with all rows of even length for which `λ / μ` is a vertical strip
(`YoungDiagram.existsUnique_isVerticalStrip_forall_even_rowLen`).

By the Pieri rule, these are the facts that turn the sum of all Schur functions into the series
`Ω = Σₙ hₙ` times the sum of the Schur functions with columns of even length, and into `Σₙ eₙ`
times the sum of those with rows of even length; they are the step relating the three classical
identities of Littlewood for sums of Schur functions.

## Main results

* `YoungDiagram.forall_even_colLen_iff`: the columns of `μ` all have even length exactly when
  `μ_(2i+1) = μ_(2i)` for every `i`.
* `YoungDiagram.existsUnique_interlacedBy_forall_even_colLen`: every `λ` contains exactly one
  diagram with all columns of even length below a horizontal strip.
* `YoungDiagram.existsUnique_isVerticalStrip_forall_even_rowLen`: every `λ` contains exactly one
  diagram with all rows of even length below a vertical strip.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Example 27, where the identities of Littlewood are derived from one another by this
  observation and the Pieri rule.
-/

public section

namespace YoungDiagram

variable {μ : YoungDiagram}

/-- **The columns of a Young diagram all have even length exactly when its rows come in equal
pairs**: `μ_(2i+1) = μ_(2i)` for every `i`. -/
theorem forall_even_colLen_iff :
    (∀ j, Even (μ.colLen j)) ↔ ∀ i, μ.rowLen (2 * i + 1) = μ.rowLen (2 * i) := by
  constructor
  · intro h i
    by_contra hne
    have hlt : μ.rowLen (2 * i + 1) < μ.rowLen (2 * i) :=
      lt_of_le_of_ne (μ.rowLen_anti _ _ (Nat.le_succ _)) hne
    -- The column of the first cell missing from row `2i + 1` has length `2i + 1`.
    have hlow : 2 * i < μ.colLen (μ.rowLen (2 * i + 1)) :=
      mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hlt)
    have hhigh : μ.colLen (μ.rowLen (2 * i + 1)) ≤ 2 * i + 1 :=
      not_lt.mp fun h' => lt_irrefl _ (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h'))
    obtain ⟨k, hk⟩ := h (μ.rowLen (2 * i + 1))
    omega
  · intro h j
    rcases Nat.even_or_odd (μ.colLen j) with he | ⟨i, hi⟩
    · exact he
    -- A column of length `2i + 1` ends between the rows `2i` and `2i + 1`, which are equal.
    have hmem : ((2 * i, j) : ℕ × ℕ) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
    rw [mem_iff_lt_rowLen, ← h i, ← mem_iff_lt_rowLen, mem_iff_lt_colLen] at hmem
    omega

/-- **Every Young diagram contains exactly one diagram with all columns of even length below a
horizontal strip**: for every `μ` there is exactly one `ν`, with all columns of even length, such
that `ν` interlaces `μ`, that is, `ν ≤ μ` and `μ / ν` is a horizontal strip. -/
theorem existsUnique_interlacedBy_forall_even_colLen (μ : YoungDiagram) :
    ∃! ν, μ.InterlacedBy ν ∧ ∀ j, Even (ν.colLen j) := by
  -- The cells `(i, j)` for which `(2 ⌊i/2⌋ + 1, j)` lies in `μ` form the candidate diagram.
  let ν₀ : YoungDiagram :=
    { cells := μ.cells.filter fun c => (2 * (c.1 / 2) + 1, c.2) ∈ μ
      isLowerSet := fun a b hab ha => by
        rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢
        have hle : (2 * (b.1 / 2) + 1, b.2) ≤ (2 * (a.1 / 2) + 1, a.2) :=
          Prod.mk_le_mk.mpr ⟨by have := Nat.div_le_div_right (c := 2) hab.1; omega, hab.2⟩
        exact ⟨μ.isLowerSet hab ha.1, μ.isLowerSet hle ha.2⟩ }
  have hmem : ∀ c, c ∈ ν₀ ↔ (2 * (c.1 / 2) + 1, c.2) ∈ μ := fun c => by
    rw [← mem_cells, Finset.mem_filter, mem_cells, and_iff_right_iff_imp]
    exact fun h => μ.up_left_mem (by omega) le_rfl h
  have hrow : ∀ i, ν₀.rowLen i = μ.rowLen (2 * (i / 2) + 1) := fun i =>
    eq_of_forall_lt_iff fun j => by rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen, hmem]
  refine ⟨ν₀, ⟨interlacedBy_iff.mpr fun i => ?_, forall_even_colLen_iff.mpr fun i => ?_⟩, ?_⟩
  · rw [hrow]
    exact ⟨μ.rowLen_anti _ _ (by omega), μ.rowLen_anti _ _ (by omega)⟩
  · rw [hrow, hrow, show (2 * i + 1) / 2 = i by omega, show 2 * i / 2 = i by omega]
  · rintro ν ⟨hint, heven⟩
    -- Interlacing pins both rows `2k` and `2k + 1` of `ν` to `μ_(2k+1)`.
    have hpin : ∀ k, ν.rowLen (2 * k) = μ.rowLen (2 * k + 1) ∧
        ν.rowLen (2 * k + 1) = μ.rowLen (2 * k + 1) := fun k => by
      have hpair := forall_even_colLen_iff.mp heven k
      have h₁ := hint.rowLen_succ_le (2 * k)
      have h₂ := hint.rowLen_le (2 * k + 1)
      omega
    refine rowLen_injective (funext fun i => ?_)
    rw [hrow]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [show 2 * k / 2 = k by omega]
      exact (hpin k).1
    · rw [show (2 * k + 1) / 2 = k by omega]
      exact (hpin k).2

/-- **Every Young diagram contains exactly one diagram with all rows of even length below a
vertical strip**: for every `μ` there is exactly one `ν`, with all rows of even length, such that
`μ / ν` is a vertical strip. This is the transpose of
`YoungDiagram.existsUnique_interlacedBy_forall_even_colLen`. -/
theorem existsUnique_isVerticalStrip_forall_even_rowLen (μ : YoungDiagram) :
    ∃! ν, μ.IsVerticalStrip ν ∧ ∀ i, Even (ν.rowLen i) := by
  have hiff : ∀ ν, (μ.IsVerticalStrip ν ∧ ∀ i, Even (ν.rowLen i)) ↔
      (μ.transpose.InterlacedBy ν.transpose ∧ ∀ j, Even (ν.transpose.colLen j)) := fun ν => by
    simp only [isVerticalStrip_iff_interlacedBy_transpose, colLen_transpose]
  obtain ⟨ν, hν, huniq⟩ := existsUnique_interlacedBy_forall_even_colLen μ.transpose
  refine ⟨ν.transpose, (hiff _).mpr (by rwa [transpose_transpose]), fun ν' hν' => ?_⟩
  exact transpose_eq_iff_eq_transpose.mp (huniq _ ((hiff ν').mp hν'))

end YoungDiagram
