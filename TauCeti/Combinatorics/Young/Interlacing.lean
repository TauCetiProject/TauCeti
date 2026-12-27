/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.Combinatorics.Young.Kostka
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Young.Sublevel

/-!
# Interlacing shapes and the branching of bounded tableaux

A Young diagram `ν` **interlaces** `μ` when their row lengths alternate,
`μ₀ ≥ ν₀ ≥ μ₁ ≥ ν₁ ≥ ⋯`; equivalently `ν ⊆ μ` and the skew shape `μ / ν` is a *horizontal
strip*, having at most one cell in each column.  This file defines that relation,
`YoungDiagram.InterlacedBy`, packages the shapes interlacing a fixed `μ` and having at most
`n` rows as a `Finset`, `YoungDiagram.interlacingShapes`, and proves the combinatorial
heart of the `GLₙ₊₁ ↓ GLₙ` branching rule.

That heart is a bijection.  A semistandard tableau of shape `μ` written in the `n + 1` letters
`{0, …, n}` is the same thing as a choice of a shape `ν` interlacing `μ` together with a
semistandard tableau of shape `ν` written in the `n` letters `{0, …, n - 1}`: the cells carrying
the top letter `n` are exactly the cells of `μ / ν`.  Interlacing is precisely the condition making
this work.  One direction is easy — rows increase weakly, so in each row the cells with a small
entry form a prefix, and columns increase strictly, so `μᵢ₊₁ ≤ νᵢ`.  The converse is where
interlacing does its work: filling every cell of `μ / ν` with the single letter `n` keeps the
columns strict exactly because `μ / ν` has no two cells in a column, which is `μᵢ₊₁ ≤ νᵢ`.

Interlacing also has a reading on beta-numbers, `TauCeti.forall_betaNumber_le_iff_interlacedBy`:
shifting the row lengths by the staircase turns the alternating inequalities into the statement that
the comparisons `ν_j + (N - 1 - j) ≤ μ_i + (N - 1 - i)` hold exactly for `i ≤ j`.  That is the form
in which horizontal strips appear in the Pieri rule.

The bijection is stated fibrewise, as `TauCeti.BoundedSSYT.fiberEquiv`: the tableaux of shape `μ`
whose sub-shape of small entries is a *given* `ν` are the tableaux of shape `ν`.  Phrasing it this
way keeps every type non-dependent, so the resulting sum decomposition
`TauCeti.BoundedSSYT.sum_eq_sum_interlacingShapes` needs no transport along an equality of shapes.

## Main definitions

* `YoungDiagram.InterlacedBy`: `InterlacedBy μ ν` says that `ν` interlaces `μ`, that is
  `μ.rowLen (i + 1) ≤ ν.rowLen i` and `ν.rowLen i ≤ μ.rowLen i` for every `i`.  The shape being
  interlaced is written first, unlike `TauCeti.Interlaces` for finite sequences.
* `YoungDiagram.interlacingShapes`: the shapes interlacing `μ` with at most `n` rows.
* `TauCeti.BoundedSSYT.restrictShape`: the cells of `μ` whose entry is smaller than `n`.
* `TauCeti.BoundedSSYT.restrict` and `TauCeti.BoundedSSYT.extend`: erasing the cells carrying the
  top letter, and putting them back.

## Main results

* `YoungDiagram.interlacedBy_iff_le_and_forall_mem`: interlacing in terms of cells, `ν ≤ μ` and at
  most one cell of `μ / ν` in each column.
* `YoungDiagram.sum_interlacingShapes_eq_sum_piFinset`: the shapes with at most `n` rows
  interlacing a shape with at most `n + 1` rows are parametrized by their row lengths, the `j`-th
  drawn freely from `[μ_{j+1}, μ_j]`.
* `TauCeti.forall_betaNumber_le_iff_interlacedBy`: interlacing read on beta-numbers, the
  comparisons of the beta-numbers of the two shapes cutting out the initial segments.
* `TauCeti.BoundedSSYT.restrictShape_mem_interlacingShapes`: the sub-shape of small entries
  interlaces `μ` and has at most `n` rows.
* `TauCeti.BoundedSSYT.content_restrict`: erasing the top letter leaves unchanged how often each
  of the remaining letters occurs.
* `TauCeti.BoundedSSYT.fiberEquiv`: the tableaux of shape `μ` in `n + 1` letters with a given
  sub-shape `ν` of small entries are the tableaux of shape `ν` in `n` letters.
* `TauCeti.BoundedSSYT.sigmaEquiv`: the total form, the tableaux of shape `μ` in `n + 1` letters
  are the pairs of an interlacing shape `ν` with at most `n` rows and a tableau of shape `ν` in
  `n` letters.
* `YoungDiagram.existsUnique_interlacedBy_forall_even_colLen`: every shape contains exactly one
  shape with all columns of even length below a horizontal strip.
* `YoungDiagram.natCard_interlacedBy_card_eq_add`: the ways to add a horizontal strip of `k` cells
  to a shape are as many as the ways to remove from it a horizontal strip of at most `k` cells, and
  `Nat.Partition.card_filter_interlacedBy_ofPartition_eq_sum`, the same count for partitions.
* `YoungDiagram.rowLenDiff_injective`: a shape interlacing `μ` is determined by the differences
  `μ.rowLen s - ν.rowLen s` of the row lengths.
* `TauCeti.BoundedSSYT.sum_eq_sum_interlacingShapes`: the resulting decomposition of a sum over
  the tableaux of shape `μ`, indexed by the interlacing shapes, and
  `TauCeti.BoundedSSYT.card_eq_sum_interlacingShapes`: its counting form, the branching rule for
  the number of tableaux.

## References

* [W. Fulton, *Young Tableaux*][fulton1997], Section 2.2.
* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Example 5(a)–(b), where the unique shape with even columns below a horizontal strip
  turns, by the Pieri rule, one identity of Littlewood into another.
-/

public section

namespace YoungDiagram

variable {μ ν : _root_.YoungDiagram}

/-- `YoungDiagram.InterlacedBy μ ν` says that the Young diagram `ν` **interlaces** `μ`: the
two sequences of row lengths alternate, `μ₀ ≥ ν₀ ≥ μ₁ ≥ ν₁ ≥ ⋯`.  Equivalently `ν ⊆ μ` and the
skew shape `μ / ν` is a horizontal strip: no column of `μ` contains two of its cells.

The shape being interlaced is written first; the finite sequences of `TauCeti.Interlaces` are
written the other way round. -/
def InterlacedBy (μ ν : _root_.YoungDiagram) : Prop :=
  ∀ i, μ.rowLen (i + 1) ≤ ν.rowLen i ∧ ν.rowLen i ≤ μ.rowLen i

/-- Interlacing unfolded: the pair of inequalities at each row.  This is the introduction and
elimination rule for `YoungDiagram.InterlacedBy`, whose body is not exposed. -/
@[simp]
theorem interlacedBy_iff :
    InterlacedBy μ ν ↔ ∀ i, μ.rowLen (i + 1) ≤ ν.rowLen i ∧ ν.rowLen i ≤ μ.rowLen i :=
  Iff.rfl

/-- An interlacing shape reaches at least as far as the next row of the shape it interlaces. -/
theorem InterlacedBy.rowLen_succ_le (h : InterlacedBy μ ν) (i : ℕ) :
    μ.rowLen (i + 1) ≤ ν.rowLen i :=
  (h i).1

/-- An interlacing shape reaches no further than the shape it interlaces. -/
theorem InterlacedBy.rowLen_le (h : InterlacedBy μ ν) (i : ℕ) : ν.rowLen i ≤ μ.rowLen i :=
  (h i).2

/-- A horizontal strip over the empty diagram has at most one row. -/
theorem interlacedBy_bot_iff : μ.InterlacedBy ⊥ ↔ μ.colLen 0 ≤ 1 := by
  refine ⟨fun h => rowLen_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ?_), fun h => ?_⟩
  · simpa only [rowLen_bot] using h.rowLen_succ_le 0
  · rw [interlacedBy_iff]
    intro i
    rw [rowLen_bot, rowLen_eq_zero_iff.mpr (h.trans (Nat.succ_le_succ (Nat.zero_le i)))]
    simp

/-- A horizontal strip over the empty diagram is the single-row partition of its size. -/
theorem _root_.Nat.Partition.interlacedBy_ofPartition_zero_iff {n : ℕ}
    (ν : Nat.Partition 0) (Λ : n.Partition) :
    (ofPartition Λ).InterlacedBy (ofPartition ν) ↔ Λ = Nat.Partition.indiscrete n := by
  have hz : ofPartition ν = ⊥ := by
    apply le_antisymm _ bot_le
    apply le_of_forall_rowLen_le
    intro i
    rw [rowLen_bot, rowLen_ofPartition, (Nat.Partition.parts_eq_zero_iff ν).2 rfl]
    simp
  rw [hz, interlacedBy_bot_iff, colLen_zero_ofPartition, Nat.Partition.card_parts_le_one_iff]

/-- An interlacing shape is a sub-diagram. -/
theorem InterlacedBy.le (h : InterlacedBy μ ν) : ν ≤ μ :=
  le_of_forall_rowLen_le h.rowLen_le

/-- **A horizontal strip has at most one cell in a column**: if `ν` interlaces `μ`, then a cell of
`μ` strictly below row `i` already lies in `ν` at row `i`.  This is the form of interlacing that
keeps a column strict when the whole of `μ / ν` is filled with one letter. -/
theorem InterlacedBy.mem_of_lt (h : InterlacedBy μ ν) {i₁ i₂ j : ℕ} (hi : i₁ < i₂)
    (hc : ((i₂, j) : ℕ × ℕ) ∈ μ) : ((i₁, j) : ℕ × ℕ) ∈ ν :=
  _root_.YoungDiagram.mem_iff_lt_rowLen.mpr
    ((_root_.YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le
      ((μ.rowLen_anti (i₁ + 1) i₂ hi).trans (h.rowLen_succ_le i₁)))

/-- **Interlacing in terms of cells**: `ν` interlaces `μ` exactly when it is a sub-diagram
containing the cell directly above each cell of `μ` below the first row, that is, when `μ / ν` has
at most one cell in each column. -/
theorem interlacedBy_iff_le_and_forall_mem :
    InterlacedBy μ ν ↔ ν ≤ μ ∧ ∀ i j, ((i + 1, j) : ℕ × ℕ) ∈ μ → ((i, j) : ℕ × ℕ) ∈ ν :=
  ⟨fun h => ⟨h.le, fun i _ => h.mem_of_lt i.lt_succ_self⟩,
    fun ⟨hle, h⟩ => interlacedBy_iff.mpr fun i => ⟨le_rowLen_iff_forall_mem.mpr fun j hj =>
      h i j (_root_.YoungDiagram.mem_iff_lt_rowLen.mpr hj), rowLen_le_of_le hle i⟩⟩

/-- **A horizontal strip is no longer than the first row of the larger shape**: if `ν` interlaces
`μ`, then `μ / ν` has at most `μ₀` cells, since it has at most one cell in each column. -/
theorem InterlacedBy.card_le_card_add_rowLen_zero (h : InterlacedBy μ ν) :
    μ.card ≤ ν.card + μ.rowLen 0 := by
  obtain ⟨L, hL⟩ : ∃ L, μ.colLen 0 ≤ L + 1 := ⟨μ.colLen 0, Nat.le_succ _⟩
  have hν : ∑ i ∈ Finset.range L, ν.rowLen i ≤ ν.card := by
    rw [sum_range_rowLen_eq_card_filter_fst]
    exact Finset.card_filter_le _ _
  have hle : ∑ i ∈ Finset.range L, μ.rowLen (i + 1) ≤ ∑ i ∈ Finset.range L, ν.rowLen i :=
    Finset.sum_le_sum fun i _ => h.rowLen_succ_le i
  rw [μ.card_eq_sum_range_rowLen hL, Finset.sum_range_succ']
  omega

/-- An interlacing shape is at most one cell shorter in every column. -/
theorem InterlacedBy.colLen_le_colLen_add_one (h : InterlacedBy μ ν) (j : ℕ) :
    μ.colLen j ≤ ν.colLen j + 1 := by
  by_contra! hlt
  have := h.mem_of_lt (Nat.lt_succ_self _) (_root_.YoungDiagram.mem_iff_lt_colLen.mpr hlt)
  exact lt_irrefl _ (_root_.YoungDiagram.mem_iff_lt_colLen.mp this)

/-- **Every Young diagram contains exactly one diagram with all columns of even length below a
horizontal strip**: for every `μ` there is exactly one `ν`, with all columns of even length, such
that `ν` interlaces `μ`, that is, `ν ≤ μ` and `μ / ν` is a horizontal strip. Its rows `2i` and
`2i + 1` both have length `μ_(2i+1)`: the interlacing `μ_(2i+1) ≤ ν_(2i)` and
`ν_(2i+1) ≤ μ_(2i+1)` together with `ν_(2i) = ν_(2i+1)` force this value. -/
theorem existsUnique_interlacedBy_forall_even_colLen (μ : _root_.YoungDiagram) :
    ∃! ν, InterlacedBy μ ν ∧ ∀ j, Even (ν.colLen j) := by
  have hdiv₀ : ∀ k, 2 * k / 2 = k := fun k => by omega
  have hdiv₁ : ∀ k, (2 * k + 1) / 2 = k := fun k => by omega
  -- The candidate has rows `2i` and `2i + 1` both of length `μ_(2i+1)`.
  have hanti : Antitone fun i : Fin (μ.colLen 0) => μ.rowLen (2 * ((i : ℕ) / 2) + 1) :=
    fun a b hab => μ.rowLen_anti _ _ (by have : (a : ℕ) ≤ b := hab; omega)
  have hrow : ∀ i, (ofRowLensFin _ hanti).rowLen i = μ.rowLen (2 * (i / 2) + 1) :=
    rowLen_ofRowLensFin_of_eq_zero_of_le (g := fun i => μ.rowLen (2 * (i / 2) + 1)) hanti
      fun i hi => rowLen_eq_zero_iff.mpr (by omega)
  refine ⟨ofRowLensFin _ hanti, ⟨interlacedBy_iff.mpr fun i => ?_,
    forall_even_colLen_iff.mpr fun i => ?_⟩, ?_⟩
  · rw [hrow]
    exact ⟨μ.rowLen_anti _ _ (by omega), μ.rowLen_anti _ _ (by omega)⟩
  · rw [hrow, hrow, hdiv₀, hdiv₁]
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
    · rw [hdiv₀]
      exact (hpin k).1
    · rw [hdiv₁]
      exact (hpin k).2

/-- Reflecting the rows of `μ` below the first in the intervals `[ν_(i+1), ν_i]` that confine them
gives the rows of a shape interlacing `ν`. -/
private theorem InterlacedBy.exists_reflect (h : InterlacedBy μ ν) :
    ∃ ρ, InterlacedBy ν ρ ∧
      ∀ i, μ.rowLen (i + 1) + ρ.rowLen i = ν.rowLen i + ν.rowLen (i + 1) := by
  have hzero : ν.rowLen (ν.colLen 0) = 0 := rowLen_eq_zero_iff.mpr le_rfl
  obtain ⟨ρ, hρ⟩ := exists_rowLen_eq (n := ν.colLen 0)
    (g := fun i => ν.rowLen i + ν.rowLen (i + 1) - μ.rowLen (i + 1))
    (antitone_nat_of_succ_le fun i => by
      have h₁ := h.rowLen_succ_le i
      have h₂ := h.rowLen_le (i + 1 + 1)
      omega)
    (by have := ν.rowLen_anti _ _ (Nat.le_add_right (ν.colLen 0) 1); omega)
  refine ⟨ρ, interlacedBy_iff.mpr fun i => ?_, fun i => ?_⟩ <;>
  · have h₁ := h.rowLen_succ_le i
    have h₂ := h.rowLen_le (i + 1)
    rw [hρ]
    omega

/-- Reflecting the rows of a shape interlacing `ν` in the intervals `[ν_(i+1), ν_i]` gives the rows
below the first of a shape that `ν` interlaces, whose first row is free. -/
private theorem InterlacedBy.exists_reflect_symm {ρ : _root_.YoungDiagram} (h : InterlacedBy ν ρ)
    (a : ℕ) :
    ∃ μ, InterlacedBy μ ν ∧ μ.rowLen 0 = ν.rowLen 0 + a ∧
      ∀ i, μ.rowLen (i + 1) + ρ.rowLen i = ν.rowLen i + ν.rowLen (i + 1) := by
  have hzero : ν.rowLen (ν.colLen 0) = 0 := rowLen_eq_zero_iff.mpr le_rfl
  obtain ⟨μ, hμ⟩ := exists_rowLen_eq (n := ν.colLen 0 + 1)
    (g := fun i => if i = 0 then ν.rowLen 0 + a else
      ν.rowLen (i - 1) + ν.rowLen i - ρ.rowLen (i - 1))
    (antitone_nat_of_succ_le fun i => by
      have h₁ := h.rowLen_succ_le i
      have h₂ := h.rowLen_le (i - 1)
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
          ite_true]
        omega
      · simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
          hi.ne']
        omega)
    (by
      have := ν.rowLen_anti _ _ (Nat.le_add_right (ν.colLen 0) 1)
      simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      omega)
  have hμ₀ : μ.rowLen 0 = ν.rowLen 0 + a := by simpa using hμ 0
  have hμ₁ (i : ℕ) : μ.rowLen (i + 1) + ρ.rowLen i = ν.rowLen i + ν.rowLen (i + 1) := by
    have h₁ : μ.rowLen (i + 1) = ν.rowLen i + ν.rowLen (i + 1) - ρ.rowLen i := by
      simpa using hμ (i + 1)
    have h₂ := h.rowLen_le i
    omega
  refine ⟨μ, interlacedBy_iff.mpr fun i => ⟨?_, ?_⟩, hμ₀, hμ₁⟩
  · have h₁ := hμ₁ i
    have h₂ := h.rowLen_succ_le i
    omega
  · cases i with
    | zero => omega
    | succ i =>
      have h₁ := hμ₁ i
      have h₂ := h.rowLen_le i
      omega

/-- **Adding a horizontal strip against removing one**: the ways to add a horizontal strip of `k`
cells to a Young diagram `ν` are as many as the ways to remove from `ν` a horizontal strip of at
most `k` cells.

The bijection reflects the rows of `μ` below the first in the intervals `[ν_(i+1), ν_i]` that
confine them: `ν / ρ` has `μ_(i+1) - ν_(i+1)` cells in row `i`, so it has as many cells as `μ / ν`
has below the first row, and the first row of `μ / ν`, whose length is unconstrained, accounts for
the rest of the `k` cells. -/
theorem natCard_interlacedBy_card_eq_add (ν : _root_.YoungDiagram) (k : ℕ) :
    Nat.card {μ : _root_.YoungDiagram // InterlacedBy μ ν ∧ μ.card = ν.card + k} =
      Nat.card {ρ : _root_.YoungDiagram // InterlacedBy ν ρ ∧ ν.card ≤ ρ.card + k} := by
  choose r hr hadd using
    fun μ : {μ : _root_.YoungDiagram // InterlacedBy μ ν ∧ μ.card = ν.card + k} =>
      μ.property.1.exists_reflect
  have hcard (μ) := card_add_card_add_rowLen_zero_eq (hadd μ)
  refine Nat.card_eq_of_bijective (fun μ => ⟨r μ, hr μ, ?_⟩) ⟨fun μ μ' h => ?_, fun ρ => ?_⟩
  · have h₁ := hcard μ
    rw [μ.property.2] at h₁
    have h₂ := μ.property.1.rowLen_le 0
    omega
  · -- The sizes of `μ` and `ρ` determine the first row of `μ`, and `ρ` the others.
    have hρ : r μ = r μ' := congrArg Subtype.val h
    refine Subtype.ext (rowLen_injective (funext fun i => ?_))
    cases i with
    | zero =>
      have h₁ := hcard μ
      have h₂ := hcard μ'
      rw [hρ, μ.property.2] at h₁
      rw [μ'.property.2] at h₂
      omega
    | succ i =>
      have h₁ := hadd μ i
      have h₂ := hadd μ' i
      rw [hρ] at h₁
      omega
  · -- Reflect back, the first row of `μ / ν` taking the cells that `ν / ρ` lacks.
    obtain ⟨ρ, hρ, hle⟩ := ρ
    obtain ⟨μ, hμ, h₀, h₁⟩ := hρ.exists_reflect_symm (ρ.card + k - ν.card)
    have hμk : μ.card = ν.card + k := by
      have := card_add_card_add_rowLen_zero_eq h₁
      omega
    refine ⟨⟨μ, hμ, hμk⟩, Subtype.ext (rowLen_injective (funext fun i => ?_))⟩
    exact Nat.add_left_cancel ((hadd ⟨μ, hμ, hμk⟩ i).trans (h₁ i).symm)

/-- **The shapes interlacing `μ` with at most `n` rows.**  These index the summands of the
`GLₙ₊₁ ↓ GLₙ` branching rule; the row bound is genuine, since a shape may interlace `μ` and still
be too tall to be written in `n` letters. -/
noncomputable def interlacingShapes (n : ℕ) (μ : _root_.YoungDiagram) :
    Finset _root_.YoungDiagram :=
  Set.Finite.toFinset (s := {ν : _root_.YoungDiagram | InterlacedBy μ ν ∧ ν.colLen 0 ≤ n})
    ((finite_Iic μ).subset fun _ h => Set.mem_Iic.mpr h.1.le)

@[simp]
theorem mem_interlacingShapes {n : ℕ} :
    ν ∈ interlacingShapes n μ ↔ InterlacedBy μ ν ∧ ν.colLen 0 ≤ n :=
  Set.Finite.mem_toFinset _

/-- **The shapes interlacing `μ` are parametrized by their row lengths.**  For a shape `μ` with at
most `n + 1` rows, a shape `ν` with at most `n` rows interlaces `μ` exactly when its `j`-th row
length lies in `[μ_{j+1}, μ_j]` for each `j < n`, and it is determined by those row lengths.  So a
sum over the interlacing shapes is a sum over the families `r : Fin n → ℕ` drawn from those
intervals. -/
theorem sum_interlacingShapes_eq_sum_piFinset {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hμ : μ.colLen 0 ≤ n + 1) (f : (Fin n → ℕ) → M) :
    ∑ ν ∈ interlacingShapes n μ, f (fun j => ν.rowLen j) =
      ∑ r ∈ Fintype.piFinset fun j : Fin n => Finset.Icc (μ.rowLen ((j : ℕ) + 1)) (μ.rowLen j),
        f r := by
  refine Finset.sum_bij (fun ν _ j => ν.rowLen j) (fun ν hν => ?_) (fun ν₁ hν₁ ν₂ hν₂ h => ?_)
    (fun r hr => ?_) fun _ _ => rfl
  · obtain ⟨hint, -⟩ := mem_interlacingShapes.mp hν
    exact Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr (interlacedBy_iff.mp hint j)
  · refine rowLen_injective (funext fun i => ?_)
    rcases lt_or_ge i n with hi | hi
    · exact congrFun h ⟨i, hi⟩
    · rw [rowLen_eq_zero_iff.mpr ((mem_interlacingShapes.mp hν₁).2.trans hi),
        rowLen_eq_zero_iff.mpr ((mem_interlacingShapes.mp hν₂).2.trans hi)]
  · have hr' : ∀ j : Fin n, μ.rowLen ((j : ℕ) + 1) ≤ r j ∧ r j ≤ μ.rowLen j := fun j =>
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hr j)
    have hanti : Antitone r := fun j k hjk => by
      rcases hjk.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact ((hr' k).2.trans (μ.rowLen_anti _ _ (Nat.succ_le_of_lt hlt))).trans (hr' j).1
    refine ⟨ofRowLensFin r hanti, mem_interlacingShapes.mpr
      ⟨interlacedBy_iff.mpr fun i => ?_, colLen_zero_ofRowLensFin_le r hanti⟩,
      funext fun j => rowLen_ofRowLensFin r hanti j⟩
    rcases lt_or_ge i n with hi | hi
    · have h := rowLen_ofRowLensFin r hanti ⟨i, hi⟩
      rw [Fin.val_mk] at h
      rw [h]
      exact hr' ⟨i, hi⟩
    · rw [rowLen_ofRowLensFin_eq_zero_of_le r hanti hi,
        rowLen_eq_zero_iff.mpr (hμ.trans (by omega))]
      exact ⟨le_rfl, Nat.zero_le _⟩

open Finset in
open scoped Classical in
/-- **Adding a horizontal strip against removing one, for partitions**: for a partition `ν` of `m`,
the partitions `μ` of `m + k` with `μ / ν` a horizontal strip are as many as the partitions `ρ` with
`ν / ρ` a horizontal strip of at most `k` cells, counted by the size `q.1` of the strip. -/
theorem _root_.Nat.Partition.card_filter_interlacedBy_ofPartition_eq_sum {m : ℕ}
    (ν : m.Partition) (k : ℕ) :
    #{μ : (m + k).Partition | InterlacedBy (ofPartition μ) (ofPartition ν)} =
      ∑ q ∈ antidiagonal m with q.1 ≤ k,
        #{ρ : q.2.Partition | InterlacedBy (ofPartition ν) (ofPartition ρ)} := by
  let T : Finset _root_.YoungDiagram :=
    {ρ ∈ interlacingShapes ((ofPartition ν).colLen 0) (ofPartition ν) | m ≤ ρ.card + k}
  have hT (ρ : _root_.YoungDiagram) :
      ρ ∈ T ↔ InterlacedBy (ofPartition ν) ρ ∧ (ofPartition ν).card ≤ ρ.card + k := by
    rw [mem_filter, mem_interlacingShapes, card_ofPartition]
    exact and_congr_left fun _ => and_iff_left_of_imp fun h => colLen_le_of_le h.le 0
  have hle (ρ) (hρ : ρ ∈ T) : ρ.card ≤ m := by
    rw [← card_ofPartition ν]
    exact card_le_card (cells_subset_iff.mpr ((hT ρ).mp hρ).1.le)
  calc
    _ = Nat.card {μ : _root_.YoungDiagram //
        InterlacedBy μ (ofPartition ν) ∧ μ.card = (ofPartition ν).card + k} := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_ofPartition]
      refine Nat.card_congr <| (equivPartition.symm.subtypeEquiv fun μ => Iff.rfl).trans <|
        (Equiv.subtypeSubtypeEquivSubtypeInter (·.card = m + k)
          (InterlacedBy · (ofPartition ν))).trans <| Equiv.subtypeEquivRight fun μ => and_comm
    _ = #T := (natCard_interlacedBy_card_eq_add _ k).trans (Nat.subtype_card T hT)
    _ = _ := by
      rw [card_eq_sum_ones, ← sum_antidiagonal_sum_filter_ofPartition_mem hle, sum_filter]
      refine sum_congr rfl fun q hq => ?_
      rw [mem_antidiagonal] at hq
      simp only [hT, card_ofPartition, ← card_eq_sum_ones]
      split_ifs with h
      · exact congrArg card (filter_congr fun ρ _ => and_iff_left (by omega))
      · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun ρ _ hρ => h (by omega))

/-- The differences `μ.rowLen s - ν.rowLen s` of the row lengths of two Young diagrams, for the
`n` rows `s < n`. -/
noncomputable def rowLenDiff {n : ℕ} (μ ν : _root_.YoungDiagram) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => μ.rowLen s - ν.rowLen s

@[simp]
theorem rowLenDiff_apply {n : ℕ} (μ ν : _root_.YoungDiagram) (s : Fin n) :
    rowLenDiff μ ν s = μ.rowLen s - ν.rowLen s := by
  simp [rowLenDiff]

/-- A shape interlacing `μ` is determined by the differences of the row lengths, when `μ` has at
most `n` rows. -/
theorem rowLenDiff_injective {N n : ℕ} (hμ : μ.colLen 0 ≤ n) :
    Function.Injective fun ν : interlacingShapes N μ => (rowLenDiff μ ν.val : Fin n →₀ ℕ) := by
  intro ν₁ ν₂ h_eq
  have hle (ν : interlacingShapes N μ) := (mem_interlacingShapes.mp ν.property).1
  refine Subtype.ext (rowLen_injective (funext fun s => ?_))
  rcases lt_or_ge s n with hs | hs
  · have := DFunLike.congr_fun h_eq ⟨s, hs⟩
    simp only [rowLenDiff_apply] at this
    have h₁ := (hle ν₁).rowLen_le s
    have h₂ := (hle ν₂).rowLen_le s
    omega
  · have h_zero (ν : interlacingShapes N μ) : ν.val.rowLen s = 0 :=
      Nat.eq_zero_of_le_zero (((hle ν).rowLen_le s).trans_eq
        (rowLen_eq_zero_iff.mpr (hμ.trans hs)))
    rw [h_zero, h_zero]

end YoungDiagram

namespace TauCeti

/-- **Interlacing, read on beta-numbers.**  For diagrams `μ` and `ν` with at most `N` rows, the
beta-number of `ν` at `j` is at most the beta-number of `μ` at `i` exactly for `i ≤ j` precisely
when the row lengths interlace, `μ₀ ≥ ν₀ ≥ μ₁ ≥ ⋯`, that is, when `μ / ν` is a horizontal strip. -/
theorem forall_betaNumber_le_iff_interlacedBy {N : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N) :
    (∀ i j : Fin N, ν.betaNumber N j ≤ μ.betaNumber N i ↔ i ≤ j) ↔
      μ.InterlacedBy ν := by
  simp only [YoungDiagram.betaNumber_def, YoungDiagram.interlacedBy_iff]
  constructor
  · intro h i
    have h' : ∀ a b : ℕ, a < N → b < N →
        (ν.rowLen b + (N - 1 - b) ≤ μ.rowLen a + (N - 1 - a) ↔ a ≤ b) := by
      intro a b ha hb
      simpa [Fin.le_def] using h ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨?_, ?_⟩
    · by_cases hi : i + 1 < N
      · have hlt := ((h' (i + 1) i hi (by omega)).not).mpr (by omega)
        omega
      · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hμ.trans (by omega))]
        exact Nat.zero_le _
    · by_cases hi : i < N
      · have := (h' i i hi hi).mpr le_rfl
        omega
      · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hν.trans (by omega))]
        exact Nat.zero_le _
  · intro h i j
    rw [Fin.le_def]
    have hiN : (i : ℕ) < N := i.isLt
    have hjN : (j : ℕ) < N := j.isLt
    refine ⟨fun hle => ?_, fun hle => ?_⟩
    · by_contra hij
      have h1 : μ.rowLen i ≤ μ.rowLen ((j : ℕ) + 1) := μ.rowLen_anti _ _ (by omega)
      have h2 : μ.rowLen ((j : ℕ) + 1) ≤ ν.rowLen j := (h j).1
      omega
    · have h1 : ν.rowLen j ≤ μ.rowLen j := (h j).2
      have h2 : μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti _ _ hle
      omega

namespace BoundedSSYT

variable {n : ℕ} {μ ν : _root_.YoungDiagram}

/-- **The sub-shape of small entries**: the cells of `μ` whose entry is smaller than the top letter
`n`.  It is a Young diagram because the entries increase weakly to the right and downwards. -/
def restrictShape (T : BoundedSSYT (n + 1) μ) : _root_.YoungDiagram :=
  μ.strictSublevel (fun c => T.val c.val.1 c.val.2)
    (fun _ d h => SemistandardYoungTableau.entry_le_of_le T.val h.1 h.2 d.property) n

@[simp]
theorem mem_restrictShape {T : BoundedSSYT (n + 1) μ} {i j : ℕ} :
    ((i, j) : ℕ × ℕ) ∈ restrictShape T ↔ ((i, j) : ℕ × ℕ) ∈ μ ∧ T.val i j < n :=
  (YoungDiagram.mem_strictSublevel (hf := _)).trans
    ⟨fun ⟨hc, hlt⟩ => ⟨hc, hlt⟩, fun ⟨hc, hlt⟩ => ⟨hc, hlt⟩⟩

/-- Reading the defining property of `TauCeti.BoundedSSYT.restrictShape` off an equation naming
it. -/
theorem mem_iff_of_restrictShape_eq {T : BoundedSSYT (n + 1) μ} (hν : restrictShape T = ν)
    {i j : ℕ} : ((i, j) : ℕ × ℕ) ∈ ν ↔ ((i, j) : ℕ × ℕ) ∈ μ ∧ T.val i j < n := by
  subst hν; exact mem_restrictShape

/-- The sub-shape of small entries is a sub-diagram. -/
theorem restrictShape_le (T : BoundedSSYT (n + 1) μ) : restrictShape T ≤ μ := by
  rintro ⟨i, j⟩ hc
  exact (mem_restrictShape.mp hc).1

/-- **The sub-shape of small entries interlace the shape.**  Every cell of `μ` in row `i + 1`
carries an entry at most `n`, so column strictness makes the entry of the cell directly above it
smaller than `n`, and that cell is therefore small: this is the inequality `μᵢ₊₁ ≤ νᵢ`. -/
theorem interlacedBy_restrictShape (T : BoundedSSYT (n + 1) μ) :
    YoungDiagram.InterlacedBy μ (restrictShape T) :=
  YoungDiagram.interlacedBy_iff_le_and_forall_mem.mpr ⟨restrictShape_le T, fun i j hc => by
    have hlt : T.val i j < T.val (i + 1) j := T.val.col_strict (Nat.lt_succ_self i) hc
    have hbound : T.val (i + 1) j < n + 1 := entry_lt T hc
    exact mem_restrictShape.mpr ⟨μ.up_left_mem (Nat.le_succ i) le_rfl hc, by omega⟩⟩

/-- **The sub-shape of small entries is written in `n` letters**, so it has at most `n` rows: the
entry in row `i` is at least `i`. -/
theorem colLen_zero_restrictShape_le (T : BoundedSSYT (n + 1) μ) :
    (restrictShape T).colLen 0 ≤ n := by
  by_contra h
  have hmem : ((n, 0) : ℕ × ℕ) ∈ restrictShape T :=
    _root_.YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le h)
  obtain ⟨hμ, hlt⟩ := mem_restrictShape.mp hmem
  exact absurd (SemistandardYoungTableau.le_entry T.val hμ) (by omega)

/-- The sub-shape of small entries is one of the shapes the branching rule sums over. -/
theorem restrictShape_mem_interlacingShapes (T : BoundedSSYT (n + 1) μ) :
    restrictShape T ∈ YoungDiagram.interlacingShapes n μ :=
  YoungDiagram.mem_interlacingShapes.mpr
    ⟨interlacedBy_restrictShape T, colLen_zero_restrictShape_le T⟩

/-- **Erasing the top letter, as a filling**: keep the entries on the sub-shape `ν` of small
entries and drop the rest.  The shape is passed as a parameter, together with the equation
identifying it, so that the result lives in a type that does not depend on `T`.  Only the bounded
form `TauCeti.BoundedSSYT.restrict` is part of the interface. -/
private def restrictTableau (T : BoundedSSYT (n + 1) μ) (ν : _root_.YoungDiagram)
    (hν : restrictShape T = ν) : _root_.SemistandardYoungTableau ν where
  entry := fun i j => if ((i, j) : ℕ × ℕ) ∈ ν then T.val i j else 0
  row_weak' := fun {i j₁ j₂} hj hc => by
    have hc₁ : ((i, j₁) : ℕ × ℕ) ∈ ν := ν.up_left_mem le_rfl hj.le hc
    rw [ite_eq_left hc₁, ite_eq_left hc]
    exact T.val.row_weak hj ((mem_iff_of_restrictShape_eq hν).mp hc).1
  col_strict' := fun {i₁ i₂ j} hi hc => by
    have hc₁ : ((i₁, j) : ℕ × ℕ) ∈ ν := ν.up_left_mem hi.le le_rfl hc
    rw [ite_eq_left hc₁, ite_eq_left hc]
    exact T.val.col_strict hi ((mem_iff_of_restrictShape_eq hν).mp hc).1
  zeros' := fun {_ _} hc => ite_eq_right hc

/-- The entries of the filling underlying `TauCeti.BoundedSSYT.restrict`. -/
private theorem restrictTableau_apply (T : BoundedSSYT (n + 1) μ) (ν : _root_.YoungDiagram)
    (hν : restrictShape T = ν) (i j : ℕ) :
    restrictTableau T ν hν i j = if ((i, j) : ℕ × ℕ) ∈ ν then T.val i j else 0 :=
  (rfl)

/-- **Erasing the top letter**: a tableau of shape `μ` in the letters `{0, …, n}` restricts to a
tableau of shape `ν` in the letters `{0, …, n - 1}`, where `ν` is its sub-shape of small entries.
The shape is passed as a parameter, together with the equation identifying it, so that the result
lives in a type that does not depend on `T`. -/
def restrict (T : BoundedSSYT (n + 1) μ) (ν : _root_.YoungDiagram) (hν : restrictShape T = ν) :
    BoundedSSYT n ν :=
  ⟨restrictTableau T ν hν, fun i j hc => by
    rw [restrictTableau_apply, ite_eq_left hc]
    exact ((mem_iff_of_restrictShape_eq hν).mp hc).2⟩

/-- The entries of a restricted tableau. -/
@[simp]
theorem restrict_apply (T : BoundedSSYT (n + 1) μ) (ν : _root_.YoungDiagram)
    (hν : restrictShape T = ν) (i j : ℕ) :
    (restrict T ν hν).val i j = if ((i, j) : ℕ × ℕ) ∈ ν then T.val i j else 0 :=
  restrictTableau_apply T ν hν i j

/-- **Erasing the top letter changes no other multiplicity**: the cells of `μ` carrying a letter
smaller than the top letter `n` are exactly the cells of the sub-shape `ν`, and there the two
tableaux agree, so each such letter occupies as many cells of `ν` as it does of `μ`. -/
@[simp]
theorem content_restrict (T : BoundedSSYT (n + 1) μ) (hν : restrictShape T = ν) {i : ℕ}
    (hi : i < n) :
    SemistandardYoungTableau.content (restrict T ν hν).val i
      = SemistandardYoungTableau.content T.val i := by
  rw [SemistandardYoungTableau.content_apply, SemistandardYoungTableau.content_apply]
  have hcells : (ν.cells.filter fun c => (restrict T ν hν).val c.1 c.2 = i)
      = μ.cells.filter fun c => T.val c.1 c.2 = i := by
    ext c
    obtain ⟨a, b⟩ := c
    simp only [Finset.mem_filter, _root_.YoungDiagram.mem_cells, restrict_apply]
    grind [mem_iff_of_restrictShape_eq]
  rw [hcells]

/-- **Restoring the top letter, as a filling**: keep the entries of `T` on `ν` and write the letter
`n` on every cell of `μ / ν`.  Columns stay strict because `ν` interlaces `μ`, so no column of
`μ / ν` holds two cells.  Only the bounded form `TauCeti.BoundedSSYT.extend` is part of the
interface. -/
private def extendTableau (h : YoungDiagram.InterlacedBy μ ν) (T : BoundedSSYT n ν) :
    _root_.SemistandardYoungTableau μ where
  entry := fun i j =>
    if ((i, j) : ℕ × ℕ) ∈ ν then T.val i j else if ((i, j) : ℕ × ℕ) ∈ μ then n else 0
  row_weak' := fun {i j₁ j₂} hj hc => by
    by_cases hc₂ : ((i, j₂) : ℕ × ℕ) ∈ ν
    · have hc₁ : ((i, j₁) : ℕ × ℕ) ∈ ν := ν.up_left_mem le_rfl hj.le hc₂
      rw [ite_eq_left hc₁, ite_eq_left hc₂]
      exact T.val.row_weak hj hc₂
    · rw [ite_eq_right hc₂, ite_eq_left hc]
      by_cases hc₁ : ((i, j₁) : ℕ × ℕ) ∈ ν
      · rw [ite_eq_left hc₁]
        exact (entry_lt T hc₁).le
      · rw [ite_eq_right hc₁, ite_eq_left (μ.up_left_mem le_rfl hj.le hc)]
  col_strict' := fun {i₁ i₂ j} hi hc => by
    have hc₁ : ((i₁, j) : ℕ × ℕ) ∈ ν := h.mem_of_lt hi hc
    rw [ite_eq_left hc₁]
    by_cases hc₂ : ((i₂, j) : ℕ × ℕ) ∈ ν
    · rw [ite_eq_left hc₂]
      exact T.val.col_strict hi hc₂
    · rw [ite_eq_right hc₂, ite_eq_left hc]
      exact entry_lt T hc₁
  zeros' := fun {_ _} hc => by
    rw [ite_eq_right fun hν => hc (h.le hν), ite_eq_right hc]

/-- The entries of the filling underlying `TauCeti.BoundedSSYT.extend`. -/
private theorem extendTableau_apply (h : YoungDiagram.InterlacedBy μ ν) (T : BoundedSSYT n ν)
    (i j : ℕ) :
    extendTableau h T i j =
      if ((i, j) : ℕ × ℕ) ∈ ν then T.val i j else if ((i, j) : ℕ × ℕ) ∈ μ then n else 0 :=
  (rfl)

/-- **Restoring the top letter**: filling every cell of `μ / ν` with the letter `n` turns a tableau
of shape `ν` in `n` letters into a tableau of shape `μ` in `n + 1` letters. -/
def extend (h : YoungDiagram.InterlacedBy μ ν) (T : BoundedSSYT n ν) : BoundedSSYT (n + 1) μ :=
  ⟨extendTableau h T, fun i j hc => by
    rw [extendTableau_apply]
    by_cases hc₁ : ((i, j) : ℕ × ℕ) ∈ ν
    · rw [ite_eq_left hc₁]
      exact Nat.lt_succ_of_lt (entry_lt T hc₁)
    · rw [ite_eq_right hc₁, ite_eq_left hc]
      exact Nat.lt_succ_self n⟩

/-- The entries of an extended tableau. -/
@[simp]
theorem extend_apply (h : YoungDiagram.InterlacedBy μ ν) (T : BoundedSSYT n ν) (i j : ℕ) :
    (extend h T).val i j =
      if ((i, j) : ℕ × ℕ) ∈ ν then T.val i j else if ((i, j) : ℕ × ℕ) ∈ μ then n else 0 :=
  extendTableau_apply h T i j

/-- Restoring the top letter on the cells of `μ / ν` gives back `ν` as the sub-shape of small
entries. -/
@[simp]
theorem restrictShape_extend (h : YoungDiagram.InterlacedBy μ ν) (T : BoundedSSYT n ν) :
    restrictShape (extend h T) = ν := by
  ext c
  obtain ⟨i, j⟩ := c
  simp only [_root_.YoungDiagram.mem_cells, mem_restrictShape, extend_apply]
  grind [IsMemLE.le_iff_mem_imp_mem.mp h.le, entry_lt]

/-- **The branching bijection, fibrewise.**  The tableaux of shape `μ` in the letters `{0, …, n}`
whose sub-shape of small entries is a given `ν` are exactly the tableaux of shape `ν` in the
letters `{0, …, n - 1}`: erasing and restoring the top letter are mutually inverse. -/
def fiberEquiv (h : YoungDiagram.InterlacedBy μ ν) :
    {T : BoundedSSYT (n + 1) μ // restrictShape T = ν} ≃ BoundedSSYT n ν where
  toFun T := restrict T.val ν T.property
  invFun T := ⟨extend h T, restrictShape_extend h T⟩
  left_inv := by
    rintro ⟨T, hT⟩
    refine Subtype.ext (Subtype.ext (_root_.SemistandardYoungTableau.ext fun i j => ?_))
    rw [extend_apply, restrict_apply]
    by_cases hν : ((i, j) : ℕ × ℕ) ∈ ν
    · rw [ite_eq_left hν, ite_eq_left hν]
    · rw [ite_eq_right hν]
      by_cases hμ : ((i, j) : ℕ × ℕ) ∈ μ
      · rw [ite_eq_left hμ]
        have hnot : ¬ T.val i j < n := fun hlt => hν ((mem_iff_of_restrictShape_eq hT).mpr ⟨hμ,
            hlt⟩)
        have hlt := entry_lt T hμ
        have heq : T.val i j = n := by omega
        exact heq.symm
      · rw [ite_eq_right hμ]
        exact (T.val.zeros hμ).symm
  right_inv := by
    intro T
    refine Subtype.ext (_root_.SemistandardYoungTableau.ext fun i j => ?_)
    rw [restrict_apply, extend_apply]
    by_cases hν : ((i, j) : ℕ × ℕ) ∈ ν
    · rw [ite_eq_left hν, ite_eq_left hν]
    · rw [ite_eq_right hν]
      exact (T.val.zeros hν).symm

/-- The branching bijection erases the top letter. -/
@[simp]
theorem fiberEquiv_apply (h : YoungDiagram.InterlacedBy μ ν)
    (T : {T : BoundedSSYT (n + 1) μ // restrictShape T = ν}) :
    fiberEquiv h T = restrict T.val ν T.property :=
  (rfl)

/-- The inverse of the branching bijection restores the top letter. -/
@[simp]
theorem fiberEquiv_symm_apply (h : YoungDiagram.InterlacedBy μ ν) (T : BoundedSSYT n ν) :
    (fiberEquiv h).symm T = ⟨extend h T, restrictShape_extend h T⟩ :=
  (rfl)

/-- **The branching bijection.**  A tableau of shape `μ` in the letters `{0, …, n}` is a shape `ν`
interlacing `μ` with at most `n` rows together with a tableau of shape `ν` in the letters
`{0, …, n - 1}`, the top letter filling `μ / ν`: the total space of `fiberEquiv`. -/
def sigmaEquiv (n : ℕ) (μ : _root_.YoungDiagram) :
    (Σ ν : YoungDiagram.interlacingShapes n μ, BoundedSSYT n ν) ≃ BoundedSSYT (n + 1) μ :=
  (Equiv.sigmaCongrRight fun ν : YoungDiagram.interlacingShapes n μ =>
    ((Equiv.subtypeEquivRight fun _ => Subtype.ext_iff).trans
      (fiberEquiv (YoungDiagram.mem_interlacingShapes.mp ν.property).1)).symm).trans
    (Equiv.sigmaFiberEquiv fun T : BoundedSSYT (n + 1) μ =>
      (⟨restrictShape T, restrictShape_mem_interlacingShapes T⟩ :
        YoungDiagram.interlacingShapes n μ))

/-- The branching bijection restores the top letter. -/
@[simp]
theorem sigmaEquiv_apply (n : ℕ) (μ : _root_.YoungDiagram)
    (i : Σ ν : YoungDiagram.interlacingShapes n μ, BoundedSSYT n ν) :
    sigmaEquiv n μ i = extend (YoungDiagram.mem_interlacingShapes.mp i.1.property).1 i.2 := by
  simp [sigmaEquiv]

/-- The inverse of the branching bijection records the sub-shape of small entries and erases the
top letter. -/
@[simp]
theorem sigmaEquiv_symm_apply (n : ℕ) (μ : _root_.YoungDiagram) (T : BoundedSSYT (n + 1) μ) :
    (sigmaEquiv n μ).symm T =
      ⟨⟨restrictShape T, restrictShape_mem_interlacingShapes T⟩, restrict T _ rfl⟩ :=
  (rfl)

/-- **The branching decomposition of a sum over tableaux**: summing over the tableaux of shape `μ`
in the letters `{0, …, n}` is summing, over the shapes `ν` interlacing `μ` with at most `n` rows,
over the tableaux of shape `ν` in the letters `{0, …, n - 1}`. -/
theorem sum_eq_sum_interlacingShapes {M : Type*} [AddCommMonoid M] (n : ℕ)
    (μ : _root_.YoungDiagram) (f : ∀ ν : _root_.YoungDiagram, BoundedSSYT n ν → M) :
    ∑ T : BoundedSSYT (n + 1) μ, f (restrictShape T) (restrict T (restrictShape T) rfl)
      = ∑ ν ∈ YoungDiagram.interlacingShapes n μ, ∑ T : BoundedSSYT n ν, f ν T := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun T _ => restrictShape_mem_interlacingShapes T)
    (fun T => f (restrictShape T) (restrict T (restrictShape T) rfl))]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [Finset.sum_subtype (p := fun T : BoundedSSYT (n + 1) μ => restrictShape T = ν) _
    (fun T => by simp)]
  refine Fintype.sum_equiv (fiberEquiv (YoungDiagram.mem_interlacingShapes.mp hν).1) _ _
    fun T => ?_
  obtain ⟨T, hT⟩ := T
  subst hT
  rfl

/-- **The branching rule for the number of tableaux**: the tableaux of shape `μ` in `n + 1` letters
are counted by the tableaux of the shapes interlacing `μ`, written in `n` letters.  The statement
is purely combinatorial; when `μ` has at most `n + 1` rows it is, over `ℂ`, the counting shadow of
the multiplicity-free `GLₙ₊₁ ↓ GLₙ` branching of the irreducible of highest weight `μ`, whose
dimension is the number of such tableaux. -/
theorem card_eq_sum_interlacingShapes (n : ℕ) (μ : _root_.YoungDiagram) :
    Fintype.card (BoundedSSYT (n + 1) μ)
      = ∑ ν ∈ YoungDiagram.interlacingShapes n μ, Fintype.card (BoundedSSYT n ν) := by
  simpa using sum_eq_sum_interlacingShapes n μ fun _ _ => (1 : ℕ)

end BoundedSSYT

end TauCeti
