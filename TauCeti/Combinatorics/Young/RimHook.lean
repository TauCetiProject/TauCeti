/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.Combinatorics.Young.Corner
import TauCeti.Combinatorics.Young.Covers
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Data.Finset.Card
import TauCeti.Data.Finset.Image

/-!
# Rim hooks of a Young diagram

A **rim hook** (border strip, ribbon) of a Young diagram `μ` is a skew shape `μ / ν` that is
edge-connected and contains no `2 × 2` block.  Removing rim hooks is the recursion behind the
Murnaghan--Nakayama rule for the characters of the symmetric group, and the same move read on
beta-numbers is the abacus.

## The definition, and why it is the geometric one

The rows of a skew shape are intervals: row `i` of `μ / ν` is the set of columns
`[ν.rowLen i, μ.rowLen i)`.  So `μ / ν` is edge-connected exactly when the rows it meets form an
interval and two consecutive such rows overlap in a column, `ν.rowLen i < μ.rowLen (i + 1)`; and
it contains no `2 × 2` block exactly when two consecutive such rows overlap in at most one column,
`μ.rowLen (i + 1) ≤ ν.rowLen i + 1`.  `YoungDiagram.IsRimHook` therefore asks for `ν ≤ μ` with
`ν ≠ μ`, for the rows met by `μ / ν` to be `Set.OrdConnected`, and for
`μ.rowLen (i + 1) = ν.rowLen i + 1` at two consecutive rows the shape meets.

That the definition really says "connected, and no `2 × 2` block" is not left to the prose.  The
two geometric conditions are proved from it in `YoungDiagram.IsRimHook.mem_succ_succ_of_notMem` (no
cell of `μ / ν` has its diagonal neighbour in `μ / ν`, which for a skew shape is exactly
`2 × 2`-freeness, since a `2 × 2` block contains such a pair) and
`YoungDiagram.IsRimHook.mem_succ_rowLen` (consecutive rows met by the shape share a column, so the
shape is connected), and `YoungDiagram.isRimHook_of_forall` recovers the definition from them.

## Removing a rim hook is a move of one beta-number

Let `μ / ν` be a rim hook occupying the rows `a ≤ i ≤ b`.  Its row lengths satisfy
`ν.rowLen i = μ.rowLen (i + 1) - 1` for `a ≤ i < b`, so the beta-numbers of `ν` relative to a
bound `r > b` are those of `μ` with the value at `a` deleted, the values between shifted up by one
index, and the single new value

`ν.betaNumber r b = μ.betaNumber r a - (μ.card - ν.card)`.

Removing a rim hook of size `s` is thus exactly the move of one bead down `s` places on the
abacus, and the **height** `b - a` of the rim hook, one less than the number of rows it meets,
counts the beads the moving bead jumps over.  Both statements are proved here:
`YoungDiagram.IsRimHook.card_add_betaNumber` and
`YoungDiagram.IsRimHook.card_filter_betaNumber`.

## Main definitions

* `YoungDiagram.IsRimHook`: the skew shape `μ / ν` is a rim hook.  As in
  `YoungDiagram.InterlacedBy`, the ambient shape is written first.
* `YoungDiagram.RemovesHook`: removal of a rim hook of a specified size.
* `YoungDiagram.rimHookRows`: the rows met by `μ / ν`.
* `YoungDiagram.rimHookHeight`: one less than the number of rows met by `μ / ν`.

## Main results

* `YoungDiagram.IsCorner.isRimHook_erase` and
  `YoungDiagram.IsRimHook.exists_isCorner_of_card_succ`: the rim hooks with one cell are exactly
  the erasures of corners, of height `0` (`YoungDiagram.IsCorner.rimHookHeight_erase`), and
  `YoungDiagram.sum_isRimHook_ofPartition_eq_sum_corners` turns a sum over them into a sum over
  the corners.
* `YoungDiagram.removesHook_one_iff_covBy`: removing a rim hook with one cell is stepping down one
  cover in Young's lattice.
* `YoungDiagram.IsRimHook.mem_succ_succ_of_notMem`, `YoungDiagram.IsRimHook.mem_succ_rowLen` and
  `YoungDiagram.isRimHook_of_forall`: the geometric reading of the definition.
* `YoungDiagram.IsRimHook.exists_rimHookRows_eq_Icc`: a rim hook meets a contiguous block of rows.
* `YoungDiagram.IsRimHook.card_add_rowLen`: the number of cells of a rim hook is
  `μ.rowLen a - ν.rowLen b` plus its height, stated without truncated subtraction.
* `YoungDiagram.IsRimHook.card_add_betaNumber`: removing a rim hook lowers one beta-number by the
  number of cells removed, with `YoungDiagram.betaNumber_eq_of_notMem_rimHookRows` and
  `YoungDiagram.IsRimHook.betaNumber_eq_betaNumber_succ` describing the other beta-numbers.
* `YoungDiagram.IsRimHook.card_filter_betaNumber`: the height of a rim hook is the number of
  beta-numbers of `μ` that the moved bead jumps over.
* `YoungDiagram.removesHook_iff_betaSet`: removing a rim hook of size `p` moves one bead
  from `x + p` to a gap at `x` when the display covers the rows of the outer diagram.
* `YoungDiagram.IsRimHook.update_betaNumber_eq_comp_cycleIcc`: the beta-numbers of `ν` with the
  bead of the bottom row raised are those of `μ`, rearranged by the cycle of the rows the hook
  meets, whose sign is `(-1)` to the height.
* `YoungDiagram.exists_isRimHook_rimHookRows_eq_Icc`,
  `YoungDiagram.IsRimHook.betaNumber_ne_betaNumber_add` and
  `YoungDiagram.IsRimHook.eq_of_card_eq_of_rimHookRows_eq_Icc`: conversely, raising a bead of `ν`
  to a free position adds a rim hook with that bottom row, every rim hook arises this way, and it is
  determined by its bottom row and size.  So the rim hooks of size `s` that can be added to `ν`
  correspond to the beads of `ν` that can move up `s` places.
* `YoungDiagram.exists_isRimHook_of_rowLen`: every sequence of positive row lengths is realised by
  a rim hook occupying a prescribed block of rows.
* `YoungDiagram.IsRimHook.exists_cells_sdiff_eq_image_add_of_rowLen_eq`: two rim hooks with the
  same numbers of cells in consecutive rows have cell sets that differ by a translation of `ℤ²`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I, Section
  1, Example 8, for border strips and their description by beta-numbers.
* [B. E. Sagan, *The Symmetric Group*][sagan2001], Section 4.10, for rim hooks, their heights and
  the Murnaghan--Nakayama rule.
-/

public section

namespace YoungDiagram

variable {μ ν : YoungDiagram} {a b i j r : ℕ} {c : ℕ × ℕ}

/-! ### The definition -/

/-- The skew shape `μ / ν` is a **rim hook** (border strip): it is nonempty, edge-connected, and
contains no `2 × 2` block.  The conditions are recorded on row lengths, which is where the
geometry lands for a skew shape; see `YoungDiagram.IsRimHook.mem_succ_succ_of_notMem`,
`YoungDiagram.IsRimHook.mem_succ_rowLen` and `YoungDiagram.isRimHook_of_forall` for the
equivalence with the geometric conditions.  As in `YoungDiagram.InterlacedBy`, the ambient shape
is written first. -/
structure IsRimHook (μ ν : YoungDiagram) : Prop where
  /-- The removed shape is a sub-diagram. -/
  le : ν ≤ μ
  /-- The skew shape is nonempty. -/
  ne : ν ≠ μ
  /-- The rows met by the skew shape form an interval, so the shape is connected across rows. -/
  ordConnected : {i | ν.rowLen i < μ.rowLen i}.OrdConnected
  /-- Two consecutive rows met by the skew shape overlap in exactly one column. -/
  rowLen_succ : ∀ i, ν.rowLen i < μ.rowLen i → ν.rowLen (i + 1) < μ.rowLen (i + 1) →
    μ.rowLen (i + 1) = ν.rowLen i + 1

namespace IsRimHook

/-- A rim hook has at least one cell. -/
theorem card_lt (h : IsRimHook μ ν) : ν.card < μ.card :=
  Finset.card_lt_card (cells_ssubset_iff.mpr (lt_of_le_of_ne h.le h.ne))

end IsRimHook

/-! ### The geometry: connected, and no `2 × 2` block -/

/-- **A rim hook contains no `2 × 2` block**: the diagonal neighbour of a cell of `μ / ν` is never
a cell of `μ / ν`.  For a skew shape that is exactly `2 × 2`-freeness, because `μ` and `ν` are
lower sets, so a `2 × 2` block of `μ / ν` contains such a pair as its top-left and bottom-right
cells. -/
theorem IsRimHook.mem_succ_succ_of_notMem (h : IsRimHook μ ν) (hμ : (i, j) ∈ μ) (hν : (i, j) ∉ ν)
    (hμ' : (i + 1, j + 1) ∈ μ) : (i + 1, j + 1) ∈ ν := by
  rw [mem_iff_lt_rowLen] at hμ hν hμ' ⊢
  by_contra hν'
  have := h.rowLen_succ i (by omega) (by omega)
  omega

/-- **A rim hook is connected across rows**: if the rows `i` and `i + 1` both meet `μ / ν`, then
the cell `(i + 1, ν.rowLen i)` lies in `μ / ν`, directly below the cell `(i, ν.rowLen i)` of
`μ / ν`.  So consecutive rows met by the shape share a column. -/
theorem IsRimHook.mem_succ_rowLen (h : IsRimHook μ ν) (hi : ν.rowLen i < μ.rowLen i)
    (hi' : ν.rowLen (i + 1) < μ.rowLen (i + 1)) :
    (i + 1, ν.rowLen i) ∈ μ ∧ (i + 1, ν.rowLen i) ∉ ν := by
  have hstep := h.rowLen_succ i hi hi'
  have := ν.rowLen_anti i (i + 1) (Nat.le_succ i)
  simp only [mem_iff_lt_rowLen]
  omega

/-- The two geometric conditions characterize rim hooks: a nonempty skew shape `μ / ν` whose rows
form an interval, which contains no `2 × 2` block and whose consecutive rows overlap, is a rim
hook.  This is the converse of `YoungDiagram.IsRimHook.mem_succ_succ_of_notMem` and
`YoungDiagram.IsRimHook.mem_succ_rowLen`. -/
theorem isRimHook_of_forall (hle : ν ≤ μ) (hne : ν ≠ μ)
    (hoc : {i | ν.rowLen i < μ.rowLen i}.OrdConnected)
    (hblock : ∀ i j, (i, j) ∈ μ → (i, j) ∉ ν → (i + 1, j + 1) ∈ μ → (i + 1, j + 1) ∈ ν)
    (hconn : ∀ i, ν.rowLen i < μ.rowLen i → ν.rowLen (i + 1) < μ.rowLen (i + 1) →
      (i + 1, ν.rowLen i) ∈ μ) :
    IsRimHook μ ν where
  le := hle
  ne := hne
  ordConnected := hoc
  rowLen_succ := fun i hi hi' => by
    have hover := mem_iff_lt_rowLen.mp (hconn i hi hi')
    have hanti := ν.rowLen_anti i (i + 1) (Nat.le_succ i)
    by_contra hne'
    have hmem : ((i, ν.rowLen i) : ℕ × ℕ) ∈ μ := mem_iff_lt_rowLen.mpr hi
    have hnotmem : ((i, ν.rowLen i) : ℕ × ℕ) ∉ ν := by
      rw [mem_iff_lt_rowLen]; omega
    have hdiag : ((i + 1, ν.rowLen i + 1) : ℕ × ℕ) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
    have := mem_iff_lt_rowLen.mp (hblock i _ hmem hnotmem hdiag)
    omega

/-! ### The rows a rim hook meets -/

/-- The rows met by the skew shape `μ / ν`: the rows in which `ν` is strictly shorter than `μ`. -/
def rimHookRows (μ ν : YoungDiagram) : Finset ℕ :=
  (Finset.range (μ.colLen 0)).filter fun i => ν.rowLen i < μ.rowLen i

@[simp]
theorem mem_rimHookRows : i ∈ μ.rimHookRows ν ↔ ν.rowLen i < μ.rowLen i := by
  simp only [rimHookRows, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨rowLen_pos_iff.mp (by omega), h⟩⟩

/-- Outside the rows it meets, the skew shape `μ / ν` is empty, so `ν` and `μ` agree there. -/
theorem rowLen_eq_of_notMem_rimHookRows (hle : ν ≤ μ) (hi : i ∉ μ.rimHookRows ν) :
    ν.rowLen i = μ.rowLen i :=
  le_antisymm (rowLen_le_of_le hle i) (Nat.not_lt.mp (mt mem_rimHookRows.mpr hi))

/-- One less than the number of rows the skew shape `μ / ν` meets.  For a rim hook this is its
**height**, the sign exponent in the Murnaghan--Nakayama rule. -/
def rimHookHeight (μ ν : YoungDiagram) : ℕ := (μ.rimHookRows ν).card - 1

/-- The height of a rim hook occupying the rows `a ≤ i ≤ b` is `b - a`. -/
theorem rimHookHeight_eq_sub (hab : μ.rimHookRows ν = Finset.Icc a b) :
    μ.rimHookHeight ν = b - a := by
  rw [rimHookHeight, hab, Nat.card_Icc]
  omega

namespace IsRimHook

/-- A rim hook meets at least one row. -/
theorem rimHookRows_nonempty (h : IsRimHook μ ν) : (μ.rimHookRows ν).Nonempty := by
  by_contra hc
  rw [Finset.not_nonempty_iff_eq_empty] at hc
  refine h.ne (rowLen_injective (funext fun i => ?_))
  exact rowLen_eq_of_notMem_rimHookRows h.le (by rw [hc]; simp)

/-- **A rim hook meets a contiguous block of rows.** -/
theorem exists_rimHookRows_eq_Icc (h : IsRimHook μ ν) :
    ∃ a b, a ≤ b ∧ μ.rimHookRows ν = Finset.Icc a b := by
  have hne := h.rimHookRows_nonempty
  refine ⟨(μ.rimHookRows ν).min' hne, (μ.rimHookRows ν).max' hne,
    Finset.min'_le _ _ ((μ.rimHookRows ν).max'_mem hne), ?_⟩
  ext i
  refine ⟨fun hi => Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩,
    fun hi => mem_rimHookRows.mpr ?_⟩
  exact h.ordConnected.out' (mem_rimHookRows.mp ((μ.rimHookRows ν).min'_mem hne))
    (mem_rimHookRows.mp ((μ.rimHookRows ν).max'_mem hne)) (Finset.mem_Icc.mp hi)

/-- The block of rows a rim hook meets is a nonempty interval. -/
theorem le_of_rimHookRows_eq_Icc (h : IsRimHook μ ν) (hab : μ.rimHookRows ν = Finset.Icc a b) :
    a ≤ b := by
  obtain ⟨i, hi⟩ := h.rimHookRows_nonempty
  rw [hab, Finset.mem_Icc] at hi
  omega

end IsRimHook

/-- Every row of the block a rim hook meets really is met by it. -/
theorem rowLen_lt_of_rimHookRows_eq_Icc (hab : μ.rimHookRows ν = Finset.Icc a b)
    (hai : a ≤ i) (hib : i ≤ b) : ν.rowLen i < μ.rowLen i :=
  mem_rimHookRows.mp (by rw [hab]; exact Finset.mem_Icc.mpr ⟨hai, hib⟩)

/-! ### The number of cells of a rim hook -/

/-- The telescoping computation behind `YoungDiagram.IsRimHook.card_add_rowLen`, isolated from
Young diagrams: if `f (i + 1) = g i + 1` throughout `[a, b)`, then the sums of `f` and of `g` over
`[a, b]` differ by `f a - g b` plus `b - a`.  Both sides are written additively, so that no
truncated subtraction appears. -/
private theorem sum_Icc_add_eq (f g : ℕ → ℕ) (hab : a ≤ b)
    (hstep : ∀ i, a ≤ i → i < b → f (i + 1) = g i + 1) :
    (∑ i ∈ Finset.Icc a b, f i) + g b + a = (∑ i ∈ Finset.Icc a b, g i) + f a + b := by
  suffices H : ∀ n, (∀ i, a ≤ i → i < a + n → f (i + 1) = g i + 1) →
      (∑ i ∈ Finset.Icc a (a + n), f i) + g (a + n) + a
        = (∑ i ∈ Finset.Icc a (a + n), g i) + f a + (a + n) by
    obtain ⟨n, rfl⟩ : ∃ n, b = a + n := ⟨b - a, by omega⟩
    exact H n hstep
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
    omega
  | succ n ih =>
    intro hstep
    have hrw : a + (n + 1) = a + n + 1 := by omega
    rw [hrw, Finset.sum_Icc_succ_top (by omega : a ≤ a + n + 1),
      Finset.sum_Icc_succ_top (by omega : a ≤ a + n + 1)]
    have hstep' := hstep (a + n) (by omega) (by omega)
    have hih := ih fun i hi hib => hstep i hi (by omega)
    omega

namespace IsRimHook

/-- **The number of cells of a rim hook.**  A rim hook meeting the rows `a ≤ i ≤ b` has
`(μ.rowLen a - ν.rowLen b) + (b - a)` cells: the rows contribute the drop in row length from the
top row of the hook to its bottom row, plus one extra cell for each step down.  The statement is
additive, so that no truncated subtraction appears. -/
theorem card_add_rowLen (h : IsRimHook μ ν) (hab : μ.rimHookRows ν = Finset.Icc a b) :
    μ.card + ν.rowLen b + a = ν.card + μ.rowLen a + b := by
  have hle := h.le_of_rimHookRows_eq_Icc hab
  have hb := rowLen_lt_of_rimHookRows_eq_Icc hab hle le_rfl
  have hbcol : b < μ.colLen 0 := rowLen_pos_iff.mp (by omega)
  obtain ⟨N, hμN, hνN⟩ : ∃ N, μ.colLen 0 ≤ N ∧ ν.colLen 0 ≤ N :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hsub : Finset.Icc a b ⊆ Finset.range N := fun i hi =>
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 (lt_of_lt_of_le hbcol hμN))
  have hμcard : μ.card = ∑ i ∈ Finset.range N, μ.rowLen i := card_eq_sum_range_rowLen μ hμN
  have hνcard : ν.card = ∑ i ∈ Finset.range N, ν.rowLen i := card_eq_sum_range_rowLen ν hνN
  have hμsplit := Finset.sum_sdiff (f := μ.rowLen) hsub
  have hνsplit := Finset.sum_sdiff (f := ν.rowLen) hsub
  have houter : ∑ i ∈ Finset.range N \ Finset.Icc a b, μ.rowLen i
      = ∑ i ∈ Finset.range N \ Finset.Icc a b, ν.rowLen i :=
    Finset.sum_congr rfl fun i hi =>
      (rowLen_eq_of_notMem_rimHookRows h.le (by rw [hab]; exact (Finset.mem_sdiff.mp hi).2)).symm
  have hkey := sum_Icc_add_eq μ.rowLen ν.rowLen hle fun i hai hib =>
    h.rowLen_succ i (rowLen_lt_of_rimHookRows_eq_Icc hab hai (by omega))
      (rowLen_lt_of_rimHookRows_eq_Icc hab (by omega) (by omega))
  omega

/-- The height of a rim hook is smaller than its number of cells: a rim hook with `s` cells meets
at most `s` rows. -/
theorem card_add_rimHookHeight_lt (h : IsRimHook μ ν) : ν.card + μ.rimHookHeight ν < μ.card := by
  obtain ⟨a, b, hle, hab⟩ := h.exists_rimHookRows_eq_Icc
  have hcard := h.card_add_rowLen hab
  have hb := rowLen_lt_of_rimHookRows_eq_Icc hab hle le_rfl
  have hanti := μ.rowLen_anti a b hle
  rw [rimHookHeight_eq_sub hab]
  omega

end IsRimHook

/-! ### Rim hooks with one cell are the erasures of corners -/

/-- Erasing a corner of `μ` leaves a rim hook.  This is the nontrivial witness that
`YoungDiagram.IsRimHook` is satisfiable, and the size-one case of the Murnaghan--Nakayama
recursion. -/
theorem IsCorner.isRimHook_erase (hc : IsCorner μ c) : IsRimHook μ (erase μ c) := by
  have hpos : 0 < μ.rowLen c.1 := by rw [hc.rowLen_eq_snd_add_one]; omega
  -- Erasing a corner shortens its own row and no other, so the skew shape is the single cell `c`.
  have hmem : ∀ k, (erase μ c).rowLen k < μ.rowLen k → k = c.1 := fun k hk => by
    rw [hc.rowLen_erase] at hk
    split at hk
    · next hck => exact hck.symm
    · omega
  have hc1 : (erase μ c).rowLen c.1 < μ.rowLen c.1 := by
    rw [hc.rowLen_erase]
    split
    · omega
    · next hck => exact absurd rfl hck
  refine ⟨erase_le μ c, fun heq => ?_, ⟨fun x hx y hy z hz => ?_⟩, fun i hi hi' => ?_⟩
  · have hcard := hc.card_erase
    rw [heq] at hcard
    omega
  · have hxc := hmem x hx
    have hyc := hmem y hy
    obtain ⟨hxz, hzy⟩ := Set.mem_Icc.mp hz
    -- Both endpoints are the corner's row, so the row `z` between them is that row too.
    have hzc : z = c.1 := by omega
    subst hzc
    exact hc1
  · have h1 := hmem i hi
    have h2 := hmem (i + 1) hi'
    omega

/-- Conversely, a rim hook with a single cell is the erasure of a corner. -/
theorem IsRimHook.exists_isCorner_of_card_succ (h : IsRimHook μ ν) (hcard : ν.card + 1 = μ.card) :
    ∃ c, IsCorner μ c ∧ ν = erase μ c := by
  obtain ⟨a, b, hle, hab⟩ := h.exists_rimHookRows_eq_Icc
  have hcard' := h.card_add_rowLen hab
  have hb := rowLen_lt_of_rimHookRows_eq_Icc hab hle le_rfl
  have hanti := μ.rowLen_anti a b hle
  have hba : a = b := by omega
  subst hba
  have hnext : ν.rowLen (a + 1) = μ.rowLen (a + 1) :=
    rowLen_eq_of_notMem_rimHookRows h.le (by
      rw [hab]; simp only [Finset.mem_Icc, not_and, not_le]; omega)
  have hnextle := ν.rowLen_anti a (a + 1) (Nat.le_succ a)
  have hcorner : IsCorner μ (a, μ.rowLen a - 1) := by
    refine (isCorner_def μ _).mpr ⟨mem_iff_lt_rowLen.mpr (by omega), ?_, ?_⟩
    · simp only [mem_iff_lt_rowLen]; omega
    · simp only [mem_iff_lt_rowLen]; omega
  refine ⟨_, hcorner, rowLen_injective (funext fun i => ?_)⟩
  rw [hcorner.rowLen_erase]
  split
  · next hai =>
    have hai' : a = i := hai
    subst hai'
    omega
  · next hai =>
    have hai' : a ≠ i := hai
    exact rowLen_eq_of_notMem_rimHookRows h.le
      (by rw [hab]; simp only [Finset.mem_Icc, not_and, not_le]; omega)

/-- A rim hook with one cell meets one row, so its height is `0`. -/
@[simp]
theorem IsCorner.rimHookHeight_erase (hc : IsCorner μ c) : μ.rimHookHeight (erase μ c) = 0 := by
  have hlt := hc.isRimHook_erase.card_add_rimHookHeight_lt
  have hcard := hc.card_erase
  omega

open scoped Classical in
/-- **Summing over the rim hooks with one cell.**  For a diagram `μ` with `m + 1` cells, a sum over
the partitions `τ` of `m` whose diagram leaves a rim hook in `μ` is a sum over the corners of `μ`,
the diagram of `τ` being `μ` with that corner erased.  This is the form of the size-one case of the
Murnaghan--Nakayama recursion. -/
theorem sum_isRimHook_ofPartition_eq_sum_corners {M : Type*} [AddCommMonoid M] {m : ℕ}
    (hμ : μ.card = m + 1) (g : YoungDiagram → M) :
    ∑ τ : m.Partition with IsRimHook μ (ofPartition τ), g (ofPartition τ)
      = ∑ c ∈ corners μ, g (erase μ c) := by
  have hcard : ∀ c ∈ corners μ, (erase μ c).card = m := fun c hc => by
    have := (mem_corners.mp hc).card_erase
    omega
  symm
  refine Finset.sum_bij (fun c hc => (erase μ c).toPartition (hcard c hc)) (fun c hc => ?_)
    (fun c hc c' hc' h => ?_) (fun τ hτ => ?_) fun c hc => by rw [ofPartition_toPartition]
  · simpa [ofPartition_toPartition] using (mem_corners.mp hc).isRimHook_erase
  · refine ((erase_inj (mem_corners.mp hc).mem).mp ?_)
    simpa only [ofPartition_toPartition] using congrArg ofPartition h
  · obtain ⟨c, hc, heq⟩ := (Finset.mem_filter.mp hτ).2.exists_isCorner_of_card_succ
      (by rw [card_ofPartition, hμ])
    exact ⟨c, mem_corners.mpr hc, ofPartition_injective (by rw [ofPartition_toPartition, heq])⟩

/-! ### Removing a rim hook moves one beta-number -/

/-- Outside the rows the skew shape `μ / ν` meets, the beta-numbers are unchanged. -/
theorem betaNumber_eq_of_notMem_rimHookRows (hle : ν ≤ μ) (hi : i ∉ μ.rimHookRows ν) :
    ν.betaNumber r i = μ.betaNumber r i := by
  rw [betaNumber_def, betaNumber_def, rowLen_eq_of_notMem_rimHookRows hle hi]

namespace IsRimHook

/-- Inside the block of rows a rim hook meets, and above its bottom row, the beta-numbers of `ν`
are those of `μ` shifted up by one index: the moving bead has vacated position `a`, and the beads
it passes keep their values. -/
theorem betaNumber_eq_betaNumber_succ (h : IsRimHook μ ν)
    (hab : μ.rimHookRows ν = Finset.Icc a b) (hai : a ≤ i) (hib : i < b) (hbr : b < r) :
    ν.betaNumber r i = μ.betaNumber r (i + 1) := by
  have hstep := h.rowLen_succ i (rowLen_lt_of_rimHookRows_eq_Icc hab hai (by omega))
    (rowLen_lt_of_rimHookRows_eq_Icc hab (by omega) (by omega))
  rw [betaNumber_def, betaNumber_def, hstep]
  omega

/-- **Removing a rim hook lowers one beta-number by the number of cells removed.**  The bead at
position `a` moves down `μ.card - ν.card` places, landing at position `b`.  The statement is
additive, so that no truncated subtraction appears. -/
theorem card_add_betaNumber (h : IsRimHook μ ν) (hab : μ.rimHookRows ν = Finset.Icc a b)
    (hbr : b < r) : ν.card + μ.betaNumber r a = μ.card + ν.betaNumber r b := by
  have hle := h.le_of_rimHookRows_eq_Icc hab
  have hcard := h.card_add_rowLen hab
  rw [betaNumber_def, betaNumber_def]
  omega

/-- **The height of a rim hook counts the beads the moving bead jumps over.**  The beta-numbers of
`μ` lying strictly between the new value `ν.betaNumber r b` and the old value `μ.betaNumber r a`
are exactly those of the rows `a < i ≤ b`, so there are `μ.rimHookHeight ν` of them. -/
theorem card_filter_betaNumber (h : IsRimHook μ ν) (hab : μ.rimHookRows ν = Finset.Icc a b)
    (hbr : b < r) :
    ((Finset.range r).filter fun i => ν.betaNumber r b < μ.betaNumber r i ∧
        μ.betaNumber r i < μ.betaNumber r a).card = μ.rimHookHeight ν := by
  have hle := h.le_of_rimHookRows_eq_Icc hab
  have har : a < r := by omega
  have hb := rowLen_lt_of_rimHookRows_eq_Icc hab hle le_rfl
  have hbeta : ν.betaNumber r b < μ.betaNumber r b := by
    rw [betaNumber_def, betaNumber_def]; omega
  have hfilter : ((Finset.range r).filter fun i => ν.betaNumber r b < μ.betaNumber r i ∧
      μ.betaNumber r i < μ.betaNumber r a) = Finset.Icc (a + 1) b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hir, hlow, hhigh⟩
      refine ⟨?_, ?_⟩
      · rcases Nat.lt_or_ge a i with h1 | h1
        · omega
        · exfalso
          rcases eq_or_lt_of_le h1 with rfl | h2
          · omega
          · have := μ.betaNumber_lt_betaNumber h2 har
            omega
      · by_contra hib'
        have hib : b < i := Nat.not_le.mp hib'
        have hνi : ν.betaNumber r i = μ.betaNumber r i :=
          betaNumber_eq_of_notMem_rimHookRows h.le
            (by rw [hab]; simp only [Finset.mem_Icc, not_and, not_le]; omega)
        have := ν.betaNumber_lt_betaNumber hib hir
        omega
    · rintro ⟨hai, hib⟩
      refine ⟨by omega, ?_, μ.betaNumber_lt_betaNumber (by omega) (by omega)⟩
      rcases eq_or_lt_of_le hib with rfl | hlt
      · exact hbeta
      · exact hbeta.trans (μ.betaNumber_lt_betaNumber hlt (by omega))
  rw [hfilter, Nat.card_Icc, rimHookHeight_eq_sub hab]
  omega

end IsRimHook

/-! ### Adding a rim hook moves one bead up -/

namespace IsRimHook

/-- **Adding a rim hook, read on all the beta-numbers at once.**  Let `μ / ν` be a rim hook
meeting the rows `a ≤ i ≤ b`.  Raising the beta-number of `ν` at the bottom row `b` by the number
of cells of the hook gives the beta-numbers of `μ`, rearranged by the cycle
`a ↦ a + 1 ↦ ⋯ ↦ b ↦ a` of the rows the hook meets.  That cycle has sign `(-1) ^ (b - a)`, the
sign of the height of the hook (`Fin.sign_cycleIcc_of_le`). -/
theorem update_betaNumber_eq_comp_cycleIcc (h : IsRimHook μ ν)
    (hab : μ.rimHookRows ν = Finset.Icc a b) (hbr : b < r) :
    Function.update (fun i : Fin r => ν.betaNumber r i) ⟨b, hbr⟩
        (ν.betaNumber r b + (μ.card - ν.card)) =
      (fun i : Fin r => μ.betaNumber r i) ∘
        Fin.cycleIcc ⟨a, (h.le_of_rimHookRows_eq_Icc hab).trans_lt hbr⟩ ⟨b, hbr⟩ := by
  have hle := h.le_of_rimHookRows_eq_Icc hab
  have hcard := h.card_add_betaNumber hab hbr
  have hlt := h.card_lt
  have : NeZero r := ⟨by omega⟩
  funext ⟨i, hi⟩
  have hout : i < a ∨ b < i → ν.betaNumber r i = μ.betaNumber r i := fun hi' =>
    betaNumber_eq_of_notMem_rimHookRows h.le (by rw [hab]; simp only [Finset.mem_Icc]; omega)
  simp only [Function.comp_apply]
  rcases lt_or_ge i a with hia | hai
  · rw [Fin.cycleIcc_of_lt (Fin.mk_lt_mk.mpr hia),
      Function.update_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega)]
    exact hout (Or.inl hia)
  rcases lt_trichotomy i b with hib | rfl | hbi
  · rw [Fin.cycleIcc_of_ge_of_lt (Fin.mk_le_mk.mpr hai) (Fin.mk_lt_mk.mpr hib),
      Function.update_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega), Fin.val_add,
      Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega : i + 1 < r)]
    exact h.betaNumber_eq_betaNumber_succ hab hai hib hbr
  · rw [Fin.cycleIcc_of_last (Fin.mk_le_mk.mpr hle), Function.update_self]
    dsimp only
    omega
  · rw [Fin.cycleIcc_of_gt (Fin.mk_lt_mk.mpr hbi),
      Function.update_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega)]
    exact hout (Or.inr hbi)

/-- The bottom row of a rim hook lies above the first empty row of the larger diagram. -/
theorem lt_colLen_of_rimHookRows_eq_Icc (h : IsRimHook μ ν)
    (hab : μ.rimHookRows ν = Finset.Icc a b) : b < μ.colLen 0 := by
  have hb := rowLen_lt_of_rimHookRows_eq_Icc hab (h.le_of_rimHookRows_eq_Icc hab) le_rfl
  exact rowLen_pos_iff.mp (by omega)

/-- **A rim hook is determined by its size and its bottom row.**  Two rim hooks `μ₁ / ν` and
`μ₂ / ν` with the same number of cells and the same bottom row have the same larger diagram: by
`YoungDiagram.IsRimHook.update_betaNumber_eq_comp_cycleIcc` the beta-numbers of `μ₁` and of `μ₂`
are rearrangements of the same family, and a strictly decreasing family is determined by its set
of values. -/
theorem eq_of_card_eq_of_rimHookRows_eq_Icc {μ₁ μ₂ : YoungDiagram} {a₁ a₂ : ℕ} (h₁ : IsRimHook μ₁ ν)
    (h₂ : IsRimHook μ₂ ν) (hcard : μ₁.card = μ₂.card)
    (hab₁ : μ₁.rimHookRows ν = Finset.Icc a₁ b) (hab₂ : μ₂.rimHookRows ν = Finset.Icc a₂ b) :
    μ₁ = μ₂ := by
  set r := max (μ₁.colLen 0) (μ₂.colLen 0)
  have hbr : b < r := (h₁.lt_colLen_of_rimHookRows_eq_Icc hab₁).trans_le (le_max_left _ _)
  have hu := (h₁.update_betaNumber_eq_comp_cycleIcc hab₁ hbr).symm.trans
    (hcard ▸ h₂.update_betaNumber_eq_comp_cycleIcc hab₂ hbr)
  have hanti : ∀ μ : YoungDiagram, StrictAnti fun i : Fin r => μ.betaNumber r i :=
    fun μ _ _ hij => μ.betaNumber_lt_betaNumber hij (Fin.is_lt _)
  have hrange := congrArg Set.range hu
  rw [EquivLike.range_comp, EquivLike.range_comp,
    (hanti μ₁).range_inj_of_wellFoundedGT (hanti μ₂)] at hrange
  exact eq_of_betaNumber_eq (le_max_left _ _) (le_max_right _ _)
    fun i hi => congrFun hrange ⟨i, hi⟩

/-- **The bead moved by a rim hook lands on a free position**: raising the beta-number of `ν` at
the bottom row of a rim hook `μ / ν` by the number of cells of the hook gives a value that is not
a beta-number of `ν`.  This is the converse of
`YoungDiagram.exists_isRimHook_rimHookRows_eq_Icc`. -/
theorem betaNumber_ne_betaNumber_add (h : IsRimHook μ ν)
    (hab : μ.rimHookRows ν = Finset.Icc a b) (hir : i < r) (hbr : b < r) :
    ν.betaNumber r i ≠ ν.betaNumber r b + (μ.card - ν.card) := by
  intro hi
  have hlt := h.card_lt
  have hib : i ≠ b := by
    rintro rfl
    omega
  -- The raised family is a rearrangement of the beta-numbers of `μ`, hence injective.
  have hinj : Function.Injective (Function.update (fun i : Fin r => ν.betaNumber r i) ⟨b, hbr⟩
      (ν.betaNumber r b + (μ.card - ν.card))) := by
    have hμ : Function.Injective fun i : Fin r => μ.betaNumber r i :=
      fun _ _ hkl => Fin.ext (μ.injOn_betaNumber r (Fin.is_lt _) (Fin.is_lt _) hkl)
    rw [h.update_betaNumber_eq_comp_cycleIcc hab hbr]
    exact hμ.comp (Equiv.injective _)
  have := @hinj ⟨i, hir⟩ ⟨b, hbr⟩ (by
    rw [Function.update_of_ne (by simpa [Fin.ext_iff] using hib), Function.update_self, ← hi])
  exact hib (Fin.mk.inj_iff.mp this)

end IsRimHook

/-- The row lengths of the diagram obtained by moving the bead at row `j` up to the first row `a`
whose beta-number is below the new value `v`: the rows `a < i ≤ j` are shifted down by one, the row
`a` receives the new bead, and the rows `i < a` and `j < i` are unchanged.  This sequence is
antitone, and it exceeds the old row lengths exactly on `[a, j]`. -/
private theorem exists_antitone_rowLen_moveBead {v : ℕ} (haj : a ≤ j)
    (hav : ν.rowLen a + (r - 1 - a) < v) (hbefore : ∀ i < a, v < ν.rowLen i + (r - 1 - i)) :
    ∃ g : ℕ → ℕ, Antitone g ∧ g a = v - (r - 1 - a) ∧
      (∀ i, a < i → i ≤ j → g i = ν.rowLen (i - 1) + 1) ∧ (∀ i, j < i → g i = ν.rowLen i) ∧
      ∀ i, (ν.rowLen i < g i ↔ a ≤ i ∧ i ≤ j) ∧ ν.rowLen i ≤ g i := by
  set g : ℕ → ℕ := fun i => if i < a then ν.rowLen i else if i = a then v - (r - 1 - a)
    else if i ≤ j then ν.rowLen (i - 1) + 1 else ν.rowLen i with hg
  have hg_lt : ∀ i < a, g i = ν.rowLen i := fun i hi => by simp [hg, hi]
  have hg_a : g a = v - (r - 1 - a) := by simp [hg]
  have hg_mid : ∀ i, a < i → i ≤ j → g i = ν.rowLen (i - 1) + 1 := fun i hai hij => by
    have hnotlt : ¬ i < a := by omega
    have hne : i ≠ a := by omega
    simp [hg, hij, hnotlt, hne]
  have hg_gt : ∀ i, j < i → g i = ν.rowLen i := fun i hji => by
    have hnotlt : ¬ i < a := by omega
    have hne : i ≠ a := by omega
    have hnotle : ¬ i ≤ j := by omega
    simp [hg, hnotlt, hne, hnotle]
  have hanti : ∀ {i i'}, i ≤ i' → ν.rowLen i' ≤ ν.rowLen i := fun h => ν.rowLen_anti _ _ h
  -- Row by row, `g` agrees with `ν` outside `[a, j]` and exceeds it inside.
  have hrows : ∀ i, (ν.rowLen i < g i ↔ a ≤ i ∧ i ≤ j) ∧ ν.rowLen i ≤ g i := fun i => by
    rcases lt_trichotomy i a with hia | rfl | hai
    · rw [hg_lt i hia]
      omega
    · rw [hg_a]
      omega
    rcases le_or_gt i j with hij | hji
    · have := hanti (Nat.sub_le i 1)
      rw [hg_mid i hai hij]
      omega
    · rw [hg_gt i hji]
      omega
  have hgmono : Antitone g := antitone_nat_of_succ_le fun i => by
    have h1 := hanti (Nat.le_succ i)
    rcases lt_trichotomy (i + 1) a with hia | hia | hia
    · rw [hg_lt _ hia, hg_lt i (by omega)]
      exact h1
    · have := hbefore i (by omega)
      rw [hia, hg_a, hg_lt i (by omega)]
      omega
    rcases le_or_gt (i + 1) j with hij | hji
    · rw [hg_mid _ hia hij, Nat.add_sub_cancel]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hia) with rfl | hai
      · rw [hg_a]
        omega
      · rw [hg_mid i hai (by omega)]
        have := hanti (Nat.sub_le i 1)
        omega
    · rw [hg_gt _ hji]
      exact h1.trans (hrows i).2
  exact ⟨g, hgmono, hg_a, hg_mid, hg_gt, hrows⟩

/-- **Adding a rim hook moves one bead up.**  Let `ν` have at most `r` rows, and suppose that
raising its beta-number at the row `j < r` by `s` produces a value that is not already a
beta-number of `ν` (which forces `s > 0`).  Then there is a rim hook `μ / ν` with `s` cells whose
bottom row is `j`, and `μ` still has at most `r` rows.  This is the converse of
`YoungDiagram.IsRimHook.card_add_betaNumber`: the moved bead lands at the first row `a` whose
beta-number falls below the new value, and the rows `a < i ≤ j` are the beads it jumps over. -/
theorem exists_isRimHook_rimHookRows_eq_Icc {s : ℕ} (hν : ν.colLen 0 ≤ r) (hjr : j < r)
    (hfree : ∀ i < r, ν.betaNumber r i ≠ ν.betaNumber r j + s) :
    ∃ μ, IsRimHook μ ν ∧ μ.colLen 0 ≤ r ∧ μ.card = ν.card + s ∧
      ∃ a, μ.rimHookRows ν = Finset.Icc a j := by
  classical
  have hs : 0 < s :=
    Nat.pos_of_ne_zero fun hs => hfree j hjr (by rw [hs, Nat.add_zero])
  set v := ν.betaNumber r j + s
  have hex : ∃ i, ν.betaNumber r i < v := ⟨j, by omega⟩
  -- The moved bead lands at the first row `a` whose beta-number is smaller than `v`.
  set a := Nat.find hex
  have hav : ν.betaNumber r a < v := Nat.find_spec hex
  have haj : a ≤ j := Nat.find_min' hex (by omega)
  have hbefore : ∀ i < a, v < ν.betaNumber r i := fun i hi =>
    lt_of_le_of_ne (Nat.not_lt.mp (Nat.find_min hex hi)) fun hi' => hfree i (by omega) hi'.symm
  simp only [betaNumber_def] at hav hbefore
  obtain ⟨g, hgmono, hg_a, hg_mid, hg_gt, hrows⟩ :=
    exists_antitone_rowLen_moveBead (ν := ν) haj hav hbefore
  set μ := ofRowLensFin (fun i : Fin r => g i) fun _ _ h => hgmono h
  have hμ : ∀ i, μ.rowLen i = g i := fun i => by
    by_cases hi : i < r
    · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
    · have hzero : μ.rowLen i = 0 :=
        rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)
      rw [hzero, hg_gt i (by omega)]
      exact (rowLen_eq_zero_iff.mpr (hν.trans (Nat.not_lt.mp hi))).symm
  have hμrows : μ.rimHookRows ν = Finset.Icc a j := by
    ext i
    rw [mem_rimHookRows, hμ, (hrows i).1, Finset.mem_Icc]
  have hrim : IsRimHook μ ν :=
    { le := le_of_forall_rowLen_le fun i => (hμ i).symm ▸ (hrows i).2
      ne := fun h => by
        have := (hrows a).1.mpr ⟨le_rfl, haj⟩
        rw [← hμ, ← h] at this
        exact lt_irrefl _ this
      ordConnected := by
        have hset : {i | ν.rowLen i < μ.rowLen i} = Set.Icc a j := by
          ext i
          simp only [Set.mem_ofPred_eq, hμ, (hrows _).1, Set.mem_Icc]
        rw [hset]
        exact Set.ordConnected_Icc
      rowLen_succ := fun i hi hi' => by
        rw [hμ, (hrows _).1] at hi hi'
        rw [hμ, hg_mid _ (by omega) hi'.2, Nat.add_sub_cancel] }
  refine ⟨μ, hrim, colLen_zero_ofRowLensFin_le _ _, ?_, a, hμrows⟩
  have hcard := hrim.card_add_betaNumber hμrows hjr
  rw [betaNumber_def, hμ, hg_a] at hcard
  omega

/-! ## Moving one bead -/

open Finset Relation

variable {p x : ℕ}

/-- A single removal of a rim hook of size `p`, from `μ` to `ν`. -/
structure RemovesHook (p : ℕ) (μ ν : YoungDiagram) : Prop where
  /-- The removed cells form a rim hook. -/
  isRimHook : μ.IsRimHook ν
  /-- The hook has size `p`. -/
  card_eq : μ.card = ν.card + p

/-- A rim hook is nonempty, so there is no removal of size zero. -/
@[simp] theorem not_removesHook_zero : ¬ RemovesHook 0 μ ν := fun h ↦
  h.isRimHook.card_lt.ne' (h.card_eq.trans (Nat.add_zero _))

/-- **Removals of rim hooks with one cell are the covers in Young's lattice.** -/
theorem removesHook_one_iff_covBy : RemovesHook 1 μ ν ↔ ν ⋖ μ := by
  rw [covBy_iff_exists_isCorner]
  refine ⟨fun h ↦ h.isRimHook.exists_isCorner_of_card_succ h.card_eq.symm, ?_⟩
  rintro ⟨c, hc, rfl⟩
  exact ⟨hc.isRimHook_erase, hc.card_erase.symm⟩

/-- Adding the rim hook with bottom row `b < r` raises the bead of that row by the hook size. -/
theorem IsRimHook.betaSet_eq_insert_erase (h : μ.IsRimHook ν)
    (hab : μ.rimHookRows ν = Icc a b) (hb : b < r) :
    μ.betaSet r = insert (ν.betaNumber r b + (μ.card - ν.card))
      ((ν.betaSet r).erase (ν.betaNumber r b)) := by
  have heq := congrArg (fun g : Fin r → ℕ ↦ univ.image g)
    (h.update_betaNumber_eq_comp_cycleIcc hab hb)
  simpa only [betaSet_def, ← image_image, image_univ_equiv,
    image_univ_update _ _ (ν.strictAnti_betaNumber r).injective] using heq.symm

/-- If `r` covers every row of `μ`, removing a rim hook of size `p` gives exactly the diagrams
`ν` with at most `r` rows obtained by moving a bead from `x + p` to a gap at `x`. -/
theorem removesHook_iff_betaSet (hμ : μ.colLen 0 ≤ r) :
    RemovesHook p μ ν ↔ ν.colLen 0 ≤ r ∧ ∃ x ∈ ν.betaSet r, x + p ∉ ν.betaSet r ∧
      μ.betaSet r = insert (x + p) ((ν.betaSet r).erase x) := by
  constructor
  · rintro ⟨h, hc⟩
    obtain ⟨a, b, _, hab⟩ := h.exists_rimHookRows_eq_Icc
    have hb := (h.lt_colLen_of_rimHookRows_eq_Icc hab).trans_le hμ
    refine ⟨(colLen_le_of_le h.le 0).trans hμ, ν.betaNumber r b,
      mem_betaSet.mpr ⟨⟨b, hb⟩, rfl⟩, ?_, ?_⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_betaSet.mp hx
      exact h.betaNumber_ne_betaNumber_add hab i.isLt hb (by
        simpa only [hc, Nat.add_sub_cancel_left] using hi)
    · simpa only [hc, Nat.add_sub_cancel_left] using h.betaSet_eq_insert_erase hab hb
  · rintro ⟨hν, x, hx, hfree, heq⟩
    obtain ⟨j, rfl⟩ := mem_betaSet.mp hx
    obtain ⟨τ, h, hτ, hc, a, hab⟩ := exists_isRimHook_rimHookRows_eq_Icc (s := p) hν j.isLt
      fun i hi he ↦ hfree (mem_betaSet.mpr ⟨⟨i, hi⟩, he⟩)
    have he : μ = τ := eq_of_betaSet_eq hμ hτ (by
      rw [heq, h.betaSet_eq_insert_erase hab j.isLt, hc, Nat.add_sub_cancel_left])
    exact he.symm ▸ (⟨h, hc⟩ : RemovesHook p τ ν)

/-- When `r` covers all rows of `μ`, every bead with a gap one level below it can be
lowered by removing a rim hook. -/
theorem exists_removesHook_of_mem_betaSet (hμ : μ.colLen 0 ≤ r) (hx : x + p ∈ μ.betaSet r)
    (hgap : x ∉ μ.betaSet r) : ∃ ν, RemovesHook p μ ν ∧
      ν.betaSet r = insert x ((μ.betaSet r).erase (x + p)) := by
  let s := insert x ((μ.betaSet r).erase (x + p))
  have hs : s.card = r := (card_insert_erase hx hgap).trans (card_betaSet μ r)
  obtain ⟨ν, hν, he⟩ := s.exists_youngDiagram_betaSet_eq
  rw [hs] at hν he
  refine ⟨ν, (removesHook_iff_betaSet hμ).mpr ⟨hν, ?_⟩, he⟩
  rw [he]
  refine ⟨x, mem_insert_self .., ?_, ?_⟩
  · grind
  · rw [erase_insert (by grind), insert_erase hx]

/-- Any sequence of hook removals leaves a subdiagram. -/
theorem _root_.Relation.ReflTransGen.le_of_removesHook (h : ReflTransGen (RemovesHook p) μ ν) :
    ν ≤ μ :=
  reflTransGen_le_of_le (r := (· ≥ ·)) (r' := RemovesHook p)
    (fun _ _ step ↦ step.isRimHook.le) _ _ h

/-! ### Rim hooks with prescribed row lengths -/

/-- The length function of `ℓ : Fin k → ℕ`, extended by `0`. -/
private def extendRowLen {k : ℕ} (ℓ : Fin k → ℕ) (t : ℕ) : ℕ :=
  if ht : t < k then ℓ ⟨t, ht⟩ else 0

private theorem extendRowLen_of_lt {k : ℕ} (ℓ : Fin k → ℕ) {t : ℕ} (ht : t < k) :
    extendRowLen ℓ t = ℓ ⟨t, ht⟩ :=
  dite_eq_left ht

/-- The column at which the `t`-th occupied row of a rim hook with row lengths `ℓ` begins, when
the bottom occupied row begins at column `0`. -/
private def rimHookStart {k : ℕ} (ℓ : Fin k → ℕ) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range k, if t < s then extendRowLen ℓ s - 1 else 0

private theorem rimHookStart_succ {k : ℕ} (ℓ : Fin k → ℕ) {t : ℕ} (ht : t + 1 < k) :
    rimHookStart ℓ t = rimHookStart ℓ (t + 1) + (extendRowLen ℓ (t + 1) - 1) := by
  have hsplit (s : ℕ) :
      (if t < s then extendRowLen ℓ s - 1 else 0) =
        (if t + 1 < s then extendRowLen ℓ s - 1 else 0) +
          if s = t + 1 then extendRowLen ℓ s - 1 else 0 := by
    by_cases hs : s = t + 1
    · subst hs
      simp
    · by_cases hlt : t + 1 < s
      · have : t < s := Nat.lt_of_succ_lt hlt
        simp [hlt, this, hs]
      · have : ¬ t < s := fun h => hlt (Nat.succ_le_of_lt (lt_of_le_of_ne h (Ne.symm hs)))
        simp [hlt, this, hs]
  simp only [rimHookStart, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_range.mpr ht, ite_true]

/-- Outer row lengths of the rim hook with lengths `ℓ` occupying the rows `i0, …, i0 + k - 1`,
with the bottom occupied row beginning at column `0`. -/
private def rimHookOuterRowLen {k : ℕ} (ℓ : Fin k → ℕ) (i0 i : ℕ) : ℕ :=
  if i < i0 then rimHookStart ℓ 0 + extendRowLen ℓ 0
  else if i < i0 + k then rimHookStart ℓ (i - i0) + extendRowLen ℓ (i - i0)
  else 0

/-- Inner row lengths of the same rim hook. -/
private def rimHookInnerRowLen {k : ℕ} (ℓ : Fin k → ℕ) (i0 i : ℕ) : ℕ :=
  if i < i0 then rimHookOuterRowLen ℓ i0 i
  else if i < i0 + k then rimHookStart ℓ (i - i0)
  else 0

section Construction

variable {k : ℕ} {ℓ : Fin k → ℕ} {i0 : ℕ}

private theorem rimHookOuterRowLen_of_lt (hi : i < i0) :
    rimHookOuterRowLen ℓ i0 i = rimHookStart ℓ 0 + extendRowLen ℓ 0 := by
  simp [rimHookOuterRowLen, hi]

private theorem rimHookOuterRowLen_of_mem (hi : i0 ≤ i) (hi' : i < i0 + k) :
    rimHookOuterRowLen ℓ i0 i = rimHookStart ℓ (i - i0) + extendRowLen ℓ (i - i0) := by
  simp [rimHookOuterRowLen, Nat.not_lt.mpr hi, hi']

private theorem rimHookOuterRowLen_of_ge (hi : i0 + k ≤ i) : rimHookOuterRowLen ℓ i0 i = 0 := by
  have : ¬ i < i0 := Nat.not_lt.mpr ((Nat.le_add_right i0 k).trans hi)
  simp [rimHookOuterRowLen, this, Nat.not_lt.mpr hi]

private theorem rimHookInnerRowLen_of_lt (hi : i < i0) :
    rimHookInnerRowLen ℓ i0 i = rimHookOuterRowLen ℓ i0 i := by
  simp [rimHookInnerRowLen, hi]

private theorem rimHookInnerRowLen_of_mem (hi : i0 ≤ i) (hi' : i < i0 + k) :
    rimHookInnerRowLen ℓ i0 i = rimHookStart ℓ (i - i0) := by
  simp [rimHookInnerRowLen, Nat.not_lt.mpr hi, hi']

private theorem rimHookInnerRowLen_of_ge (hi : i0 + k ≤ i) : rimHookInnerRowLen ℓ i0 i = 0 := by
  have : ¬ i < i0 := Nat.not_lt.mpr ((Nat.le_add_right i0 k).trans hi)
  simp [rimHookInnerRowLen, this, Nat.not_lt.mpr hi]

private theorem rimHookOuterRowLen_succ_le (hℓ : ∀ t, 0 < ℓ t) (hk : 0 < k) (i : ℕ) :
    rimHookOuterRowLen ℓ i0 (i + 1) ≤ rimHookOuterRowLen ℓ i0 i := by
  by_cases hi : i + 1 < i0
  · have hi' : i < i0 := Nat.lt_of_succ_lt hi
    rw [rimHookOuterRowLen_of_lt hi, rimHookOuterRowLen_of_lt hi']
  · by_cases hi0 : i < i0
    · have hi0eq : i + 1 = i0 := by omega
      rw [hi0eq, rimHookOuterRowLen_of_mem (i := i0) le_rfl (Nat.lt_add_of_pos_right hk),
        rimHookOuterRowLen_of_lt hi0, Nat.sub_self]
    · have hi0' : i0 ≤ i := Nat.not_lt.mp hi0
      by_cases hik : i + 1 < i0 + k
      · have hik' : i < i0 + k := Nat.lt_of_succ_lt hik
        have ht : i - i0 + 1 < k := by omega
        rw [rimHookOuterRowLen_of_mem (Nat.le_succ_of_le hi0') hik,
          rimHookOuterRowLen_of_mem hi0' hik', Nat.succ_sub hi0', Nat.succ_eq_add_one,
          rimHookStart_succ ℓ ht]
        have : 1 ≤ extendRowLen ℓ (i - i0) := by
          rw [extendRowLen_of_lt ℓ (by omega)]
          exact hℓ _
        omega
      · by_cases hik' : i < i0 + k
        · have : i + 1 = i0 + k := by omega
          rw [this, rimHookOuterRowLen_of_ge le_rfl]
          exact Nat.zero_le _
        · rw [rimHookOuterRowLen_of_ge (by omega), rimHookOuterRowLen_of_ge (by omega)]

private theorem rimHookInnerRowLen_succ_le (hℓ : ∀ t, 0 < ℓ t) (hk : 0 < k) (i : ℕ) :
    rimHookInnerRowLen ℓ i0 (i + 1) ≤ rimHookInnerRowLen ℓ i0 i := by
  by_cases hi : i + 1 < i0
  · have hi' : i < i0 := Nat.lt_of_succ_lt hi
    rw [rimHookInnerRowLen_of_lt hi, rimHookInnerRowLen_of_lt hi',
      rimHookOuterRowLen_of_lt hi, rimHookOuterRowLen_of_lt hi']
  · by_cases hi0 : i < i0
    · have hi0eq : i + 1 = i0 := by omega
      rw [hi0eq, rimHookInnerRowLen_of_mem (i := i0) le_rfl (Nat.lt_add_of_pos_right hk),
        rimHookInnerRowLen_of_lt hi0, rimHookOuterRowLen_of_lt hi0, Nat.sub_self]
      exact Nat.le_add_right _ _
    · have hi0' : i0 ≤ i := Nat.not_lt.mp hi0
      by_cases hik : i + 1 < i0 + k
      · have hik' : i < i0 + k := Nat.lt_of_succ_lt hik
        have ht : i - i0 + 1 < k := by omega
        rw [rimHookInnerRowLen_of_mem (Nat.le_succ_of_le hi0') hik,
          rimHookInnerRowLen_of_mem hi0' hik', Nat.succ_sub hi0', Nat.succ_eq_add_one,
          rimHookStart_succ ℓ ht]
        have : 1 ≤ extendRowLen ℓ (i - i0 + 1) := by
          rw [extendRowLen_of_lt ℓ ht]
          exact hℓ _
        omega
      · by_cases hik' : i < i0 + k
        · have : i + 1 = i0 + k := by omega
          rw [this, rimHookInnerRowLen_of_ge le_rfl]
          exact Nat.zero_le _
        · rw [rimHookInnerRowLen_of_ge (by omega), rimHookInnerRowLen_of_ge (by omega)]

/-- The constructed inner diagram is contained in the constructed outer diagram. -/
private theorem le_of_constructed_rowLen
    {μ ν : YoungDiagram} (hμ : ∀ i, μ.rowLen i = rimHookOuterRowLen ℓ i0 i)
    (hν : ∀ i, ν.rowLen i = rimHookInnerRowLen ℓ i0 i) : ν ≤ μ :=
  le_of_forall_rowLen_le fun i => by
    rw [hν, hμ]
    by_cases hi : i < i0
    · rw [rimHookInnerRowLen_of_lt hi]
    · by_cases hik : i < i0 + k
      · have hi0 : i0 ≤ i := Nat.not_lt.mp hi
        rw [rimHookInnerRowLen_of_mem hi0 hik, rimHookOuterRowLen_of_mem hi0 hik]
        exact Nat.le_add_right _ _
      · rw [rimHookInnerRowLen_of_ge (Nat.not_lt.mp hik),
          rimHookOuterRowLen_of_ge (Nat.not_lt.mp hik)]

/-- The constructed diagrams meet exactly the rows `i0, …, i0 + k - 1`. -/
private theorem rimHookRows_of_constructed_rowLen (hk : 0 < k) (hℓ : ∀ t, 0 < ℓ t)
    {μ ν : YoungDiagram} (hμ : ∀ i, μ.rowLen i = rimHookOuterRowLen ℓ i0 i)
    (hν : ∀ i, ν.rowLen i = rimHookInnerRowLen ℓ i0 i) :
    μ.rimHookRows ν = Finset.Icc i0 (i0 + k - 1) := by
  ext i
  rw [mem_rimHookRows, hμ, hν, Finset.mem_Icc]
  constructor
  · intro hlt
    by_cases hi : i < i0
    · rw [rimHookInnerRowLen_of_lt hi] at hlt
      exact (lt_irrefl _ hlt).elim
    · by_cases hik : i < i0 + k
      · exact ⟨Nat.not_lt.mp hi, Nat.le_sub_one_of_lt hik⟩
      · rw [rimHookInnerRowLen_of_ge (Nat.not_lt.mp hik),
          rimHookOuterRowLen_of_ge (Nat.not_lt.mp hik)] at hlt
        exact (lt_irrefl _ hlt).elim
  · rintro ⟨hi0, hik⟩
    have hik' : i < i0 + k := by omega
    rw [rimHookInnerRowLen_of_mem hi0 hik', rimHookOuterRowLen_of_mem hi0 hik']
    have : 0 < extendRowLen ℓ (i - i0) := by
      rw [extendRowLen_of_lt ℓ (by omega)]
      exact hℓ _
    exact Nat.lt_add_of_pos_right this

/-- Consecutive occupied rows of the constructed diagrams overlap in exactly one column. -/
private theorem rowLen_succ_of_constructed_rowLen (hℓ : ∀ t, 0 < ℓ t)
    {μ ν : YoungDiagram} (hμ : ∀ i, μ.rowLen i = rimHookOuterRowLen ℓ i0 i)
    (hν : ∀ i, ν.rowLen i = rimHookInnerRowLen ℓ i0 i)
    (hrows : μ.rimHookRows ν = Finset.Icc i0 (i0 + k - 1))
    {i : ℕ} (hi : ν.rowLen i < μ.rowLen i) (hi' : ν.rowLen (i + 1) < μ.rowLen (i + 1)) :
    μ.rowLen (i + 1) = ν.rowLen i + 1 := by
  have hiI : i ∈ Finset.Icc i0 (i0 + k - 1) := by
    rw [← hrows, mem_rimHookRows]
    exact hi
  have hiI' : i + 1 ∈ Finset.Icc i0 (i0 + k - 1) := by
    rw [← hrows, mem_rimHookRows]
    exact hi'
  have hi0 : i0 ≤ i := (Finset.mem_Icc.mp hiI).1
  have hik1 : i + 1 < i0 + k := by
    have := (Finset.mem_Icc.mp hiI').2
    omega
  have hik : i < i0 + k := Nat.lt_of_succ_lt hik1
  have ht : i - i0 + 1 < k := by omega
  rw [hμ, hν, rimHookOuterRowLen_of_mem (Nat.le_succ_of_le hi0) hik1,
    rimHookInnerRowLen_of_mem hi0 hik, Nat.succ_sub hi0, Nat.succ_eq_add_one,
    rimHookStart_succ ℓ ht]
  have : 1 ≤ extendRowLen ℓ (i - i0 + 1) := by
    rw [extendRowLen_of_lt ℓ ht]
    exact hℓ _
  omega

/-- The diagrams with the constructed row lengths form a rim hook with the prescribed rows and
row lengths. -/
private theorem isRimHook_of_constructed_rowLen (hk : 0 < k) (hℓ : ∀ t, 0 < ℓ t)
    {μ ν : YoungDiagram} (hμ : ∀ i, μ.rowLen i = rimHookOuterRowLen ℓ i0 i)
    (hν : ∀ i, ν.rowLen i = rimHookInnerRowLen ℓ i0 i) :
    IsRimHook μ ν ∧ μ.rimHookRows ν = Finset.Icc i0 (i0 + k - 1) ∧
      ∀ t : Fin k, μ.rowLen (i0 + t) - ν.rowLen (i0 + t) = ℓ t := by
  have hrows := rimHookRows_of_constructed_rowLen hk hℓ hμ hν
  refine ⟨⟨le_of_constructed_rowLen hμ hν, fun h => ?_, ?_,
      fun i hi hi' => rowLen_succ_of_constructed_rowLen hℓ hμ hν hrows hi hi'⟩,
      hrows, fun t => ?_⟩
  · have := rowLen_lt_of_rimHookRows_eq_Icc (i := i0) hrows le_rfl (by omega)
    rw [h] at this
    exact lt_irrefl _ this
  · have hset : {i | ν.rowLen i < μ.rowLen i} = Set.Icc i0 (i0 + k - 1) := by
      ext i
      simp only [Set.mem_ofPred_eq, ← mem_rimHookRows, hrows, Finset.mem_Icc, Set.mem_Icc]
    rw [hset]
    exact Set.ordConnected_Icc
  · have ht0 : i0 ≤ i0 + t := Nat.le_add_right _ _
    have htk : i0 + (t : ℕ) < i0 + k := Nat.add_lt_add_left t.isLt _
    rw [hμ, hν, rimHookOuterRowLen_of_mem ht0 htk, rimHookInnerRowLen_of_mem ht0 htk,
      Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, extendRowLen_of_lt ℓ t.isLt]

end Construction

/-- **Every sequence of positive row lengths is realised by a rim hook.**  Let `k ≥ 1` be the
number of rows, let `ℓ : Fin k → ℕ` give a positive number `ℓ t` of cells for each `t < k`, and
let `i0` be the starting row. Then there are diagrams `ν ≤ μ` such that `μ / ν` is a rim hook
occupying exactly the rows `i0, …, i0 + k - 1` and having `ℓ t` cells in row `i0 + t`.
Rows and columns are indexed from `0`, so the last of the `k` rows is `i0 + k - 1`. -/
theorem exists_isRimHook_of_rowLen {k : ℕ} {ℓ : Fin k → ℕ} (hk : 0 < k) (hℓ : ∀ t, 0 < ℓ t)
    (i0 : ℕ) :
    ∃ μ ν : YoungDiagram, IsRimHook μ ν ∧ μ.rimHookRows ν = Finset.Icc i0 (i0 + k - 1) ∧
      ∀ t : Fin k, μ.rowLen (i0 + t) - ν.rowLen (i0 + t) = ℓ t := by
  have houter : Antitone (rimHookOuterRowLen ℓ i0) :=
    antitone_nat_of_succ_le (rimHookOuterRowLen_succ_le hℓ hk)
  have hinner : Antitone (rimHookInnerRowLen ℓ i0) :=
    antitone_nat_of_succ_le (rimHookInnerRowLen_succ_le hℓ hk)
  obtain ⟨μ, hμ⟩ := exists_rowLen_eq (n := i0 + k) houter (rimHookOuterRowLen_of_ge le_rfl)
  obtain ⟨ν, hν⟩ := exists_rowLen_eq (n := i0 + k) hinner (rimHookInnerRowLen_of_ge le_rfl)
  exact ⟨μ, ν, isRimHook_of_constructed_rowLen hk hℓ hμ hν⟩

/-- Along a rim hook, the inner row length drops by one less than the number of cells of the next
row. -/
private theorem IsRimHook.rowLen_inner_succ_add (h : IsRimHook μ ν)
    (hab : μ.rimHookRows ν = Finset.Icc a b) (hai : a ≤ i) (hib : i < b) :
    ν.rowLen (i + 1) + (μ.rowLen (i + 1) - ν.rowLen (i + 1)) = ν.rowLen i + 1 := by
  have hi := rowLen_lt_of_rimHookRows_eq_Icc hab hai (Nat.le_of_lt hib)
  have hi' := rowLen_lt_of_rimHookRows_eq_Icc hab (Nat.le_succ_of_le hai) hib
  have hle' : ν.rowLen (i + 1) ≤ μ.rowLen (i + 1) := Nat.le_of_lt hi'
  rw [Nat.add_sub_of_le hle', h.rowLen_succ i hi hi']

/-- The inner row lengths of a rim hook `μ / ν` occupying the rows from `a` to `b` inclusive are
determined by the first inner row length `ν.rowLen a` and the successive numbers of cells. For
`t ≤ b - a`, each step from row `a + s - 1` to row `a + s`, `1 ≤ s ≤ t`, lowers the inner row
length by one less than the number of cells of `μ / ν` in row `a + s`, because the two rows
overlap in exactly one column. -/
theorem IsRimHook.rowLen_inner_add_sum (h : IsRimHook μ ν)
    (hab : μ.rimHookRows ν = Finset.Icc a b) {t : ℕ} (ht : t ≤ b - a) :
    ν.rowLen (a + t) + ∑ s ∈ Finset.Icc 1 t, (μ.rowLen (a + s) - ν.rowLen (a + s) - 1) =
      ν.rowLen a := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t ≤ b - a := Nat.le_of_succ_le ht
    have hle : a ≤ b := h.le_of_rimHookRows_eq_Icc hab
    have hib : a + t < b := by omega
    have hstep := h.rowLen_inner_succ_add hab (Nat.le_add_right a t) hib
    have hpos : 1 ≤ μ.rowLen (a + t + 1) - ν.rowLen (a + t + 1) :=
      Nat.succ_le_of_lt (Nat.sub_pos_of_lt
        (rowLen_lt_of_rimHookRows_eq_Icc hab (by omega) (by omega)))
    have hsum :
        ∑ s ∈ Finset.Icc 1 (t + 1), (μ.rowLen (a + s) - ν.rowLen (a + s) - 1) =
          ∑ s ∈ Finset.Icc 1 t, (μ.rowLen (a + s) - ν.rowLen (a + s) - 1) +
            (μ.rowLen (a + (t + 1)) - ν.rowLen (a + (t + 1)) - 1) :=
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le t)) _
    have hidx : a + (t + 1) = a + t + 1 := by omega
    rw [hsum, hidx, ← Nat.add_assoc, ← ih ht']
    omega

/-- If two rim hooks have the same numbers of cells in consecutive rows, the inner row lengths
drop by the same amount from the first occupied row. -/
private theorem IsRimHook.rowLen_inner_sub_eq_of_rowLen_eq {μ' ν' : YoungDiagram}
    (h : IsRimHook μ ν) (h' : IsRimHook μ' ν') {a' b' : ℕ}
    (hab : μ.rimHookRows ν = Finset.Icc a b) (hab' : μ'.rimHookRows ν' = Finset.Icc a' b')
    (hlen : b - a = b' - a')
    (hrow : ∀ t ≤ b - a, μ.rowLen (a + t) - ν.rowLen (a + t) =
      μ'.rowLen (a' + t) - ν'.rowLen (a' + t))
    {t : ℕ} (ht : t ≤ b - a) :
    (ν.rowLen (a + t) : ℤ) - ν.rowLen a = (ν'.rowLen (a' + t) : ℤ) - ν'.rowLen a' := by
  have hsum := h.rowLen_inner_add_sum hab ht
  have hsum' := h'.rowLen_inner_add_sum hab' (hlen ▸ ht)
  have hsums :
      ∑ s ∈ Finset.Icc 1 t, (μ.rowLen (a + s) - ν.rowLen (a + s) - 1) =
        ∑ s ∈ Finset.Icc 1 t, (μ'.rowLen (a' + s) - ν'.rowLen (a' + s) - 1) :=
    Finset.sum_congr rfl fun s hs => by
      have hs' : s ≤ b - a := (Finset.mem_Icc.mp hs).2.trans ht
      rw [hrow s hs']
  omega

/-- A cell of a rim hook, written as an offset from the first occupied row, determines a cell of
another rim hook with the same consecutive row lengths. -/
private theorem IsRimHook.mem_cells_sdiff_of_rowLen_eq {μ' ν' : YoungDiagram}
    (h : IsRimHook μ ν) (h' : IsRimHook μ' ν') {a' b' : ℕ}
    (hab : μ.rimHookRows ν = Finset.Icc a b) (hab' : μ'.rimHookRows ν' = Finset.Icc a' b')
    (hlen : b - a = b' - a')
    (hrow : ∀ t ≤ b - a, μ.rowLen (a + t) - ν.rowLen (a + t) =
      μ'.rowLen (a' + t) - ν'.rowLen (a' + t))
    {t j : ℕ} (ht : t ≤ b - a)
    (hij : (a + t, j) ∈ μ.cells \ ν.cells) :
    (a' + t, ν'.rowLen (a' + t) + (j - ν.rowLen (a + t))) ∈ μ'.cells \ ν'.cells := by
  obtain ⟨hiν, hiμ⟩ := mem_cells_sdiff.mp hij
  rw [mem_cells_sdiff]
  have hlen_t := hrow t ht
  have hstart_t := h.rowLen_inner_sub_eq_of_rowLen_eq h' hab hab' hlen hrow ht
  constructor
  · omega
  · omega

/-- **Rim hooks with the same row lengths are translates.**  Let `μ / ν` be a rim hook occupying
the rows from `a` to `b` inclusive, and let `μ' / ν'` be a rim hook occupying the rows from `a'`
to `b'` inclusive. If the two blocks have the same number of rows (`hlen`) and, for every offset
`t`, row `a + t` of the first has as many cells as row `a' + t` of the second (`hrow`), then
their cell sets, placed in `ℤ × ℤ`, differ by adding a fixed vector `v : ℤ × ℤ`. The coordinates
are integers because the translation may move cells up or to the left. -/
theorem IsRimHook.exists_cells_sdiff_eq_image_add_of_rowLen_eq {μ' ν' : YoungDiagram}
    (h : IsRimHook μ ν) (h' : IsRimHook μ' ν') {a' b' : ℕ}
    (hab : μ.rimHookRows ν = Finset.Icc a b) (hab' : μ'.rimHookRows ν' = Finset.Icc a' b')
    (hlen : b - a = b' - a')
    (hrow : ∀ t ≤ b - a, μ.rowLen (a + t) - ν.rowLen (a + t) =
      μ'.rowLen (a' + t) - ν'.rowLen (a' + t)) :
    ∃ v : ℤ × ℤ,
      (μ'.cells \ ν'.cells).image (fun c => ((c.1 : ℤ), (c.2 : ℤ))) =
        (μ.cells \ ν.cells).image (fun c => ((c.1 : ℤ) + v.1, (c.2 : ℤ) + v.2)) := by
  refine ⟨((a' : ℤ) - a, (ν'.rowLen a' : ℤ) - ν.rowLen a), ?_⟩
  ext c
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    obtain ⟨hiν, hiμ⟩ := mem_cells_sdiff.mp hij
    have hi : i ∈ Finset.Icc a' b' := by
      rw [← hab', mem_rimHookRows]
      exact hiν.trans_lt hiμ
    obtain ⟨t, ht, rfl⟩ : ∃ t, t ≤ b - a ∧ i = a' + t :=
      ⟨i - a', by
        have := Finset.mem_Icc.mp hi
        omega, by
        have := Finset.mem_Icc.mp hi
        omega⟩
    have hcell :=
      h'.mem_cells_sdiff_of_rowLen_eq h hab' hab hlen.symm
        (fun s hs => (hrow s (hlen.symm ▸ hs)).symm) (hlen ▸ ht) hij
    refine ⟨_, hcell, ?_⟩
    have hstart_t := h.rowLen_inner_sub_eq_of_rowLen_eq h' hab hab' hlen hrow ht
    ext
    · simp
      omega
    · simp
      omega
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    obtain ⟨hiν, hiμ⟩ := mem_cells_sdiff.mp hij
    have hi : i ∈ Finset.Icc a b := by
      rw [← hab, mem_rimHookRows]
      exact hiν.trans_lt hiμ
    obtain ⟨t, ht, rfl⟩ : ∃ t, t ≤ b - a ∧ i = a + t :=
      ⟨i - a, by
        have := Finset.mem_Icc.mp hi
        omega, by
        have := Finset.mem_Icc.mp hi
        omega⟩
    have hcell := h.mem_cells_sdiff_of_rowLen_eq h' hab hab' hlen hrow ht hij
    refine ⟨_, hcell, ?_⟩
    have hstart_t := h.rowLen_inner_sub_eq_of_rowLen_eq h' hab hab' hlen hrow ht
    ext
    · simp
      omega
    · simp
      omega

end YoungDiagram
