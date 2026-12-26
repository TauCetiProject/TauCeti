/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Durfee
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.GroupTheory.Perm.Inversion

/-!
# Frobenius coordinates and hook diagrams

Let `r` be the Durfee size of a Young diagram `μ`, the number of its diagonal cells `(i, i)`. The
*Frobenius coordinates* of `μ` are the pairs `(aᵢ | bᵢ)` for `i < r`, where `aᵢ` is the arm length
and `bᵢ` the leg length of the diagonal cell `(i, i)`: the number of cells of `μ` strictly to its
right and strictly below it. This file proves the four basic facts about them:

* both sequences are strictly decreasing;
* `|μ| = r + ∑ᵢ aᵢ + ∑ᵢ bᵢ`, since the hooks of the diagonal cells partition `μ`;
* the coordinates determine `μ`: a cell `(i, j)` with `i ≤ j` lies in `μ` exactly when `i < r` and
  `j ≤ i + aᵢ`, and symmetrically below the diagonal;
* transposition exchanges the two sequences.

For a diagram with at most `n` rows, the leg lengths `b₀ > ⋯ > b_(r-1)` and the numbers `i - μᵢ`
for `r ≤ i < n`, where `μᵢ` is the length of row `i`, are complementary in `{0, …, n - 1}`.
Listing the first family and then the second is a permutation of `{0, …, n - 1}`, the *Frobenius
shuffle*. Its inversions are the cells of the diagram strictly below the diagonal, so its sign is
`(-1)^(b₀ + ⋯ + b_(r-1))`. This is the combinatorial input to Giambelli's formula, which reads the
Schur function of a diagram off the Jacobi--Trudi matrix with its columns shuffled in this way.

The *hook diagram* `(a | b)` has one row of `a + 1` cells and `b` further cells in its first
column; it is the diagram with the single pair of Frobenius coordinates `(a | b)`. The diagram of
the partition `(1ⁿ⁺¹)` is the hook `(0 | n)`, the diagram of `(n + 1)` is `(n | 0)`, and the
diagrams interlaced by the column `(0 | b)` (those `μ` for which the skew shape `μ / (0 | b)` is a
horizontal strip) are exactly the hooks `(a | b + 1)` and `(a | b)`. This is the form of the Pieri
rule from which the hook Schur functions are computed.

## Main definitions

* `YoungDiagram.frobeniusCoordinates`: the list of Frobenius coordinates of a diagram.
* `YoungDiagram.frobeniusShuffle`, `YoungDiagram.frobeniusShufflePerm`: the Frobenius shuffle,
  as a function `ℕ → ℕ` and as a permutation of `Fin n`.
* `TauCeti.hookDiagram a b`: the hook diagram `(a | b)`.

## Main results

* `YoungDiagram.sortedGT_map_fst_frobeniusCoordinates`,
  `YoungDiagram.sortedGT_map_snd_frobeniusCoordinates`: both coordinate sequences are strictly
  decreasing.
* `YoungDiagram.card_eq_durfeeSize_add_sum_armLength_add_sum_legLength`:
  `|μ| = r + ∑ᵢ aᵢ + ∑ᵢ bᵢ`.
* `YoungDiagram.frobeniusCoordinates_injective`: the coordinates determine the diagram.
* `YoungDiagram.frobeniusCoordinates_transpose`: transposition swaps the two sequences.
* `YoungDiagram.frobeniusShuffle_lt_frobeniusShuffle_iff`: the inversions of the Frobenius shuffle
  are the cells below the diagonal.
* `YoungDiagram.sign_frobeniusShufflePerm`: the sign of the Frobenius shuffle is
  `(-1)^(b₀ + ⋯ + b_(r-1))`.
* `TauCeti.frobeniusCoordinates_hookDiagram`: the hook `(a | b)` has Frobenius coordinates
  `(a | b)`.
* `TauCeti.interlacedBy_hookDiagram_zero_iff`: the diagrams interlaced by a column.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 1, where the Frobenius notation `(a₁, …, a_r | b₁, …, b_r)` is introduced.
-/

public section

open Finset

namespace YoungDiagram

variable (μ : YoungDiagram)

/-! ### Diagonal arms and legs -/

/-- The arm lengths of the diagonal cells strictly decrease down the diagonal. -/
theorem armLength_diag_lt_armLength_diag {i j : ℕ} (hij : i < j) (hj : j < μ.durfeeSize) :
    armLength μ (j, j) < armLength μ (i, i) := by
  have hjj : j < μ.rowLen j := mem_iff_lt_rowLen.mp ((μ.mk_mem_iff_lt_durfeeSize j).mpr hj)
  have hrow := μ.rowLen_anti i j hij.le
  simp only [armLength_def]
  omega

/-- The diagonal arm lengths form a strictly decreasing function on the diagonal indices. -/
theorem strictAntiOn_armLength_diag :
    StrictAntiOn (fun k ↦ armLength μ (k, k)) (Set.Iio μ.durfeeSize) :=
  fun _ _ _ hj hij ↦ μ.armLength_diag_lt_armLength_diag hij hj

/-- The leg lengths of the diagonal cells strictly decrease down the diagonal. -/
theorem legLength_diag_lt_legLength_diag {i j : ℕ} (hij : i < j) (hj : j < μ.durfeeSize) :
    legLength μ (j, j) < legLength μ (i, i) := by
  have h := μ.transpose.armLength_diag_lt_armLength_diag hij (by rwa [durfeeSize_transpose])
  rwa [armLength_transpose, armLength_transpose, Prod.swap_prod_mk, Prod.swap_prod_mk] at h

/-- The arm lengths of the diagonal cells are pairwise distinct. -/
theorem injOn_armLength_diag :
    Set.InjOn (fun i ↦ armLength μ (i, i)) (range μ.durfeeSize : Finset ℕ) := by
  rw [coe_range]
  exact μ.strictAntiOn_armLength_diag.injOn

/-- The leg lengths of the diagonal cells are pairwise distinct. -/
theorem injOn_legLength_diag :
    Set.InjOn (fun i ↦ legLength μ (i, i)) (range μ.durfeeSize : Finset ℕ) := by
  simpa only [armLength_transpose, Prod.swap_prod_mk, durfeeSize_transpose] using
    μ.transpose.injOn_armLength_diag

/-- **A cell on or above the diagonal** lies in the diagram exactly when its row meets the
diagonal inside the diagram and the cell is within the arm of that diagonal cell. -/
theorem mk_mem_iff_of_le {i j : ℕ} (h : i ≤ j) :
    (i, j) ∈ μ ↔ i < μ.durfeeSize ∧ j ≤ i + armLength μ (i, i) := by
  rw [← mk_mem_iff_lt_durfeeSize, armLength_def, mem_iff_lt_rowLen, mem_iff_lt_rowLen]
  dsimp only
  omega

/-- **A cell on or below the diagonal** lies in the diagram exactly when its column meets the
diagonal inside the diagram and the cell is within the leg of that diagonal cell. -/
theorem mk_mem_iff_of_ge {i j : ℕ} (h : j ≤ i) :
    (i, j) ∈ μ ↔ j < μ.durfeeSize ∧ i ≤ j + legLength μ (j, j) := by
  have h' := μ.transpose.mk_mem_iff_of_le h
  rwa [mem_transpose, durfeeSize_transpose, armLength_transpose, Prod.swap_prod_mk,
    Prod.swap_prod_mk] at h'

/-- The cells of a diagram whose smaller coordinate is `k` form the hook of the diagonal cell
`(k, k)`, when that cell lies in the diagram. -/
private theorem filter_min_eq_hook {k : ℕ} (hk : k < μ.durfeeSize) :
    μ.cells.filter (fun c ↦ min c.1 c.2 = k) = hook μ (k, k) := by
  have hkk := (μ.mk_mem_iff_lt_durfeeSize k).mpr hk
  ext ⟨i, j⟩
  simp only [mem_filter, mem_cells, mem_hook, Prod.mk.injEq]
  constructor
  · rintro ⟨hij, rfl⟩
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inr (Or.inl ⟨hij, by simp [h.le], by simp [h.le, h]⟩)
    · exact Or.inl ⟨by simp, by simp⟩
    · exact Or.inr (Or.inr ⟨hij, by simp [h.le], by simp [h.le, h]⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨hij, rfl, h⟩ | ⟨hij, rfl, h⟩) <;> simp_all [le_of_lt]

/-- **The hooks of the diagonal cells partition the diagram**: the number of cells is the sum of
the hook lengths of the diagonal cells. -/
theorem card_eq_sum_hookLength_diag :
    μ.card = ∑ i ∈ range μ.durfeeSize, hookLength μ (i, i) := by
  rw [YoungDiagram.card, card_eq_sum_card_fiberwise (f := fun c ↦ min c.1 c.2)
    (t := range μ.durfeeSize)]
  · exact sum_congr rfl fun k hk ↦ by rw [filter_min_eq_hook μ (mem_range.mp hk), card_hook]
  · rintro ⟨i, j⟩ hc
    rw [mem_coe, mem_range, ← mk_mem_iff_lt_durfeeSize]
    exact μ.up_left_mem (min_le_left i j) (min_le_right i j) hc

/-- **The size of a diagram in Frobenius coordinates**: `|μ| = r + ∑ᵢ aᵢ + ∑ᵢ bᵢ`, where `r` is
the Durfee size and `aᵢ`, `bᵢ` are the arm and leg lengths of the diagonal cell `(i, i)`. -/
theorem card_eq_durfeeSize_add_sum_armLength_add_sum_legLength :
    μ.card = μ.durfeeSize + ∑ i ∈ range μ.durfeeSize, armLength μ (i, i) +
      ∑ i ∈ range μ.durfeeSize, legLength μ (i, i) := by
  simp only [card_eq_sum_hookLength_diag, hookLength_def, sum_add_distrib, sum_const, card_range,
    smul_eq_mul, mul_one]
  omega

/-! ### The Frobenius coordinates -/

/-- The **Frobenius coordinates** of a Young diagram: for each diagonal cell `(i, i)` of the
diagram, the pair of its arm length and its leg length, listed down the diagonal. -/
def frobeniusCoordinates : List (ℕ × ℕ) :=
  (List.range μ.durfeeSize).map fun i ↦ (armLength μ (i, i), legLength μ (i, i))

/-- There is one pair of Frobenius coordinates for each diagonal cell. -/
@[simp]
theorem length_frobeniusCoordinates : μ.frobeniusCoordinates.length = μ.durfeeSize := by
  simp [frobeniusCoordinates]

/-- The `i`-th pair of Frobenius coordinates is the arm and leg length of the cell `(i, i)`. -/
@[simp]
theorem getElem_frobeniusCoordinates (i : ℕ) (h : i < μ.frobeniusCoordinates.length) :
    μ.frobeniusCoordinates[i] = (armLength μ (i, i), legLength μ (i, i)) := by
  simp [frobeniusCoordinates]

/-- A pair is a Frobenius coordinate exactly when it is the arm and leg length of a diagonal cell
of the diagram. -/
theorem mem_frobeniusCoordinates {p : ℕ × ℕ} :
    p ∈ μ.frobeniusCoordinates ↔
      ∃ i < μ.durfeeSize, (armLength μ (i, i), legLength μ (i, i)) = p := by
  simp [frobeniusCoordinates]

/-- **The arm coordinates are strictly decreasing.** -/
theorem sortedGT_map_fst_frobeniusCoordinates :
    (μ.frobeniusCoordinates.map Prod.fst).SortedGT :=
  List.sortedGT_iff_getElem_gt_getElem_of_lt.mpr fun i j hi _ hji ↦ by
    simpa using μ.armLength_diag_lt_armLength_diag hji (by simpa using hi)

/-- **The leg coordinates are strictly decreasing.** -/
theorem sortedGT_map_snd_frobeniusCoordinates :
    (μ.frobeniusCoordinates.map Prod.snd).SortedGT :=
  List.sortedGT_iff_getElem_gt_getElem_of_lt.mpr fun i j hi _ hji ↦ by
    simpa using μ.legLength_diag_lt_legLength_diag hji (by simpa using hi)

/-- **Transposition exchanges the arm and leg coordinates.** -/
@[simp]
theorem frobeniusCoordinates_transpose :
    μ.transpose.frobeniusCoordinates = μ.frobeniusCoordinates.map Prod.swap := by
  simp [frobeniusCoordinates, Function.comp_def, armLength_transpose, legLength_transpose]

/-- **The size of a diagram as a sum over its list of Frobenius coordinates**: the diagonal cell
with arm `a` and leg `b` contributes its hook, of `a + b + 1` cells. -/
theorem card_eq_sum_map_frobeniusCoordinates :
    μ.card = (μ.frobeniusCoordinates.map fun p ↦ p.1 + p.2 + 1).sum := by
  rw [card_eq_sum_hookLength_diag, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range,
    frobeniusCoordinates, List.map_map]
  simp only [Function.comp_def, hookLength_def]

/-- **The Frobenius coordinates determine the diagram.** -/
theorem frobeniusCoordinates_injective : Function.Injective frobeniusCoordinates := by
  intro μ ν h
  have hr : μ.durfeeSize = ν.durfeeSize := by
    rw [← length_frobeniusCoordinates, h, length_frobeniusCoordinates]
  have hc : ∀ i < μ.durfeeSize, armLength μ (i, i) = armLength ν (i, i) ∧
      legLength μ (i, i) = legLength ν (i, i) := fun i hi ↦ by
    have := List.getElem_of_eq h (by simpa using hi)
    simpa using this
  ext ⟨i, j⟩
  simp only [mem_cells]
  rcases le_total i j with hij | hij
  · rw [mk_mem_iff_of_le _ hij, mk_mem_iff_of_le _ hij, ← hr]
    exact and_congr_right fun hi ↦ by rw [(hc i hi).1]
  · rw [mk_mem_iff_of_ge _ hij, mk_mem_iff_of_ge _ hij, ← hr]
    exact and_congr_right fun hj ↦ by rw [(hc j hj).2]

/-! ### The Frobenius shuffle -/

section FrobeniusShuffle

/-- The **Frobenius shuffle** of a Young diagram `μ` with Durfee size `r`: an index `x < r` goes to
the leg length `bₓ` of the diagonal cell `(x, x)`, and an index `x ≥ r` goes to `x - μₓ`, where
`μₓ` is the length of row `x`. The leg lengths `b₀ > ⋯ > b_(r-1)` and the numbers `x - μₓ` for
`r ≤ x < n` are complementary in `{0, …, n - 1}` whenever `μ` has at most `n` rows, so this is a
permutation (`YoungDiagram.frobeniusShufflePerm`). -/
def frobeniusShuffle (x : ℕ) : ℕ :=
  if x < μ.durfeeSize then μ.legLength (x, x) else x - μ.rowLen x

theorem frobeniusShuffle_def (x : ℕ) :
    μ.frobeniusShuffle x =
      if x < μ.durfeeSize then μ.legLength (x, x) else x - μ.rowLen x :=
  (rfl)

/-- Two indices `x < y` are put out of order by the Frobenius shuffle when the cell `(y, x)` lies
in the diagram, and in order otherwise. -/
private theorem frobeniusShuffle_lt_frobeniusShuffle_or {x y : ℕ} (hxy : x < y) :
    ((y, x) ∈ μ ∧ μ.frobeniusShuffle y < μ.frobeniusShuffle x) ∨
      ((y, x) ∉ μ ∧ μ.frobeniusShuffle x < μ.frobeniusShuffle y) := by
  have hdiag : ∀ z, (z, z) ∈ μ ↔ z < μ.durfeeSize := μ.mk_mem_iff_lt_durfeeSize
  have hrow : ∀ {i j}, (i, j) ∈ μ ↔ j < μ.rowLen i := mem_iff_lt_rowLen
  have hcol : ∀ {i j}, (i, j) ∈ μ ↔ i < μ.colLen j := mem_iff_lt_colLen
  simp only [frobeniusShuffle, legLength_def]
  by_cases hy : y < μ.durfeeSize
  · -- both indices lie in the Durfee square, and `(y, x)` is a cell of the square
    have hyx : (y, x) ∈ μ := μ.up_left_mem le_rfl hxy.le ((hdiag y).mpr hy)
    have := hcol.mp ((hdiag y).mpr hy)
    have := μ.colLen_anti x y hxy.le
    left
    simp only [hy, hxy.trans hy, ↓reduceIte]
    exact ⟨hyx, by omega⟩
  by_cases hx : x < μ.durfeeSize
  · -- `x` lies in the Durfee square and `y` below it
    have := hcol.mp ((hdiag x).mpr hx)
    have := hrow.not.mp (mt (hdiag y).mp hy)
    simp only [hx, hy, ↓reduceIte]
    by_cases hyx : (y, x) ∈ μ
    · have := hrow.mp hyx
      have := hcol.mp hyx
      exact Or.inl ⟨hyx, by omega⟩
    · have := hrow.not.mp hyx
      have := hcol.not.mp hyx
      exact Or.inr ⟨hyx, by omega⟩
  · -- both indices lie below the Durfee square, where `(y, x)` would force `(x, x)` into `μ`
    have hyx : (y, x) ∉ μ := fun h ↦ hx ((hdiag x).mp (μ.up_left_mem hxy.le le_rfl h))
    have := hrow.not.mp (mt (hdiag x).mp hx)
    have := μ.rowLen_anti x y hxy.le
    simp only [hx, hy, ↓reduceIte]
    exact Or.inr ⟨hyx, by omega⟩

/-- **The inversions of the Frobenius shuffle are the cells below the diagonal**: for `x < y`, the
shuffle puts `x` and `y` out of order exactly when `(y, x)` is a cell of the diagram. -/
theorem frobeniusShuffle_lt_frobeniusShuffle_iff {x y : ℕ} (hxy : x < y) :
    μ.frobeniusShuffle y < μ.frobeniusShuffle x ↔ (y, x) ∈ μ := by
  rcases μ.frobeniusShuffle_lt_frobeniusShuffle_or hxy with ⟨h, hlt⟩ | ⟨h, hlt⟩
  · exact iff_of_true hlt h
  · exact iff_of_false hlt.not_gt h

private theorem frobeniusShuffle_lt {n x : ℕ} (hn : μ.colLen 0 ≤ n) (hx : x < n) :
    μ.frobeniusShuffle x < n := by
  have := μ.colLen_anti 0 x (Nat.zero_le x)
  rw [frobeniusShuffle_def, legLength_def]
  split_ifs with h
  · have := mem_iff_lt_colLen.mp ((μ.mk_mem_iff_lt_durfeeSize x).mpr h)
    dsimp only
    omega
  · omega

variable {μ} {n : ℕ}

/-- The Frobenius shuffle of a diagram with at most `n` rows, as a permutation of `Fin n`. -/
noncomputable def frobeniusShufflePerm (hn : μ.colLen 0 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun x ↦ ⟨μ.frobeniusShuffle x, μ.frobeniusShuffle_lt hn x.isLt⟩) <|
    Finite.injective_iff_bijective.mp fun x y hxy ↦ by
      have hxy' : μ.frobeniusShuffle x = μ.frobeniusShuffle y := congrArg Fin.val hxy
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · rcases μ.frobeniusShuffle_lt_frobeniusShuffle_or h with ⟨-, h'⟩ | ⟨-, h'⟩ <;> omega
      · rcases μ.frobeniusShuffle_lt_frobeniusShuffle_or h with ⟨-, h'⟩ | ⟨-, h'⟩ <;> omega

@[simp]
theorem frobeniusShufflePerm_apply_val (hn : μ.colLen 0 ≤ n) (x : Fin n) :
    (frobeniusShufflePerm hn x : ℕ) = μ.frobeniusShuffle x :=
  (rfl)

/-- The Frobenius shuffle has `b₀ + ⋯ + b_(r-1)` inversions, the total leg length of the diagonal
cells: one for each cell strictly below the diagonal. -/
@[simp]
theorem card_inversions_frobeniusShufflePerm (hn : μ.colLen 0 ≤ n) :
    #(univ.inversions (frobeniusShufflePerm hn)) =
      ∑ i ∈ range μ.durfeeSize, μ.legLength (i, i) := by
  have hcond : ∀ x y : Fin n, (x < y ∧ frobeniusShufflePerm hn y < frobeniusShufflePerm hn x) ↔
      ((x : ℕ) < y ∧ (y : ℕ) < μ.colLen x) := fun x y ↦ by
    rw [Fin.lt_def, Fin.lt_def, frobeniusShufflePerm_apply_val, frobeniusShufflePerm_apply_val,
      ← mem_iff_lt_colLen]
    exact and_congr_right μ.frobeniusShuffle_lt_frobeniusShuffle_iff
  -- the inversions with first entry `x` are the cells of column `x` strictly below row `x`
  have hfiber : ∀ x : Fin n, (∑ y : Fin n,
      if (x : ℕ) < y ∧ (y : ℕ) < μ.colLen x then 1 else 0) = μ.legLength (x, x) := fun x ↦ by
    have := μ.colLen_anti 0 x (Nat.zero_le _)
    have hfilter : (range n).filter (fun y ↦ (x : ℕ) < y ∧ y < μ.colLen x) =
        Ioo (x : ℕ) (μ.colLen x) := by
      ext y
      simp only [mem_filter, mem_range, mem_Ioo]
      omega
    rw [Fin.sum_univ_eq_sum_range (fun y ↦ if (x : ℕ) < y ∧ y < μ.colLen x then 1 else 0),
      sum_boole, hfilter, Nat.card_Ioo, legLength_def]
    simp only [Nat.cast_id]
  have hr : μ.durfeeSize ≤ n := (μ.colLen_zero_eq_durfeeSize_add ▸ Nat.le_add_right _ _).trans hn
  rw [inversions_univ, card_filter, Fintype.sum_prod_type]
  simp only [hcond, hfiber]
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ μ.legLength (x, x))]
  refine (sum_subset (range_subset_range.mpr hr) fun x _ hx ↦ ?_).symm
  have := mt mem_iff_lt_colLen.mpr ((μ.mk_mem_iff_lt_durfeeSize x).not.mpr (by simpa using hx))
  rw [legLength_def]
  dsimp only
  omega

/-- The sign of the Frobenius shuffle is `(-1)` to the total leg length `b₀ + ⋯ + b_(r-1)` of the
diagonal cells. -/
@[simp]
theorem sign_frobeniusShufflePerm (hn : μ.colLen 0 ≤ n) :
    Equiv.Perm.sign (frobeniusShufflePerm hn) =
      (-1) ^ ∑ i ∈ range μ.durfeeSize, μ.legLength (i, i) := by
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion, card_inversions_frobeniusShufflePerm]

end FrobeniusShuffle

end YoungDiagram

namespace TauCeti

open YoungDiagram

/-! ### Hook diagrams -/

/-- The **hook diagram** `(a | b)`: one row of `a + 1` cells and `b` further cells below the first
cell, in the first column. -/
def hookDiagram (a b : ℕ) : YoungDiagram where
  cells := {0} ×ˢ range (a + 1) ∪ Ioc 0 b ×ˢ {0}
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨hi, hj⟩ h
    simp only [coe_union, coe_product, coe_singleton, coe_range, coe_Ioc, Set.mem_union,
      Set.mem_prod, Set.mem_singleton_iff, Set.mem_Iio, Set.mem_Ioc] at h ⊢
    omega

/-- A cell lies in the hook `(a | b)` when it is in the first row, at most `a` cells to the right
of the corner, or in the first column, at most `b` cells below it. -/
@[simp]
theorem mem_hookDiagram {a b : ℕ} {c : ℕ × ℕ} :
    c ∈ hookDiagram a b ↔ c.1 = 0 ∧ c.2 ≤ a ∨ c.2 = 0 ∧ c.1 ≤ b := by
  obtain ⟨i, j⟩ := c
  rw [← mem_cells]
  simp only [hookDiagram, mem_union, mem_product, mem_singleton, mem_range, mem_Ioc]
  omega

/-- The row lengths of the hook `(a | b)`: `a + 1` in the first row, then `b` rows of length `1`. -/
theorem rowLen_hookDiagram (a b i : ℕ) :
    (hookDiagram a b).rowLen i = if i = 0 then a + 1 else if i ≤ b then 1 else 0 :=
  eq_of_forall_lt_iff fun j ↦ by
    rw [← mem_iff_lt_rowLen, mem_hookDiagram]
    split_ifs <;> omega


/-- The hook `(a | b)` has `a + b + 1` cells. -/
@[simp]
theorem card_hookDiagram (a b : ℕ) : (hookDiagram a b).card = a + b + 1 := by
  rw [YoungDiagram.card, hookDiagram, card_union_of_disjoint, card_product, card_product]
  · simp only [card_singleton, card_range, Nat.card_Ioc]
    omega
  · rw [disjoint_left]
    rintro ⟨i, j⟩ h h'
    simp only [mem_product, mem_singleton, mem_Ioc] at h h'
    omega

/-- The transpose of the hook `(a | b)` is the hook `(b | a)`. -/
@[simp]
theorem transpose_hookDiagram (a b : ℕ) : (hookDiagram a b).transpose = hookDiagram b a := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_transpose, mem_hookDiagram, Prod.fst_swap, Prod.snd_swap]
  omega

/-- The column lengths of the hook `(a | b)`: `b + 1` in the first column, then `a` columns of
length `1`. -/
theorem colLen_hookDiagram (a b j : ℕ) :
    (hookDiagram a b).colLen j = if j = 0 then b + 1 else if j ≤ a then 1 else 0 := by
  rw [← rowLen_transpose, transpose_hookDiagram, rowLen_hookDiagram]

/-- The first column of the hook `(a | b)` has `b + 1` cells. -/
theorem colLen_zero_hookDiagram (a b : ℕ) : (hookDiagram a b).colLen 0 = b + 1 := by
  simp [colLen_hookDiagram]

/-- The hook `(a | b)` has a single diagonal cell. -/
@[simp]
theorem durfeeSize_hookDiagram (a b : ℕ) : (hookDiagram a b).durfeeSize = 1 :=
  eq_of_forall_lt_iff fun i ↦ by
    rw [← mk_mem_iff_lt_durfeeSize, mem_hookDiagram]
    omega

/-- **The hook `(a | b)` has Frobenius coordinates `(a | b)`.** -/
@[simp]
theorem frobeniusCoordinates_hookDiagram (a b : ℕ) :
    (hookDiagram a b).frobeniusCoordinates = [(a, b)] := by
  simp [frobeniusCoordinates, armLength_def, legLength_def, rowLen_hookDiagram,
    colLen_zero_hookDiagram]

/-- The diagram of the partition `(1ⁿ⁺¹)` is the column `(0 | n)`. -/
theorem ofPartition_ones_succ (n : ℕ) :
    ofPartition (Nat.Partition.ones (n + 1)) = hookDiagram 0 n := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_iff_of_rowLen_le_one (rowLen_ofPartition_ones_le_one _ 0),
    colLen_zero_ofPartition, Nat.Partition.ones_parts, Multiset.card_replicate, mem_hookDiagram]
  omega

/-- The diagram of the partition `(n + 1)` is the row `(n | 0)`. -/
theorem ofPartition_indiscrete_succ (n : ℕ) :
    ofPartition (_root_.Nat.Partition.indiscrete (n + 1)) = hookDiagram n 0 := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_iff_of_colLen_le_one (colLen_ofPartition_indiscrete_le_one _),
    rowLen_zero_ofPartition, _root_.Nat.Partition.indiscrete_parts n.succ_ne_zero,
    Multiset.sup_singleton, mem_hookDiagram]
  omega

/-- A diagram whose first row has `a + 1` cells, whose next `b` rows have one cell each, and which
has no further rows is the hook `(a | b)`. -/
private theorem eq_hookDiagram_of_rowLen {μ : YoungDiagram} {a b : ℕ} (h₀ : μ.rowLen 0 = a + 1)
    (h₁ : ∀ i, 1 ≤ i → i ≤ b → μ.rowLen i = 1) (h₂ : ∀ i, b < i → μ.rowLen i = 0) :
    μ = hookDiagram a b := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_hookDiagram]
  split_ifs with hi hib
  · rwa [hi]
  · exact h₁ i (Nat.one_le_iff_ne_zero.mpr hi) hib
  · exact h₂ i (Nat.lt_of_not_le hib)

/-- **The diagrams interlaced by a column** are hooks: the skew shape `μ / (0 | b)` is a
horizontal strip exactly when `μ` is a hook `(a | b + 1)` or `(a | b)`, the first with a new cell
below the column and the second without. -/
theorem interlacedBy_hookDiagram_zero_iff {μ : YoungDiagram} {b : ℕ} :
    μ.InterlacedBy (hookDiagram 0 b) ↔ ∃ a, μ = hookDiagram a (b + 1) ∨ μ = hookDiagram a b := by
  simp only [interlacedBy_iff, rowLen_hookDiagram]
  constructor
  · intro h
    -- the row `i` of `μ` is squeezed between the rows `i` and `i - 1` of the column
    have hrow : ∀ i, 1 ≤ i → i ≤ b → μ.rowLen i = 1 := fun i hi hib ↦ by
      have h₁ := (h (i - 1)).1
      have h₂ := (h i).2
      rw [Nat.sub_add_cancel hi] at h₁
      split_ifs at h₁ h₂ <;> omega
    have hlow : ∀ i, b + 1 < i → μ.rowLen i = 0 := fun i hi ↦ by
      have h₁ := (h (i - 1)).1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h₁
      split_ifs at h₁ <;> omega
    have h₀ := (h 0).2
    have hb := (h b).1
    simp only [↓reduceIte] at h₀
    have hb' : μ.rowLen (b + 1) ≤ 1 := by split_ifs at hb <;> omega
    have h₀' : μ.rowLen 0 = μ.rowLen 0 - 1 + 1 := by omega
    refine ⟨μ.rowLen 0 - 1, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb' with hb₀ | hb₁
    · refine Or.inr (eq_hookDiagram_of_rowLen h₀' hrow fun i hi ↦ ?_)
      rcases (Nat.succ_le_of_lt hi).eq_or_lt with rfl | hi'
      · exact hb₀
      · exact hlow i hi'
    · refine Or.inl (eq_hookDiagram_of_rowLen h₀' (fun i hi hib ↦ ?_) hlow)
      rcases hib.eq_or_lt with rfl | hib'
      · exact hb₁
      · exact hrow i hi (Nat.le_of_lt_succ hib')
  · rintro ⟨a, rfl | rfl⟩ i <;>
    · simp only [rowLen_hookDiagram]
      split_ifs <;> first | contradiction | omega

end TauCeti
