/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Combinatorics.Young.FrobeniusCoordinates

/-!
# Frobenius coordinates in set form

The Durfee size `r` of a Young diagram `μ` is the number of its diagonal cells, equivalently the
number of rows `i` (counted from `0`) with `i < rowLen i`, and the Durfee square of side `r` fits
in `μ`, so `r² ≤ |μ|`.

The Frobenius coordinates of `μ` in set form are the finite sets
`frobeniusArms μ = {rowLen i - i - 1 | i < r}` and `frobeniusLegs μ = frobeniusArms μᵀ`, the
values of the arm and leg lengths of the diagonal cells. Both have `r` elements, since the arm
and leg lengths strictly decrease down the diagonal. Every pair `(A, B)` of finite sets of
naturals with `#A = #B` is the pair of Frobenius coordinates of a diagram: the cell `(i, i + t)`
lies on or above the diagonal of that diagram exactly when more than `i` elements of `A` are at
least `t`, and the cell `(i + t, i)` on or below it exactly when more than `i` elements of `B` are
at least `t`. With the injectivity of the Frobenius coordinates
(`YoungDiagram.frobeniusCoordinates_injective`) this identifies Young diagrams with such pairs.

## Main definitions

* `YoungDiagram.frobeniusArms`, `YoungDiagram.frobeniusLegs`: the Frobenius coordinates in set
  form.

## Main results

* `YoungDiagram.durfeeSize_eq_card_filter_fst_eq_snd`: `r` is the number of diagonal cells.
* `YoungDiagram.durfeeSize_eq_card_lt_rowLen`: `r` is the number of rows `i < colLen 0` with
  `i < rowLen i`.
* `YoungDiagram.durfeeSize_sq_le_card`: `r² ≤ |μ|`.
* `YoungDiagram.frobeniusArms_eq_image_armLength`, `YoungDiagram.frobeniusLegs_eq_image_legLength`:
  the sets are the values of the arm and leg lengths of the diagonal cells.
* `YoungDiagram.card_frobeniusArms`, `YoungDiagram.card_frobeniusLegs`: both sets have `r`
  elements.
* `YoungDiagram.exists_frobenius_eq`: every pair of finite sets of naturals of equal cardinality
  is the pair of Frobenius coordinates of a diagram.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  p. 65 (the rank of a partition), and Exercise 1.70(a), p. 115, with its solution and
  Figure 1.33, p. 161 (the Frobenius notation).
-/

public section

open Finset

namespace YoungDiagram

/-! ### The Durfee square -/

/-- The Durfee size of `μ` is the number of its diagonal cells. -/
theorem durfeeSize_eq_card_filter_fst_eq_snd (μ : YoungDiagram) :
    μ.durfeeSize = #{c ∈ μ.cells | c.1 = c.2} := by
  have h : {c ∈ μ.cells | c.1 = c.2} = (range μ.durfeeSize).image fun i => (i, i) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_cells, mem_image, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨hc, rfl⟩
      exact ⟨i, (mk_mem_iff_lt_durfeeSize μ i).1 hc, rfl, rfl⟩
    · rintro ⟨k, hk, rfl, rfl⟩
      exact ⟨(mk_mem_iff_lt_durfeeSize μ k).2 hk, rfl⟩
  rw [h, card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1, card_range]

/-- The Durfee size of `μ` is the number of rows `i < colLen 0` (counted from `0`) of length
greater than `i`. -/
theorem durfeeSize_eq_card_lt_rowLen (μ : YoungDiagram) :
    μ.durfeeSize = #{i ∈ range (μ.colLen 0) | i < μ.rowLen i} := by
  have h : {i ∈ range (μ.colLen 0) | i < μ.rowLen i} = range μ.durfeeSize := by
    ext i
    simp only [mem_filter, mem_range, ← mem_iff_lt_rowLen, ← mem_iff_lt_colLen,
      mk_mem_iff_lt_durfeeSize]
    exact ⟨And.right, fun hi => ⟨mk_mem_of_lt_durfeeSize hi (Nat.zero_lt_of_lt hi), hi⟩⟩
  rw [h, card_range]

/-- The Durfee square fits in the diagram: `durfeeSize μ ^ 2 ≤ |μ|`. -/
theorem durfeeSize_sq_le_card (μ : YoungDiagram) : μ.durfeeSize ^ 2 ≤ μ.card := by
  have h : range μ.durfeeSize ×ˢ range μ.durfeeSize ⊆ μ.cells := fun c hc => by
    rw [mem_product, mem_range, mem_range] at hc
    exact mk_mem_of_lt_durfeeSize hc.1 hc.2
  simpa [sq] using card_le_card h

/-! ### Frobenius coordinates in set form -/

/-- The arms of the diagonal hooks of `μ`, as a finite set: the numbers `rowLen i - i - 1` for
`i < durfeeSize μ`, the arm lengths of the diagonal cells. -/
def frobeniusArms (μ : YoungDiagram) : Finset ℕ :=
  (range μ.durfeeSize).image fun i => μ.rowLen i - i - 1

/-- The legs of the diagonal hooks of `μ`, as a finite set: the arms of the transpose, which are
the leg lengths of the diagonal cells. -/
def frobeniusLegs (μ : YoungDiagram) : Finset ℕ :=
  frobeniusArms μ.transpose

/-- Unfolding lemma for `frobeniusArms`. -/
theorem frobeniusArms_def (μ : YoungDiagram) :
    frobeniusArms μ = (range μ.durfeeSize).image fun i => μ.rowLen i - i - 1 :=
  (rfl)

/-- Unfolding lemma for `frobeniusLegs`. -/
theorem frobeniusLegs_def (μ : YoungDiagram) : frobeniusLegs μ = frobeniusArms μ.transpose :=
  (rfl)

/-- A number is a Frobenius arm of `μ` if it is `rowLen i - i - 1` for a row `i` meeting the
diagonal inside `μ`. -/
theorem mem_frobeniusArms {μ : YoungDiagram} {a : ℕ} :
    a ∈ frobeniusArms μ ↔ ∃ i < μ.durfeeSize, μ.rowLen i - i - 1 = a := by
  simp [frobeniusArms_def]

/-- The arms in set form are the arm lengths `armLength μ (i, i)` of the diagonal cells. -/
theorem frobeniusArms_eq_image_armLength (μ : YoungDiagram) :
    frobeniusArms μ = (range μ.durfeeSize).image fun i => μ.armLength (i, i) := by
  simp [frobeniusArms_def, armLength_def]

/-- The legs in set form are the leg lengths `legLength μ (i, i)` of the diagonal cells. -/
theorem frobeniusLegs_eq_image_legLength (μ : YoungDiagram) :
    frobeniusLegs μ = (range μ.durfeeSize).image fun i => μ.legLength (i, i) := by
  simp [frobeniusLegs_def, frobeniusArms_def, legLength_def]

/-- A number is a Frobenius leg of `μ` if it is `colLen j - j - 1` for a column `j` meeting the
diagonal inside `μ`. -/
theorem mem_frobeniusLegs {μ : YoungDiagram} {b : ℕ} :
    b ∈ frobeniusLegs μ ↔ ∃ j < μ.durfeeSize, μ.colLen j - j - 1 = b := by
  simp [frobeniusLegs_def, frobeniusArms_def]

/-- Transposition turns the arms into the legs. -/
@[simp]
theorem frobeniusArms_transpose (μ : YoungDiagram) :
    frobeniusArms μ.transpose = frobeniusLegs μ :=
  (rfl)

/-- Transposition turns the legs into the arms. -/
@[simp]
theorem frobeniusLegs_transpose (μ : YoungDiagram) :
    frobeniusLegs μ.transpose = frobeniusArms μ := by
  rw [frobeniusLegs_def, transpose_transpose]

/-- There are `durfeeSize μ` Frobenius arms, since the arm lengths of the diagonal cells strictly
decrease. -/
@[simp]
theorem card_frobeniusArms (μ : YoungDiagram) : #(frobeniusArms μ) = μ.durfeeSize := by
  rw [frobeniusArms_eq_image_armLength, card_image_of_injOn, card_range]
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (μ.armLength_diag_lt_armLength_diag h hj).ne'
  · exact h
  · exact absurd hij (μ.armLength_diag_lt_armLength_diag h hi).ne

/-- There are `durfeeSize μ` Frobenius legs. -/
@[simp]
theorem card_frobeniusLegs (μ : YoungDiagram) : #(frobeniusLegs μ) = μ.durfeeSize := by
  rw [← frobeniusArms_transpose, card_frobeniusArms, durfeeSize_transpose]

/-! ### Surjectivity -/

/-- The number of elements of `A` that are at least `t`. -/
private def countGE (A : Finset ℕ) (t : ℕ) : ℕ :=
  #{x ∈ A | t ≤ x}

/-- All elements of `A` are at least `0`. -/
private theorem countGE_zero (A : Finset ℕ) : countGE A 0 = #A := by
  simp [countGE]

/-- At most `#A` elements of `A` are at least `t`. -/
private theorem countGE_le_card (A : Finset ℕ) (t : ℕ) : countGE A t ≤ #A :=
  card_filter_le _ _

/-- Raising the threshold lowers the count. -/
private theorem countGE_anti (A : Finset ℕ) {t t' : ℕ} (h : t ≤ t') :
    countGE A t' ≤ countGE A t :=
  card_le_card (monotone_filter_right _ fun _ _ hx => h.trans hx)

/-- At most `t' - t` elements of `A` lie in `[t, t')`. -/
private theorem countGE_le_add (A : Finset ℕ) (t t' : ℕ) :
    countGE A t ≤ countGE A t' + (t' - t) := by
  have hsub : {x ∈ A | t ≤ x} ⊆ {x ∈ A | t' ≤ x} ∪ Ico t t' := fun x hx => by
    simp only [mem_filter, mem_union, mem_Ico] at hx ⊢
    rcases le_or_gt t' x with h' | h'
    · exact Or.inl ⟨hx.1, h'⟩
    · exact Or.inr ⟨hx.2, h'⟩
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by simp [countGE]))

/-- An element `x` of `A` is counted at threshold `x` but not at `x + 1`. -/
private theorem countGE_succ_lt_of_mem {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) :
    countGE A (x + 1) < countGE A x := by
  refine card_lt_card ⟨monotone_filter_right _ fun _ _ hy => (Nat.le_succ x).trans hy, fun h => ?_⟩
  have := h (mem_filter.2 ⟨hx, le_rfl⟩)
  simp at this

/-- If the count drops from threshold `x` to `x + 1`, then `x ∈ A`. -/
private theorem mem_of_countGE_succ_lt {A : Finset ℕ} {x : ℕ}
    (h : countGE A (x + 1) < countGE A x) : x ∈ A := by
  obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [mem_filter, not_and, not_le] at hy hy'
  obtain rfl : y = x := by have := hy' hy.1; omega
  exact hy.1

/-- The cells `(i, j)` of the diagram with Frobenius coordinates `(A | B)`: on or above the
diagonal when more than `i` elements of `A` are at least `j - i`, on or below it when more than
`j` elements of `B` are at least `i - j`. -/
private def FrobeniusCell (A B : Finset ℕ) (c : ℕ × ℕ) : Prop :=
  c.1 ≤ c.2 ∧ c.1 < countGE A (c.2 - c.1) ∨ c.2 ≤ c.1 ∧ c.2 < countGE B (c.1 - c.2)

/-- Membership of a cell is decidable. -/
private instance (A B : Finset ℕ) : DecidablePred (FrobeniusCell A B) := fun _ => by
  unfold FrobeniusCell
  infer_instance

/-- The cells on and above the diagonal: `(i, i + t)` is a cell when more than `i` elements of
`A` are at least `t`. -/
private theorem frobeniusCell_add_iff {A B : Finset ℕ} (h : #A = #B) (i t : ℕ) :
    FrobeniusCell A B (i, i + t) ↔ i < countGE A t := by
  unfold FrobeniusCell
  dsimp only
  rw [Nat.add_sub_cancel_left]
  rcases t with _ | t
  · simp only [add_zero, le_refl, true_and, Nat.sub_self, countGE_zero, h, or_self]
  · have : ¬i + (t + 1) ≤ i := by omega
    simp only [this, false_and, or_false, Nat.le_add_right, true_and]

/-- Swapping `A` and `B` transposes the cells. -/
private theorem frobeniusCell_swap {A B : Finset ℕ} {c : ℕ × ℕ} :
    FrobeniusCell A B c ↔ FrobeniusCell B A c.swap := by
  unfold FrobeniusCell
  rw [Prod.fst_swap, Prod.snd_swap, or_comm]

/-- The cells of the diagram with Frobenius coordinates `(A | B)` lie in a bounded box. -/
private theorem frobeniusCell_lt {A B : Finset ℕ} {c : ℕ × ℕ} (hc : FrobeniusCell A B c) :
    c.1 < #A + #B + A.sup id + B.sup id + 1 ∧ c.2 < #A + #B + A.sup id + B.sup id + 1 := by
  have key (S : Finset ℕ) (t m : ℕ) (h : m < countGE S t) : m < #S ∧ t ≤ S.sup id := by
    refine ⟨h.trans_le (countGE_le_card S t), ?_⟩
    obtain ⟨x, hx⟩ := card_pos.1 (Nat.zero_lt_of_lt h)
    rw [mem_filter] at hx
    exact hx.2.trans (le_sup (f := id) hx.1)
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := key A _ _ h2
    omega
  · have := key B _ _ h2
    omega

/-- The cells of the diagram with Frobenius coordinates `(A | B)` form a lower set when
`#A = #B`: the inequality `countGE_le_add` replaces the strict decrease of the sorted sets. -/
private theorem frobeniusCell_of_le {A B : Finset ℕ} (h : #A = #B) {i j i' j' : ℕ} (hi : i' ≤ i)
    (hj : j' ≤ j) (hc : FrobeniusCell A B (i, j)) : FrobeniusCell A B (i', j') := by
  have hA := countGE_le_card A (j - i)
  have hB := countGE_le_card B (i - j)
  unfold FrobeniusCell at hc ⊢
  dsimp only at hc ⊢
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have f1 := countGE_anti A (show j' - i' ≤ j - i' by omega)
    have f2 := countGE_le_add A (j - i) (j - i')
    have f3 := countGE_le_add B 0 (i' - j')
    rw [countGE_zero] at f3
    omega
  · have f1 := countGE_anti B (show i' - j' ≤ i - j' by omega)
    have f2 := countGE_le_add B (i - j) (i - j')
    have f3 := countGE_le_add A 0 (j' - i')
    rw [countGE_zero] at f3
    omega

/-- The diagram with Frobenius coordinates `(A | B)`, for `#A = #B`. -/
private def frobeniusDiagram (A B : Finset ℕ) (h : #A = #B) : YoungDiagram where
  cells := {c ∈ range (#A + #B + A.sup id + B.sup id + 1) ×ˢ
    range (#A + #B + A.sup id + B.sup id + 1) | FrobeniusCell A B c}
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨hi, hj⟩ hc
    rw [mem_coe, mem_filter] at hc ⊢
    have hb := frobeniusCell_of_le h hi hj hc.2
    exact ⟨mem_product.2 ⟨mem_range.2 (frobeniusCell_lt hb).1, mem_range.2 (frobeniusCell_lt hb).2⟩,
      hb⟩

/-- The cells of `frobeniusDiagram A B h` are the cells of `FrobeniusCell A B`. -/
private theorem mem_frobeniusDiagram {A B : Finset ℕ} {h : #A = #B} {c : ℕ × ℕ} :
    c ∈ frobeniusDiagram A B h ↔ FrobeniusCell A B c := by
  rw [← mem_cells]
  simp only [frobeniusDiagram, mem_filter, mem_product, mem_range]
  exact ⟨And.right, fun hc => ⟨frobeniusCell_lt hc, hc⟩⟩

/-- A diagram whose cells `(i, i + t)` on and above the diagonal are those with `i` less than the
number of elements of `A` that are at least `t` has Frobenius arms `A`. -/
private theorem frobeniusArms_eq_of_forall {μ : YoungDiagram} {A : Finset ℕ}
    (hμ : ∀ i t, (i, i + t) ∈ μ ↔ i < countGE A t) : frobeniusArms μ = A := by
  have hd : μ.durfeeSize = #A := eq_of_forall_lt_iff fun i => by
    rw [← mk_mem_iff_lt_durfeeSize, ← countGE_zero, ← hμ, add_zero]
  have hrow (i t : ℕ) (hi : i < μ.durfeeSize) :
      t ≤ μ.rowLen i - i - 1 ↔ i < countGE A t := by
    have hii := mem_iff_lt_rowLen.1 ((mk_mem_iff_lt_durfeeSize μ i).2 hi)
    rw [← hμ, mem_iff_lt_rowLen]
    omega
  ext x
  rw [mem_frobeniusArms]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine mem_of_countGE_succ_lt ?_
    have h1 := (hrow i _ hi).1 le_rfl
    have h2 := mt (hrow i (μ.rowLen i - i - 1 + 1) hi).2 (by omega)
    omega
  · intro hx
    have hlt := countGE_succ_lt_of_mem hx
    have hi : countGE A (x + 1) < μ.durfeeSize := hd ▸ hlt.trans_le (countGE_le_card A x)
    refine ⟨countGE A (x + 1), hi, le_antisymm ?_ ((hrow _ x hi).2 hlt)⟩
    by_contra hne
    exact lt_irrefl _ ((hrow _ (x + 1) hi).1 (by omega))

/-- Every pair `(A, B)` of finite sets of naturals of equal cardinality is the pair of Frobenius
coordinates of a Young diagram. -/
theorem exists_frobenius_eq {A B : Finset ℕ} (h : #A = #B) :
    ∃ μ : YoungDiagram, frobeniusArms μ = A ∧ frobeniusLegs μ = B :=
  ⟨frobeniusDiagram A B h,
    frobeniusArms_eq_of_forall fun i t => by rw [mem_frobeniusDiagram, frobeniusCell_add_iff h],
    frobeniusArms_eq_of_forall fun i t => by
      rw [mem_transpose, Prod.swap_prod_mk, mem_frobeniusDiagram, frobeniusCell_swap,
        Prod.swap_prod_mk, frobeniusCell_add_iff h.symm]⟩

end YoungDiagram
