/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Data.Fin.StrictAnti

/-!
# Beta-numbers of a Young diagram

Fix a Young diagram `μ` and a bound `r` on its number of rows. The `i`-th **beta-number**
`YoungDiagram.betaNumber μ r i = μ.rowLen i + (r - 1 - i)` is the length of row `i` plus the number
`r - 1 - i` of rows of the bounding `r`-row strip that lie below it. Adding that shift to the weakly
decreasing row lengths makes the beta-numbers strictly decrease across the indices `i < j < r`
inside the bound, so those `r` numbers are pairwise distinct; that is the whole point of the
construction.  This file also records that the natural-number product of their differences casts
to the corresponding integer product.

Beta-numbers are the bookkeeping device behind the Frobenius determinant formula and the
Frame-Robinson-Thrall route to the hook-length formula. Their relation to hook lengths --- for the
exact row count `r = μ.colLen 0` the beta-numbers of the nonempty rows `i < μ.colLen 0` are the
hook lengths of the first column, and in general they describe a row of hook lengths --- needs the
hook-length API and is developed in `TauCeti/Combinatorics/Young/HookLength/BetaNumbers.lean`.

## Main definitions

* `YoungDiagram.betaNumber`: the beta-numbers of `μ` relative to a bound `r` on its number of rows.
* `YoungDiagram.betaSet`: the set of occupied positions on the `r`-bead abacus.

## Main results

* `YoungDiagram.betaNumber_bot`: the beta-numbers of the empty diagram are the staircase
  `r - 1 - i`.
* `YoungDiagram.betaNumber_lt_betaNumber`: the beta-numbers strictly decrease across the indices
  `i < j < r` inside the bound.
* `YoungDiagram.injOn_betaNumber`: the beta-numbers of the indices `i < r` are pairwise distinct.
* `YoungDiagram.strictAnti_betaNumber`: the beta-numbers relative to `r` are strictly antitone on
  `Fin r`, and `YoungDiagram.exists_eq_betaNumber_of_strictAnti`: conversely every strictly antitone
  `Fin r → ℕ` is the sequence of beta-numbers of a diagram with at most `r` rows.
* `YoungDiagram.eq_of_betaNumber_eq`: a Young diagram with at most `r` rows is determined by its
  beta-numbers of the indices `i < r`.
* `YoungDiagram.orderEmbOfFin_betaSet`: sorting the positions reads the rows in reverse order.
* `Finset.exists_youngDiagram_betaSet_eq`: every finite set of positions arises this way.
* `YoungDiagram.sum_betaNumber`: the beta-numbers of a diagram with at most `r` rows total its
  number of cells plus the staircase `∑_j (r - 1 - j)`.
* `YoungDiagram.prod_cells_apply_add_sub_mul_prod_range_eq_prod_range_betaNumber`: the shifted
  contents `r + j - i` of the cells of row `i` are the numbers from `r - i` to `βᵢ`.
* `YoungDiagram.cast_prod_betaNumber_sub`: casts the product of beta-number differences from
  `ℕ` to `ℤ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I, Section
  1, Example 1, for beta-numbers and the description of a row of hook lengths by them.
-/

public section

namespace YoungDiagram

variable {μ : YoungDiagram} {r i j : ℕ}

/-- The `i`-th **beta-number** of a Young diagram `μ`, relative to a bound `r` on its number of
rows: the length of row `i` plus the number `r - 1 - i` of rows of the bounding `r`-row strip that
lie below it. For `r = μ.colLen 0` and a nonempty row `i < μ.colLen 0` this is the hook length of
the first cell of row `i`; see `YoungDiagram.betaNumber_eq_hookLength`. -/
def betaNumber (μ : YoungDiagram) (r i : ℕ) : ℕ := μ.rowLen i + (r - 1 - i)

theorem betaNumber_def (μ : YoungDiagram) (r i : ℕ) :
    μ.betaNumber r i = μ.rowLen i + (r - 1 - i) := (rfl)

/-- The beta-numbers of the empty diagram are the staircase `r - 1 - i`. -/
@[simp]
theorem betaNumber_bot (r i : ℕ) : (⊥ : YoungDiagram).betaNumber r i = r - 1 - i := by
  rw [betaNumber_def, rowLen_bot, zero_add]

/-- The beta-numbers strictly decrease along the rows, because the row lengths are weakly
decreasing while the shifts `r - 1 - i` strictly decrease. -/
theorem betaNumber_lt_betaNumber (μ : YoungDiagram) (hij : i < j) (hj : j < r) :
    μ.betaNumber r j < μ.betaNumber r i := by
  have := μ.rowLen_anti i j hij.le
  simp only [betaNumber_def]
  omega

-- The antecedents of `betaNumber_lt_betaNumber` mention no beta-number, so the `@[grind →]`
-- pattern does not exist; the useful trigger is a pair of beta-numbers sharing a bound, which is
-- what makes `grind` derive `βᵢ ≠ βⱼ` and `βᵢ - βⱼ ≠ 0` on its own.
grind_pattern betaNumber_lt_betaNumber => μ.betaNumber r i, μ.betaNumber r j

/-- The beta-numbers of a diagram relative to any `r` are weakly decreasing over all rows,
including those beyond the bound. -/
theorem antitone_betaNumber (μ : YoungDiagram) (r : ℕ) : Antitone (μ.betaNumber r) := by
  intro i j hij
  have := μ.rowLen_anti i j hij
  simp only [betaNumber_def]
  omega

/-- The beta-numbers of the rows inside the bound strictly decrease. -/
theorem strictAntiOn_betaNumber (μ : YoungDiagram) (r : ℕ) :
    StrictAntiOn (μ.betaNumber r) (Set.Iio r) :=
  fun _ _ _ hb hab => μ.betaNumber_lt_betaNumber hab (Set.mem_Iio.mp hb)

/-- The beta-numbers of the rows inside the bound are pairwise distinct. -/
theorem injOn_betaNumber (μ : YoungDiagram) (r : ℕ) :
    Set.InjOn (μ.betaNumber r) (Set.Iio r) :=
  (μ.strictAntiOn_betaNumber r).injOn

/-- **A Young diagram is determined by its beta-numbers**: two diagrams with at most `r` rows whose
beta-numbers relative to `r` agree at every index `i < r` are equal.  Inside the bound the row
lengths are recovered by subtracting the common shift `r - 1 - i`, and outside it both diagrams
have empty rows. -/
theorem eq_of_betaNumber_eq {ν : YoungDiagram} (hμ : μ.colLen 0 ≤ r) (hν : ν.colLen 0 ≤ r)
    (h : ∀ i < r, μ.betaNumber r i = ν.betaNumber r i) : μ = ν := by
  refine rowLen_injective (funext fun i => ?_)
  by_cases hi : i < r
  · have := h i hi
    rw [betaNumber_def, betaNumber_def] at this
    omega
  · rw [rowLen_eq_zero_iff.mpr (hμ.trans (Nat.not_lt.mp hi)),
      rowLen_eq_zero_iff.mpr (hν.trans (Nat.not_lt.mp hi))]

/-- The beta-numbers relative to a bound `r` strictly decrease along the indices `Fin r`. -/
theorem strictAnti_betaNumber (μ : YoungDiagram) (r : ℕ) :
    StrictAnti fun j : Fin r => μ.betaNumber r j :=
  fun _ j hij => μ.betaNumber_lt_betaNumber (Fin.lt_def.mp hij) j.isLt

/-- **A strictly decreasing sequence of naturals is a sequence of beta-numbers.**  Every strictly
antitone `η : Fin r → ℕ` is the sequence of beta-numbers relative to `r` of a Young diagram with at
most `r` rows, unique by `YoungDiagram.eq_of_betaNumber_eq`.  Strict decrease is exactly what makes
the differences `η j - (r - 1 - j)` weakly decreasing and nonnegative, hence row lengths. -/
theorem exists_eq_betaNumber_of_strictAnti {r : ℕ} {η : Fin r → ℕ} (hη : StrictAnti η) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ r ∧ ∀ j : Fin r, μ.betaNumber r j = η j := by
  have hshift : ∀ j : Fin r, r - 1 - (j : ℕ) ≤ η j := by
    intro j
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    set L : Fin r := ⟨r - 1, by omega⟩ with _hLdef
    have hLval : (L : ℕ) = r - 1 := rfl
    have hle : j ≤ L := Fin.le_def.mpr (by rw [hLval]; omega)
    have hgap := hη.add_sub_le_nat hle
    rw [hLval] at hgap
    omega
  have hanti : Antitone fun j : Fin r => η j - (r - 1 - (j : ℕ)) := by
    intro i j hij
    dsimp only
    have hgap := hη.add_sub_le_nat hij
    have hi := hshift i
    have hj := hshift j
    have _ : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hij
    have _ : (j : ℕ) < r := j.isLt
    omega
  refine ⟨ofRowLensFin _ hanti, colLen_zero_ofRowLensFin_le _ hanti, fun j => ?_⟩
  rw [betaNumber_def, rowLen_ofRowLensFin]
  have := hshift j
  omega

open Finset

/-- The `r` positions occupied by beads, using the first `r` rows and padding with zeros. -/
def betaSet (μ : YoungDiagram) (r : ℕ) : Finset ℕ :=
  univ.image fun i : Fin r ↦ μ.betaNumber r i

/-- The occupied positions are the image of the row indices under the beta-number map. -/
theorem betaSet_def (μ : YoungDiagram) (r : ℕ) :
    μ.betaSet r = univ.image fun i : Fin r ↦ μ.betaNumber r i := (rfl)

/-- A bead position is the beta-number of one of the first `r` rows. -/
@[simp] theorem mem_betaSet {x : ℕ} : x ∈ μ.betaSet r ↔ ∃ i : Fin r, μ.betaNumber r i = x := by
  simp [betaSet]

/-- Even the padding rows contribute distinct beads. -/
@[simp] theorem card_betaSet (μ : YoungDiagram) (r : ℕ) : (μ.betaSet r).card = r := by
  simp [betaSet, card_image_of_injective _ (μ.strictAnti_betaNumber r).injective]

/-- The beads of the empty diagram fill the first `r` positions. -/
@[simp] theorem betaSet_bot (r : ℕ) : (⊥ : YoungDiagram).betaSet r = range r := by
  ext x
  simp only [mem_betaSet, betaNumber_bot, mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    omega
  · intro hx
    exact ⟨⟨r - 1 - x, by omega⟩, by simp only; omega⟩

/-- Padding a display by `k` beads shifts its positions by `k` and fills the first `k` positions. -/
theorem betaSet_add (hμ : μ.colLen 0 ≤ r) (k : ℕ) :
    μ.betaSet (r + k) = range k ∪ (μ.betaSet r).image (· + k) := by
  ext x
  simp only [mem_union, mem_range, mem_image, mem_betaSet, betaNumber_def]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : (i : ℕ) < r
    · exact Or.inr ⟨_, ⟨⟨i, hi⟩, rfl⟩, by simp only; omega⟩
    · rw [rowLen_eq_zero_iff.mpr (by omega)]
      exact Or.inl (by omega)
  · rintro (hx | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · refine ⟨⟨r + k - 1 - x, by omega⟩, ?_⟩
      simp only
      rw [rowLen_eq_zero_iff.mpr (by omega)]
      omega
    · exact ⟨⟨i, by omega⟩, by simp only; omega⟩

/-- Sorting the occupied positions in increasing order reads the first `r` rows in reverse. -/
@[simp] theorem orderEmbOfFin_betaSet (μ : YoungDiagram) (r : ℕ) (i : Fin r) :
    (μ.betaSet r).orderEmbOfFin (card_betaSet μ r) i = μ.betaNumber r i.rev := by
  have h := orderEmbOfFin_unique (card_betaSet μ r)
    (fun j : Fin r ↦ mem_betaSet.mpr ⟨j.rev, rfl⟩)
    ((μ.strictAnti_betaNumber r).comp Fin.rev_strictAnti)
  exact (congrFun h i).symm

/-- The occupied positions determine a diagram with at most `r` rows. -/
theorem eq_of_betaSet_eq {ν : YoungDiagram} (hμ : μ.colLen 0 ≤ r) (hν : ν.colLen 0 ≤ r)
    (h : μ.betaSet r = ν.betaSet r) : μ = ν := by
  have heq := congrArg (fun s : Finset ℕ ↦ (s : Set ℕ)) h
  simp only [betaSet, coe_image, coe_univ, Set.image_univ,
    (μ.strictAnti_betaNumber r).range_inj_of_wellFoundedGT (ν.strictAnti_betaNumber r)] at heq
  exact eq_of_betaNumber_eq hμ hν fun i hi ↦ congrFun heq ⟨i, hi⟩

/-- Every finite set of bead positions comes from a diagram with at most one row per bead. -/
theorem _root_.Finset.exists_youngDiagram_betaSet_eq (s : Finset ℕ) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ s.card ∧ μ.betaSet s.card = s := by
  obtain ⟨μ, hμ, h⟩ := exists_eq_betaNumber_of_strictAnti
    ((s.orderEmbOfFin rfl).strictMono.comp_strictAnti Fin.rev_strictAnti)
  refine ⟨μ, hμ, ?_⟩
  rw [betaSet, funext h, ← image_image, image_univ_of_surjective Fin.rev_involutive.surjective,
    image_orderEmbOfFin_univ]

/-- The Young diagram encoded by a finite set of beta-numbers. Its rows are the elements
in decreasing order with the staircase subtracted. -/
noncomputable def ofBetaSet (s : Finset ℕ) : YoungDiagram :=
  s.exists_youngDiagram_betaSet_eq.choose

/-- The diagram of a beta-set has at most as many rows as the set has beads. -/
theorem colLen_zero_ofBetaSet_le (s : Finset ℕ) : (ofBetaSet s).colLen 0 ≤ s.card :=
  s.exists_youngDiagram_betaSet_eq.choose_spec.1

/-- Reading a reconstructed diagram with the original bead count recovers the set. -/
@[simp] theorem betaSet_ofBetaSet (s : Finset ℕ) : (ofBetaSet s).betaSet s.card = s :=
  s.exists_youngDiagram_betaSet_eq.choose_spec.2

/-- Row `j` of the reconstructed diagram has length given by the `j`th bead in decreasing
order (starting at zero), minus the number of beads after it. -/
theorem rowLen_ofBetaSet (s : Finset ℕ) (j : Fin s.card) :
    (ofBetaSet s).rowLen j = s.orderEmbOfFin rfl j.rev - (s.card - 1 - j.val) := by
  have h := orderEmbOfFin_betaSet (ofBetaSet s) s.card j.rev
  simp only [orderEmbOfFin_apply, betaSet_ofBetaSet, Fin.rev_rev, betaNumber_def] at h
  simp only [orderEmbOfFin_apply, h, Nat.add_sub_cancel]

/-- Reconstruction from a display covering every row recovers the original diagram. -/
@[simp] theorem ofBetaSet_betaSet (hμ : μ.colLen 0 ≤ r) : ofBetaSet (μ.betaSet r) = μ := by
  apply eq_of_betaSet_eq (r := (μ.betaSet r).card) (colLen_zero_ofBetaSet_le _)
  · simpa using hμ
  · rw [betaSet_ofBetaSet, card_betaSet]

/-- A packed display reconstructs the empty Young diagram. -/
@[simp] theorem ofBetaSet_range (r : ℕ) : ofBetaSet (range r) = ⊥ := by
  rw [← betaSet_bot]
  exact ofBetaSet_betaSet (by simp)

/-- The empty beta-set reconstructs the empty Young diagram. -/
@[simp] theorem ofBetaSet_empty : ofBetaSet ∅ = ⊥ := by
  simpa only [range_zero] using ofBetaSet_range 0

/-- **The beta-numbers of a diagram total its size plus the staircase.**  For a diagram with at most
`r` rows the row lengths add up to the number of cells, and the shifts add up separately. -/
theorem sum_betaNumber (μ : YoungDiagram) {r : ℕ} (hμ : μ.colLen 0 ≤ r) :
    ∑ j : Fin r, μ.betaNumber r j = μ.card + ∑ j : Fin r, (r - 1 - (j : ℕ)) := by
  simp only [betaNumber_def]
  rw [Finset.sum_add_distrib, card_eq_sum_range_rowLen μ hμ,
    Fin.sum_univ_eq_sum_range (fun i => μ.rowLen i) r]

/-- The sum of the bead positions exceeds that of a packed display by the diagram's size. -/
theorem sum_betaSet (hμ : μ.colLen 0 ≤ r) :
    ∑ x ∈ μ.betaSet r, x = μ.card + ∑ x ∈ range r, x := by
  have hsum (ν : YoungDiagram) : ∑ x ∈ ν.betaSet r, x = ∑ i : Fin r, ν.betaNumber r i := by
    rw [betaSet_def, sum_image]
    exact fun _ _ _ _ h ↦ (ν.strictAnti_betaNumber r).injective h
  rw [← betaSet_bot, hsum, hsum, sum_betaNumber μ hμ]
  simp only [betaNumber_bot]

/-- The Vandermonde-style product of the differences of the beta-numbers is computed by the same
formula over `ℤ`, the differences being nonnegative. -/
theorem cast_prod_betaNumber_sub (μ : YoungDiagram) (r : ℕ) :
    ((∏ k ∈ range r, ∏ l ∈ Ico (k + 1) r, (μ.betaNumber r k - μ.betaNumber r l) : ℕ) : ℤ)
      = ∏ k ∈ range r, ∏ l ∈ Ico (k + 1) r,
          ((μ.betaNumber r k : ℤ) - (μ.betaNumber r l : ℤ)) := by
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [mem_Ico] at hl
  exact Nat.cast_sub (μ.betaNumber_lt_betaNumber (by omega) hl.2).le

/-- **Contents through beta-numbers.** Row `i < r` of a Young diagram `μ` with at most `r` rows
has the cells `(i, c)` for `c < μ.rowLen i`, at which `r + c - i` runs through the consecutive
numbers `r - i, …, βᵢ`. So for any `f : ℕ → M`, the values of `f` at the shifted contents
`r + c₂ - c₁` of the cells of `μ`, together with `f 1 * ⋯ * f (r - 1 - i)` for each row `i < r`,
multiply to `∏_{i < r} (f 1 * ⋯ * f βᵢ)`. -/
theorem prod_cells_apply_add_sub_mul_prod_range_eq_prod_range_betaNumber {M : Type*}
    [CommMonoid M] (μ : YoungDiagram) {r : ℕ} (hμ : μ.colLen 0 ≤ r) (f : ℕ → M) :
    (∏ c ∈ μ.cells, f (r + c.2 - c.1)) * ∏ i ∈ Finset.range r, ∏ m ∈ Finset.range (r - 1 - i),
        f (m + 1)
      = ∏ i ∈ Finset.range r, ∏ m ∈ Finset.range (μ.betaNumber r i), f (m + 1) := by
  rw [prod_cells_eq_prod_range μ hμ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi : i < r := Finset.mem_range.mp hi
  rw [betaNumber_def, add_comm, Finset.prod_range_add, mul_comm]
  exact congrArg _ (Finset.prod_congr rfl fun c _ => congrArg f (by omega))

end YoungDiagram
