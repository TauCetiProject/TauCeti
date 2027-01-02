/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.BoxLattice.Basic
public import TauCeti.Combinatorics.Young.Rect.Basic
public import TauCeti.Data.Finset.Inversions

import Mathlib.Order.Hom.Set
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Young.Rect.Partitions
import TauCeti.Data.Finset.FinTwo

/-!
# Partitions in a rectangle, transposition, and boundary words

This file relates the two models for partitions fitting inside a `k × j` rectangle — Young's box
lattice `TauCeti.YoungBox k j` of antitone sequences `Fin k → Fin (j + 1)` and the order ideal
`Set.Iic (YoungDiagram.rect k j)` — and establishes the boundary-word bijection to binary words of
length `j + k` with `k` ones, preserving size as the inversion count:

* **Box-partition bridge** (`YoungDiagram.boxPartitionOrderIso`,
  `YoungDiagram.card_boxPartitionOrderIso`, `YoungDiagram.card_boxPartitionOrderIso_eq_grade`):
  reading an element `f : TauCeti.YoungBox k j` as row lengths via `YoungDiagram.ofRowLensFin` is
  an order isomorphism `TauCeti.YoungBox k j ≃o Set.Iic (YoungDiagram.rect k j)` taking the grade
  `grade ℕ f = ∑ i, (f.val i : ℕ)` to the number of cells of the diagram.
* **Rectangular transposition** (`YoungDiagram.rectTransposeOrderIso`,
  `YoungDiagram.card_rectTransposeOrderIso`): restricting `YoungDiagram.transposeOrderIso` gives a
  size-preserving order isomorphism `Set.Iic (rect d m) ≃o Set.Iic (rect m d)`.
* **Boundary words** (`YoungDiagram.boundaryWord`, `YoungDiagram.boundaryWordEquiv`): for
  `μ ∈ Set.Iic (rect k j)`, the binary word `w_μ : Fin (j + k) → Fin 2` placing `1` at the
  strictly increasing positions `i + j - μ.rowLen i` (`i : Fin k`) is the characteristic vector of
  the reversed beta-number subset `YoungDiagram.rectBetaSet μ`. It has `k` ones
  (`card_boundaryWord_eq_one`), inversion count `μ.val.card` (`card_inversions_boundaryWord`), and
  gives a bijection onto binary words of length `j + k` with `k` ones (`bijective_boundaryWord`).

## Main definitions

* `YoungDiagram.boxPartitionOrderIso`: order isomorphism
  `TauCeti.YoungBox k j ≃o Set.Iic (rect k j)`.
* `YoungDiagram.rectTransposeOrderIso`: order isomorphism
  `Set.Iic (rect d m) ≃o Set.Iic (rect m d)`.
* `YoungDiagram.boundaryWord`: the boundary word `Fin (j + k) → Fin 2` of
  `μ ∈ Set.Iic (rect k j)`.
* `YoungDiagram.boundaryWordEquiv`: the equivalence between `Set.Iic (rect k j)` and
  `{w : Fin (j + k) → Fin 2 // #{p | w p = 1} = k}`.

## Main results

* `YoungDiagram.card_boxPartitionOrderIso`, `YoungDiagram.card_boxPartitionOrderIso_eq_grade`,
  `YoungDiagram.grade_boxPartitionOrderIso_symm`: cell-count and grade identities for
  `boxPartitionOrderIso`.
* `YoungDiagram.card_rectTransposeOrderIso`: transposition in a rectangle preserves cell count.
* `YoungDiagram.card_boundaryWord_eq_one`: `#{p | boundaryWord μ p = 1} = k`.
* `YoungDiagram.card_inversions_boundaryWord`:
  `#((univ : Finset (Fin (j + k))).inversions (boundaryWord μ)) = μ.val.card`.
* `YoungDiagram.bijective_boundaryWord`: `boundaryWord` is a bijection from
  `Set.Iic (rect k j)` onto `{w : Fin (j + k) → Fin 2 // #{p | w p = 1} = k}`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Cambridge University Press,
  2012, Section 1.7, Propositions 1.7.1 and 1.7.3, pp. 64–67.
-/

public section

open Finset

namespace YoungDiagram

/-! ### Box partitions and rectangular transposition -/

/-- Order isomorphism between Young's box lattice `TauCeti.YoungBox k j` and Young diagrams inside
the `k × j` rectangle, sending an antitone sequence to the diagram with those row lengths. -/
def boxPartitionOrderIso (k j : ℕ) :
    TauCeti.YoungBox k j ≃o Set.Iic (rect k j) where
  toFun f :=
    ⟨ofRowLensFin (fun i ↦ (f.val i : ℕ)) (Fin.val_strictMono.monotone.comp_antitone f.property),
      le_rect_iff.mpr ⟨colLen_zero_ofRowLensFin_le _ _, by
        by_cases hk : 0 < k
        · exact (rowLen_ofRowLensFin _ _ ⟨0, hk⟩).trans_le (Fin.is_le (f.val ⟨0, hk⟩))
        · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]
          exact Nat.zero_le j⟩⟩
  invFun μ :=
    ⟨fun i ↦ ⟨μ.val.rowLen i, Nat.lt_succ_of_le
        ((μ.val.rowLen_anti 0 i (Nat.zero_le _)).trans (le_rect_iff.mp μ.property).right)⟩,
      fun _ _ h ↦ Fin.mk_le_mk.mpr (μ.val.rowLen_anti _ _ h)⟩
  left_inv f := Subtype.ext <| funext fun i ↦ Fin.ext <| rowLen_ofRowLensFin _ _ i
  right_inv μ := Subtype.ext <| ofRowLensFin_rowLen μ.val (le_rect_iff.mp μ.property).left
  map_rel_iff' {f g} := by
    change ofRowLensFin (fun i ↦ (f.val i : ℕ)) _ ≤ ofRowLensFin (fun i ↦ (g.val i : ℕ)) _ ↔ f ≤ g
    rw [le_iff_forall_rowLen_le]
    refine ⟨fun h i ↦ Fin.le_def.mpr (by simpa using h i), fun h i ↦ ?_⟩
    by_cases hi : i < k
    · simpa only [rowLen_ofRowLensFin _ _ ⟨i, hi⟩] using Fin.le_def.mp (h ⟨i, hi⟩)
    · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
        rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi)]

/-- Row `i` of `boxPartitionOrderIso k j f` has length `f.val i`. -/
@[simp]
theorem rowLen_boxPartitionOrderIso {k j : ℕ} (f : TauCeti.YoungBox k j) (i : Fin k) :
    (boxPartitionOrderIso k j f).val.rowLen i = f.val i :=
  rowLen_ofRowLensFin _ _ i

/-- The inverse of `boxPartitionOrderIso` reads off the first `k` row lengths of a diagram. -/
@[simp]
theorem val_boxPartitionOrderIso_symm_apply {k j : ℕ} (μ : Set.Iic (rect k j)) (i : Fin k) :
    (((boxPartitionOrderIso k j).symm μ).val i : ℕ) = μ.val.rowLen i :=
  (rfl)

/-- The cell count of `boxPartitionOrderIso k j f` is `∑ i, (f.val i : ℕ)`. -/
@[simp]
theorem card_boxPartitionOrderIso {k j : ℕ} (f : TauCeti.YoungBox k j) :
    (boxPartitionOrderIso k j f).val.card = ∑ i, (f.val i : ℕ) :=
  card_ofRowLensFin _ _

/-- The cell count of `boxPartitionOrderIso k j f` equals the grade of `f` in
`TauCeti.YoungBox k j`. -/
theorem card_boxPartitionOrderIso_eq_grade {k j : ℕ} (f : TauCeti.YoungBox k j) :
    (boxPartitionOrderIso k j f).val.card = grade ℕ f :=
  (card_boxPartitionOrderIso f).trans (TauCeti.YoungBox.grade_eq_sum f).symm

/-- The grade of `(boxPartitionOrderIso k j).symm μ` in `TauCeti.YoungBox k j` equals the cell
count of `μ`. -/
theorem grade_boxPartitionOrderIso_symm {k j : ℕ} (μ : Set.Iic (rect k j)) :
    grade ℕ ((boxPartitionOrderIso k j).symm μ) = μ.val.card := by
  rw [← card_boxPartitionOrderIso_eq_grade, OrderIso.apply_symm_apply]

/-- Transposition is an order isomorphism from diagrams in a `d × m` rectangle onto diagrams in
an `m × d` rectangle. -/
def rectTransposeOrderIso (d m : ℕ) :
    Set.Iic (rect d m) ≃o Set.Iic (rect m d) :=
  (transposeOrderIso.Iic (rect d m)).trans (Set.orderIsoOfEq _ _ (by simp))

/-- `rectTransposeOrderIso` sends a diagram to its transpose. -/
@[simp]
theorem rectTransposeOrderIso_apply_val {d m : ℕ} (μ : Set.Iic (rect d m)) :
    (rectTransposeOrderIso d m μ).val = μ.val.transpose :=
  (rfl)

/-- The inverse of `rectTransposeOrderIso` also sends a diagram to its transpose. -/
@[simp]
theorem rectTransposeOrderIso_symm_apply_val {d m : ℕ} (μ : Set.Iic (rect m d)) :
    ((rectTransposeOrderIso d m).symm μ).val = μ.val.transpose :=
  (rfl)

/-- Transposition in a rectangle preserves the number of cells. -/
theorem card_rectTransposeOrderIso {d m : ℕ} (μ : Set.Iic (rect d m)) :
    (rectTransposeOrderIso d m μ).val.card = μ.val.card :=
  card_transpose μ.val

/-! ### Boundary words and inversions -/

/-- Reversal of `Fin (k + j)` cast to `Fin (j + k)`. -/
private def revCast (k j : ℕ) : Fin (k + j) ≃ Fin (j + k) :=
  Fin.revPerm.trans (finCongr (Nat.add_comm k j))

/-- Position of the `i`-th letter `1` in the boundary word of `μ ∈ Set.Iic (rect k j)`, obtained by
reversing the `i`-th beta-number `rectBeta μ i`. -/
private def boundaryPos {k j : ℕ} (μ : Set.Iic (rect k j)) (i : Fin k) : Fin (j + k) :=
  Fin.cast (Nat.add_comm k j) (rectBeta μ i).rev

/-- The value of `boundaryPos μ i` is `i + j - μ.rowLen i`. -/
private theorem val_boundaryPos {k j : ℕ} (μ : Set.Iic (rect k j)) (i : Fin k) :
    (boundaryPos μ i : ℕ) = i.val + j - μ.val.rowLen i.val := by
  have hle : μ.val.rowLen i.val ≤ j :=
    (μ.val.rowLen_anti 0 i.val (Nat.zero_le _)).trans (le_rect_iff.mp μ.property).right
  simp only [boundaryPos, Fin.val_cast, Fin.val_rev, rectBeta_val, betaNumber_def]
  omega

/-- The `1`-positions `boundaryPos μ` are strictly increasing, as the reversal of
`strictAnti_rectBeta`. -/
private theorem strictMono_boundaryPos {k j : ℕ} (μ : Set.Iic (rect k j)) :
    StrictMono (boundaryPos μ) :=
  (Fin.castOrderIso (Nat.add_comm k j)).strictMono.comp
    (Fin.rev_strictAnti.comp (strictAnti_rectBeta μ))

/-- The set of `1`-positions is the image of `rectBetaSet μ` under `revCast k j`. -/
private theorem image_boundaryPos {k j : ℕ} (μ : Set.Iic (rect k j)) :
    univ.image (boundaryPos μ) = (rectBetaSet μ).map (revCast k j).toEmbedding := by
  ext p
  simp only [mem_image, mem_univ, true_and, mem_map, mem_rectBetaSet, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨rectBeta μ i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hp⟩ ↦ ⟨i, hp⟩⟩

/-- The boundary word of a diagram `μ` in a `k × j` rectangle: the letter `1` at the positions
`i + j - μ.rowLen i` (`i < k`), and `0` elsewhere. -/
def boundaryWord {k j : ℕ} (μ : Set.Iic (rect k j)) : Fin (j + k) → Fin 2 :=
  fun p ↦ if ∃ i : Fin k, (p : ℕ) = i + j - μ.val.rowLen i then 1 else 0

/-- Position `p` carries `1` in `boundaryWord μ` exactly when `p = i + j - μ.rowLen i` for some
`i : Fin k`. -/
@[simp]
theorem boundaryWord_eq_one_iff {k j : ℕ} (μ : Set.Iic (rect k j)) (p : Fin (j + k)) :
    boundaryWord μ p = 1 ↔ ∃ i : Fin k, (p : ℕ) = i + j - μ.val.rowLen i := by
  simp [boundaryWord]

/-- Position `p` carries `0` in `boundaryWord μ` exactly when `p ≠ i + j - μ.rowLen i` for every
`i : Fin k`. -/
@[simp]
theorem boundaryWord_eq_zero_iff {k j : ℕ} (μ : Set.Iic (rect k j)) (p : Fin (j + k)) :
    boundaryWord μ p = 0 ↔ ∀ i : Fin k, (p : ℕ) ≠ i + j - μ.val.rowLen i := by
  simp [boundaryWord]

/-- `boundaryWord μ` is the characteristic vector of the reversed beta-number subset
`(rectBetaSet μ).map (revCast k j).toEmbedding`. -/
private theorem boundaryWord_eq_finTwoOrderIso {k j : ℕ} (μ : Set.Iic (rect k j)) :
    boundaryWord μ = finTwoOrderIso ((rectBetaSet μ).map (revCast k j).toEmbedding) := by
  funext p
  rw [← image_boundaryPos]
  simp only [boundaryWord, finTwoOrderIso_apply, mem_image, mem_univ, true_and, Fin.ext_iff,
    val_boundaryPos, eq_comm (a := (p : ℕ))]

/-- `boundaryWord μ p = 1` holds precisely when `p` lies in the range of `boundaryPos μ`. -/
private theorem boundaryWord_eq_one_iff_mem_image {k j : ℕ} (μ : Set.Iic (rect k j))
    (p : Fin (j + k)) :
    boundaryWord μ p = 1 ↔ p ∈ univ.image (boundaryPos μ) := by
  rw [boundaryWord_eq_finTwoOrderIso, ← image_boundaryPos]
  simp [finTwoOrderIso_apply]

/-- The boundary word of a diagram in a `k × j` rectangle has `k` letters `1`. -/
theorem card_boundaryWord_eq_one {k j : ℕ} (μ : Set.Iic (rect k j)) :
    #{p | boundaryWord μ p = 1} = k := by
  rw [boundaryWord_eq_finTwoOrderIso, ← finTwoOrderIso_symm_apply,
    finTwoOrderIso.symm_apply_apply, card_map, card_rectBetaSet]

/-- For each `i : Fin k`, the number of positions `q > boundaryPos μ i` where
`boundaryWord μ q < 1` equals `μ.val.rowLen i`. -/
private theorem card_filter_lt_one_after_boundaryPos {k j : ℕ} (μ : Set.Iic (rect k j))
    (i : Fin k) :
    #{q : Fin (j + k) | boundaryPos μ i < q ∧ boundaryWord μ q < 1} = μ.val.rowLen i.val := by
  have hle : μ.val.rowLen i.val ≤ j :=
    (μ.val.rowLen_anti 0 i.val (Nat.zero_le _)).trans (le_rect_iff.mp μ.property).right
  have hsplit := card_filter_add_card_filter_not (s := Ioi (boundaryPos μ i))
    (p := fun q ↦ boundaryWord μ q = 1)
  have hones : #{q ∈ Ioi (boundaryPos μ i) | boundaryWord μ q = 1} = k - 1 - i.val := by
    have hset : {q ∈ Ioi (boundaryPos μ i) | boundaryWord μ q = 1} =
        (Ioi i).image (boundaryPos μ) := by
      ext q
      simp only [mem_filter, mem_Ioi, mem_image, boundaryWord_eq_one_iff_mem_image, mem_univ,
        true_and]
      exact ⟨fun ⟨hgt, r, hr⟩ ↦ ⟨r, (strictMono_boundaryPos μ).lt_iff_lt.mp (hr ▸ hgt), hr⟩,
        fun ⟨r, hir, hr⟩ ↦ ⟨hr ▸ strictMono_boundaryPos μ hir, r, hr⟩⟩
    rw [hset, card_image_of_injective _ (strictMono_boundaryPos μ).injective, Fin.card_Ioi]
  have hzeros : {q ∈ Ioi (boundaryPos μ i) | boundaryWord μ q ≠ 1} =
      univ.filter fun q ↦ boundaryPos μ i < q ∧ boundaryWord μ q < 1 := by
    ext q
    simp only [mem_filter, mem_Ioi, mem_univ, true_and]
    exact and_congr_right fun _ ↦ by generalize boundaryWord μ q = x; revert x; decide
  rw [Fin.card_Ioi, hones, hzeros, val_boundaryPos] at hsplit
  omega

/-- The boundary word of a diagram in a `k × j` rectangle has as many inversions as the diagram has
cells. -/
@[simp]
theorem card_inversions_boundaryWord {k j : ℕ} (μ : Set.Iic (rect k j)) :
    #((univ : Finset (Fin (j + k))).inversions (boundaryWord μ)) = μ.val.card := by
  have hsum : #((univ : Finset (Fin (j + k))).inversions (boundaryWord μ)) =
      ∑ p : Fin (j + k), #{q : Fin (j + k) | p < q ∧ boundaryWord μ q < boundaryWord μ p} := by
    simpa only [card_eq_sum_ones, sum_filter] using
      sum_univ_inversions (boundaryWord μ) fun _ _ ↦ 1
  rw [hsum, ← sum_subset (subset_univ (univ.image (boundaryPos μ))) fun p _ hp ↦ ?_,
    sum_image (fun _ _ _ _ h ↦ (strictMono_boundaryPos μ).injective h)]
  · have hterm (i : Fin k) :
        #{q | boundaryPos μ i < q ∧ boundaryWord μ q < boundaryWord μ (boundaryPos μ i)} =
          μ.val.rowLen i.val := by
      have h1 : boundaryWord μ (boundaryPos μ i) = 1 :=
        (boundaryWord_eq_one_iff_mem_image μ _).mpr (mem_image_of_mem _ (mem_univ i))
      rw [h1]
      exact card_filter_lt_one_after_boundaryPos μ i
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range,
      ← card_eq_sum_range_rowLen μ.val (le_rect_iff.mp μ.property).left]
  · have h0 : boundaryWord μ p = 0 := by
      rw [boundaryWord_eq_finTwoOrderIso, ← image_boundaryPos, finTwoOrderIso_apply,
        ite_eq_right hp]
    simp [h0]

/-- The boundary-word equivalence between Young diagrams in a `k × j` rectangle and binary words of
length `j + k` containing `k` ones, obtained by composing `rectEquivFinset` with index reversal
and the subset-to-indicator isomorphism `Finset.finTwoOrderIso`. -/
noncomputable def boundaryWordEquiv (k j : ℕ) :
    Set.Iic (rect k j) ≃ {w : Fin (j + k) → Fin 2 // #{p | w p = 1} = k} :=
  (rectEquivFinset k j).trans <|
    ((Equiv.finsetCongr (revCast k j)).subtypeEquiv
        (q := fun s : Finset (Fin (j + k)) ↦ #s = k) fun _ ↦ by simp).trans <|
      finTwoOrderIso.toEquiv.subtypeEquiv fun s ↦ by
        simp only [OrderIso.coe_toEquiv, ← finTwoOrderIso_symm_apply,
          finTwoOrderIso.symm_apply_apply]

/-- The boundary-word equivalence sends a diagram to its boundary word. -/
@[simp]
theorem coe_boundaryWordEquiv_apply {k j : ℕ} (μ : Set.Iic (rect k j)) :
    (boundaryWordEquiv k j μ : Fin (j + k) → Fin 2) = boundaryWord μ := by
  simp only [boundaryWordEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    rectEquivFinset_apply, Equiv.finsetCongr_apply, OrderIso.coe_toEquiv]
  exact (boundaryWord_eq_finTwoOrderIso μ).symm

/-- The diagram associated to a binary word by `(boundaryWordEquiv k j).symm` has that boundary
word. -/
@[simp]
theorem boundaryWord_boundaryWordEquiv_symm {k j : ℕ}
    (w : {w : Fin (j + k) → Fin 2 // #{p | w p = 1} = k}) :
    boundaryWord ((boundaryWordEquiv k j).symm w) = w.val := by
  rw [← coe_boundaryWordEquiv_apply, Equiv.apply_symm_apply]

/-- Every binary word of length `j + k` with `k` ones is the boundary word of a unique diagram in
the `k × j` rectangle. -/
theorem bijective_boundaryWord (k j : ℕ) :
    Function.Bijective fun μ : Set.Iic (rect k j) ↦
      (⟨boundaryWord μ, card_boundaryWord_eq_one μ⟩ :
        {w : Fin (j + k) → Fin 2 // #{p | w p = 1} = k}) := by
  have h : (fun μ : Set.Iic (rect k j) ↦
      (⟨boundaryWord μ, card_boundaryWord_eq_one μ⟩ :
        {w : Fin (j + k) → Fin 2 // #{p | w p = 1} = k})) = boundaryWordEquiv k j :=
    funext fun μ ↦ Subtype.ext (coe_boundaryWordEquiv_apply μ).symm
  rw [h]
  exact (boundaryWordEquiv k j).bijective

end YoungDiagram
