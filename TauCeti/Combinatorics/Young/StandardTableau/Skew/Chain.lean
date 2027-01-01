/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Covers
public import TauCeti.Combinatorics.Young.StandardTableau.LatticeWord
public import TauCeti.Combinatorics.Young.StandardTableau.Order
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Basic

import TauCeti.Combinatorics.Young.PPartition
import TauCeti.Order.Grade

/-!
# Standard skew tableaux are saturated chains in Young's lattice

Let `T` be a standard tableau of skew shape `outer / inner` with `N` cells. The cells of `inner`
together with the cells labelled below `k` form a Young diagram,
`TauCeti.SkewStandardYoungTableau.initialDiagram T k`. As `k` runs from `0` to `N`, these diagrams
grow from `inner` to `outer` one cell at a time, so they form a saturated chain
`inner = κ₀ ⋖ κ₁ ⋖ ⋯ ⋖ κ_N = outer` in Young's lattice. Conversely, a saturated chain labels each
skew cell by the step at which it is added, and this gives a standard tableau. The two
constructions are inverse to each other (`TauCeti.SkewStandardYoungTableau.chainEquiv`).
Young's lattice is graded, so every saturated chain from `inner` to `outer` has exactly
`N = outer.card - inner.card` steps, and chains are given here as functions on `Fin (N + 1)`.

In particular the number `f^μ` of standard tableaux of shape `μ` is the number of saturated chains
from the empty diagram to `μ`.

## Main definitions

* `TauCeti.SkewStandardYoungTableau.initialDiagram`: the inner diagram together with the cells
  labelled below a cutoff.
* `TauCeti.SkewStandardYoungTableau.chainEquiv`: the equivalence between the standard tableaux of
  shape `outer / inner` and the saturated chains from `inner` to `outer`.

## Main results

* `TauCeti.SkewStandardYoungTableau.addCell_initialDiagram`: raising the cutoff from `k` to `k + 1`
  adds the cell labelled `k`; `TauCeti.SkewStandardYoungTableau.rowLen_initialDiagram_succ` states
  this for the row lengths.
* `TauCeti.SkewStandardYoungTableau.initialDiagram_botEquiv`: on straight shapes these are the
  initial diagrams of `TauCeti.StandardYoungTableau`.
* `TauCeti.SkewStandardYoungTableau.rowLen_initialDiagram_botEquiv_symm`: on straight shapes row
  `r` of the initial diagram at the cutoff `k` has as many cells as the letter `r` has occurrences
  among the first `k` letters of the row word.
* `YoungDiagram.natCard_saturatedChain`, `YoungDiagram.natCard_saturatedChain_bot`: the saturated
  chains are as many as the standard tableaux.

## References

* R. M. Adin and Y. Roichman, *Standard Young tableaux*, in *Handbook of Enumerative
  Combinatorics*, CRC Press (2015), arXiv:1408.4497, Section 2.5.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press (1999),
  Proposition 7.10.3(a) (straight shapes), and Appendix 1 (by S. Fomin), p. 423 (skew shapes).
* Axiom Math, *Stanley's Enumerative Combinatorics formalized in Lean 4*
  (https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0), by Colin Defant. The tableau of a
  chain, which labels a cell by the step adding it, follows
  `EnumerativeCombinatorics.ofChain_isStandard` in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/DiagramChain.lean`. The form of the type of
  saturated chains, and the straight case of the equivalence and of the count, follow `SatChain`,
  `satChainEquivLinExt` and `numSYT_eq_numSatChains` in
  `EnumerativeCombinatorics/YoungTableau/StandardTableauCount.lean`.
-/

public section

namespace TauCeti

namespace SkewStandardYoungTableau

variable {inner outer : YoungDiagram}

/-! ### The diagram of the labels below a cutoff -/

/-- The diagram consisting of the inner diagram and the cells labelled strictly below `k` in a
standard skew tableau. It is the split shape
`TauCeti.SkewSemistandardYoungTableau.splitShape` of the underlying semistandard tableau. -/
def initialDiagram (T : SkewStandardYoungTableau inner outer) (k : ℕ) : YoungDiagram :=
  T.toSemistandard.splitShape k

/-- The initial diagram at the cutoff `k` is the split shape at the letter `k` of the underlying
semistandard tableau. -/
theorem initialDiagram_def (T : SkewStandardYoungTableau inner outer) (k : ℕ) :
    T.initialDiagram k = T.toSemistandard.splitShape k :=
  (rfl)

/-- A skew cell lies in the initial diagram exactly when its label is below the cutoff. -/
@[simp]
theorem coe_mem_initialDiagram {T : SkewStandardYoungTableau inner outer} {k : ℕ}
    (c : ↥(outer.cells \ inner.cells)) : (c : ℕ × ℕ) ∈ T.initialDiagram k ↔ (T c : ℕ) < k := by
  rw [initialDiagram, SkewSemistandardYoungTableau.mem_splitShape_of_mem_sdiff c.property,
    toSemistandard_apply]

/-- The inner diagram is contained in every initial diagram. -/
theorem le_initialDiagram (T : SkewStandardYoungTableau inner outer) (k : ℕ) :
    inner ≤ T.initialDiagram k :=
  T.toSemistandard.le_splitShape k

/-- Every initial diagram is contained in the outer diagram. -/
theorem initialDiagram_le (T : SkewStandardYoungTableau inner outer) (k : ℕ) :
    T.initialDiagram k ≤ outer :=
  T.toSemistandard.splitShape_le k

/-- A cell lies in the initial diagram exactly when it lies in the inner diagram or is a skew cell
whose label is below the cutoff. -/
theorem mem_initialDiagram {T : SkewStandardYoungTableau inner outer} {k : ℕ} {c : ℕ × ℕ} :
    c ∈ T.initialDiagram k ↔
      c ∈ inner ∨ ∃ hc : c ∈ outer.cells \ inner.cells, (T ⟨c, hc⟩ : ℕ) < k := by
  refine ⟨fun h ↦ or_iff_not_imp_left.mpr fun hin ↦ ?_, ?_⟩
  · have hc : c ∈ outer.cells \ inner.cells := by simpa [hin] using T.initialDiagram_le k h
    exact ⟨hc, (coe_mem_initialDiagram ⟨c, hc⟩).mp h⟩
  · rintro (h | ⟨hc, h⟩)
    · exact T.le_initialDiagram k h
    · exact (coe_mem_initialDiagram ⟨c, hc⟩).mpr h

/-- The cells between two initial diagrams are the skew cells with label between the two cutoffs. -/
theorem mem_initialDiagram_sdiff_initialDiagram {T : SkewStandardYoungTableau inner outer}
    {k l : ℕ} {c : ℕ × ℕ} : c ∈ (T.initialDiagram l).cells \ (T.initialDiagram k).cells ↔
      ∃ hc : c ∈ outer.cells \ inner.cells, k ≤ T ⟨c, hc⟩ ∧ (T ⟨c, hc⟩ : ℕ) < l := by
  rw [initialDiagram, initialDiagram, SkewSemistandardYoungTableau.mem_splitShape_sdiff_splitShape,
    ← exists_prop]
  exact exists_congr fun hc => by rw [T.toSemistandard_apply ⟨c, hc⟩]

/-- The initial diagrams grow with the cutoff. -/
theorem monotone_initialDiagram (T : SkewStandardYoungTableau inner outer) :
    Monotone T.initialDiagram :=
  T.toSemistandard.monotone_splitShape

/-- At the cutoff `0` the initial diagram is the inner diagram. -/
@[simp]
theorem initialDiagram_zero (T : SkewStandardYoungTableau inner outer) :
    T.initialDiagram 0 = inner :=
  T.toSemistandard.splitShape_zero

/-- Once the cutoff exceeds every label, the initial diagram is the outer diagram. -/
@[simp]
theorem initialDiagram_eq_outer (T : SkewStandardYoungTableau inner outer) {k : ℕ}
    (hk : outer.card - inner.card ≤ k) : T.initialDiagram k = outer :=
  T.toSemistandard.splitShape_eq_outer fun c hc ↦ by
    rw [T.toSemistandard_apply ⟨c, hc⟩]
    exact (T ⟨c, hc⟩).isLt.trans_le hk

/-- The cell labelled `k` is addable to the initial diagram at the cutoff `k`. -/
theorem isAddable_initialDiagram (T : SkewStandardYoungTableau inner outer)
    (k : Fin (outer.card - inner.card)) :
    (T.initialDiagram k).IsAddable (T.labeling.symm k) := by
  refine (YoungDiagram.isAddable_def _ _).mpr ⟨by simp, fun d hd ↦ mem_initialDiagram.mpr ?_⟩
  refine or_iff_not_imp_left.mpr fun hin ↦ ?_
  have hout : (T.labeling.symm k : ℕ × ℕ) ∈ outer :=
    (Finset.mem_sdiff.mp (T.labeling.symm k).property).1
  have hdc : d ∈ outer.cells \ inner.cells := by simpa [hin] using outer.isLowerSet hd.le hout
  have hlt := T.strictMono (Subtype.coe_lt_coe.mp hd : ⟨d, hdc⟩ < T.labeling.symm k)
  exact ⟨hdc, by simpa using hlt⟩

/-- Raising the cutoff from `k` to `k + 1` adds the cell labelled `k`. -/
@[simp]
theorem addCell_initialDiagram (T : SkewStandardYoungTableau inner outer)
    (k : Fin (outer.card - inner.card)) :
    (T.initialDiagram k).addCell (T.labeling.symm k) = T.initialDiagram (k + 1) := by
  ext c
  simp only [YoungDiagram.mem_cells, (T.isAddable_initialDiagram k).mem_addCell_iff,
    mem_initialDiagram, Nat.lt_succ_iff_lt_or_eq, exists_or, or_assoc]
  refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
  · rintro rfl
    exact ⟨(T.labeling.symm k).property, by simp⟩
  · rintro ⟨hc, h⟩
    rw [← Fin.ext h, labeling_symm_apply_apply]

/-- The cell labelled `k` is a corner of the initial diagram at the cutoff `k + 1`. -/
theorem isCorner_initialDiagram_succ (T : SkewStandardYoungTableau inner outer)
    (k : Fin (outer.card - inner.card)) :
    (T.initialDiagram (k + 1)).IsCorner (T.labeling.symm k) :=
  T.addCell_initialDiagram k ▸ (T.isAddable_initialDiagram k).isCorner_addCell

/-- Lowering the cutoff from `k + 1` to `k` removes the cell labelled `k`. -/
@[simp]
theorem erase_initialDiagram_succ (T : SkewStandardYoungTableau inner outer)
    (k : Fin (outer.card - inner.card)) :
    (T.initialDiagram (k + 1)).erase (T.labeling.symm k) = T.initialDiagram k := by
  rw [← T.addCell_initialDiagram k, (T.isAddable_initialDiagram k).erase_addCell]

/-- Raising the cutoff from `k` to `k + 1` lengthens the row containing the label `k` by one and
leaves the other rows of the initial diagram unchanged. -/
theorem rowLen_initialDiagram_succ (T : SkewStandardYoungTableau inner outer)
    (k : Fin (outer.card - inner.card)) (r : ℕ) :
    (T.initialDiagram (k + 1)).rowLen r =
      (T.initialDiagram k).rowLen r + if r = (T.labeling.symm k).val.1 then 1 else 0 := by
  rw [← T.addCell_initialDiagram k, (T.isAddable_initialDiagram k).rowLen_addCell]
  grind

/-- When `k` is one of the labels, the initial diagram at the cutoff `k + 1` covers the one at the
cutoff `k` in Young's lattice. -/
theorem initialDiagram_covBy_succ (T : SkewStandardYoungTableau inner outer) {k : ℕ}
    (hk : k < outer.card - inner.card) : T.initialDiagram k ⋖ T.initialDiagram (k + 1) :=
  T.addCell_initialDiagram ⟨k, hk⟩ ▸ (T.isAddable_initialDiagram ⟨k, hk⟩).covBy_addCell

/-- For `k` at most the number of skew cells, the initial diagram at the cutoff `k` has `k` cells
more than the inner diagram. -/
@[simp]
theorem card_initialDiagram (T : SkewStandardYoungTableau inner outer) {k : ℕ}
    (hk : k ≤ outer.card - inner.card) : (T.initialDiagram k).card = inner.card + k := by
  simpa using grade_eq_add_of_forall_covBy (p := T.initialDiagram) (n := k)
    fun _ ht ↦ T.initialDiagram_covBy_succ (ht.trans_le hk)

-- Not `@[simp]`: `YoungDiagram.cells_bot` first rewrites the type of the cells on the left.
/-- On a straight shape, the cell labelled `0` is `(0, 0)`. -/
theorem coe_labeling_symm_mk_zero (T : SkewStandardYoungTableau ⊥ outer)
    (h : 0 < outer.card - (⊥ : YoungDiagram).card) :
    (T.labeling.symm ⟨0, h⟩ : ℕ × ℕ) = (0, 0) := by
  rw [← (botEquiv outer).symm_apply_apply T, coe_labeling_symm_botEquiv_symm]
  exact StandardYoungTableau.coe_toTableau_symm_mk_zero _ _

/-- On a nonempty straight shape, the cell `(0, 0)` is a corner of the initial diagram at the
cutoff `1`. -/
theorem isCorner_initialDiagram_one (T : SkewStandardYoungTableau ⊥ outer) (h : 0 < outer.card) :
    (T.initialDiagram 1).IsCorner (0, 0) := by
  have h₀ : 0 < outer.card - (⊥ : YoungDiagram).card := by simpa [YoungDiagram.card] using h
  rw [← T.coe_labeling_symm_mk_zero h₀]
  exact T.isCorner_initialDiagram_succ ⟨0, h₀⟩

/-- On a straight shape, the initial diagram at the cutoff `1` has no cell besides `(0, 0)`. -/
@[simp]
theorem erase_initialDiagram_one (T : SkewStandardYoungTableau ⊥ outer) :
    (T.initialDiagram 1).erase (0, 0) = ⊥ := by
  obtain h₀ | h₀ := Nat.eq_zero_or_pos (outer.card - (⊥ : YoungDiagram).card)
  · have h := T.initialDiagram_eq_outer (k := 0) h₀.le
    rw [T.initialDiagram_eq_outer (h₀.le.trans one_pos.le), ← h, T.initialDiagram_zero]
    exact le_bot_iff.mp (YoungDiagram.erase_le _ _)
  · rw [← T.coe_labeling_symm_mk_zero h₀]
    exact (T.erase_initialDiagram_succ ⟨0, h₀⟩).trans T.initialDiagram_zero

/-- On a straight shape, the initial diagrams are those of the corresponding
`TauCeti.StandardYoungTableau`. -/
@[simp]
theorem initialDiagram_botEquiv (T : SkewStandardYoungTableau ⊥ outer) (i : Fin outer.card) :
    (botEquiv outer T).initialDiagram i = T.initialDiagram i := by
  ext c
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    StandardYoungTableau.mem_initialDiagram_iff_exists_lt, mem_initialDiagram]
  simp only [Fin.lt_def, botEquiv_apply_val]
  simp

/-- The initial diagrams of a standard tableau are those of the corresponding skew tableau with
empty inner diagram. -/
@[simp]
theorem initialDiagram_botEquiv_symm (T : StandardYoungTableau outer) (i : Fin outer.card) :
    ((botEquiv outer).symm T).initialDiagram i = T.initialDiagram i := by
  rw [← initialDiagram_botEquiv, Equiv.apply_symm_apply]

/-- **The initial diagrams in terms of the row word.** For a standard tableau `T` of straight shape,
row `r` of the diagram of the cells labelled below `k` has as many cells as the letter `r` has
occurrences among the first `k` letters of the row word of `T`. -/
theorem rowLen_initialDiagram_botEquiv_symm (T : StandardYoungTableau outer) (k r : ℕ) :
    (((botEquiv outer).symm T).initialDiagram k).rowLen r = (T.rowWord.take k).count r := by
  have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  induction k with
  | zero => simp
  | succ k ih =>
    rcases lt_or_ge k outer.card with hk | hk
    · rw [rowLen_initialDiagram_succ _ ⟨k, by omega⟩, ih, List.take_add_one,
        List.getElem?_eq_getElem (by simpa using hk), coe_labeling_symm_botEquiv_symm,
        ← YoungTableau.rowIndex_def]
      simp [List.count_singleton, eq_comm (a := r)]
    · rw [initialDiagram_eq_outer _ (by omega),
        List.take_of_length_le (by rw [T.length_rowWord]; omega), T.count_rowWord]

/-! ### Saturated chains -/

/-- A standard skew tableau is determined by its initial diagrams. -/
theorem initialDiagram_injective :
    Function.Injective (initialDiagram (inner := inner) (outer := outer)) :=
  SkewSemistandardYoungTableau.splitShape_injective.comp toSemistandard_injective

/-- Every saturated chain from `inner` to `outer` consists of the initial diagrams of a standard
skew tableau. -/
private theorem exists_initialDiagram_eq {κ : Fin (outer.card - inner.card + 1) → YoungDiagram}
    (h₀ : κ 0 = inner) (h₁ : κ (Fin.last _) = outer) (hκ : ∀ i, κ (Fin.castSucc i) ⋖ κ i.succ) :
    ∃ T : SkewStandardYoungTableau inner outer, ∀ k : Fin (outer.card - inner.card + 1),
      T.initialDiagram (k : ℕ) = κ k := by
  have hmono : Monotone κ := Fin.monotone_iff_le_succ.mpr fun i ↦ (hκ i).le
  have hle : inner ≤ outer := h₀.symm.trans_le ((hmono (Fin.zero_le _)).trans_eq h₁)
  -- `a i` is the cell added in step `i`
  choose a ha hsucc using fun i ↦ YoungDiagram.covBy_iff.mp (hκ i)
  have hmem {i : Fin (outer.card - inner.card)} {k : Fin (outer.card - inner.card + 1)} :
      a i ∈ κ k ↔ (i : ℕ) < k := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra hik
      exact (ha i).notMem (hmono (Fin.le_def.mpr (not_lt.mp hik)) h)
    · exact hmono (Fin.le_def.mpr h : i.succ ≤ k) (hsucc i ▸ YoungDiagram.mem_addCell_self _ _)
  have hskew i : a i ∈ outer.cells \ inner.cells := by
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
    exact ⟨h₁ ▸ hmem.mpr i.isLt, h₀ ▸ hmem.not.mpr (Nat.not_lt_zero _)⟩
  have hbij : Function.Bijective fun i ↦ (⟨a i, hskew i⟩ : ↥(outer.cells \ inner.cells)) := by
    have hle_of_eq i j (hij : a i = a j) : i ≤ j :=
      Nat.lt_succ_iff.mp (hmem (k := j.succ).mp (hij ▸ hmem.mpr (by simp)))
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ ?_, ?_⟩
    · exact le_antisymm (hle_of_eq i j congr(($hij).val)) (hle_of_eq j i congr(($hij.symm).val))
    · rw [Fintype.card_fin, Fintype.card_coe, YoungDiagram.card_cells_sdiff hle]
  let e := Equiv.ofBijective _ hbij
  have he i : (e i : ℕ × ℕ) = a i := by simp [e]
  have he_mono : StrictMono e.symm := fun c d hcd ↦ by
    obtain ⟨i, rfl⟩ := e.surjective c
    obtain ⟨j, rfl⟩ := e.surjective d
    rw [e.symm_apply_apply, e.symm_apply_apply]
    rw [← Subtype.coe_lt_coe, he, he] at hcd
    exact hmem.mp ((ha j).mem_of_lt hcd)
  let T := (linearExtensionEquiv hle).symm ⟨e, he_mono⟩
  have hT i : (T.labeling.symm i : ℕ × ℕ) = a i := by simp [T, he]
  refine ⟨T, Fin.induction (T.initialDiagram_zero.trans h₀.symm) fun i ih ↦ ?_⟩
  rw [Fin.val_succ, ← T.addCell_initialDiagram i, hT, hsucc, ← ih, Fin.val_castSucc]

/-- **Standard skew tableaux are saturated chains in Young's lattice.** The standard tableaux of
shape `outer / inner` correspond to the chains `inner = κ₀ ⋖ κ₁ ⋖ ⋯ ⋖ κ_N = outer`, where
`N = outer.card - inner.card`: the diagram `κ_k` consists of `inner` and the cells labelled
below `k`. -/
noncomputable def chainEquiv (inner outer : YoungDiagram) :
    SkewStandardYoungTableau inner outer ≃
      {κ : Fin (outer.card - inner.card + 1) → YoungDiagram //
        κ 0 = inner ∧ κ (Fin.last _) = outer ∧
          ∀ i : Fin (outer.card - inner.card), κ i.castSucc ⋖ κ i.succ} :=
  Equiv.ofBijective
    (fun T ↦ ⟨fun k ↦ T.initialDiagram k, T.initialDiagram_zero, T.initialDiagram_eq_outer le_rfl,
      fun i ↦ T.initialDiagram_covBy_succ i.isLt⟩)
    ⟨fun T U h ↦ initialDiagram_injective <| funext fun k ↦ by
      rcases le_total k (outer.card - inner.card) with hk | hk
      · exact congrFun (congrArg Subtype.val h) ⟨k, Nat.lt_succ_of_le hk⟩
      · rw [T.initialDiagram_eq_outer hk, U.initialDiagram_eq_outer hk],
    fun ⟨_, h₀, h₁, hκ⟩ ↦ (exists_initialDiagram_eq h₀ h₁ hκ).imp fun _ hT ↦
      Subtype.ext (funext hT)⟩

/-- The `k`-th diagram of the chain of a standard skew tableau is its initial diagram at the
cutoff `k`. -/
@[simp]
theorem coe_chainEquiv_apply (T : SkewStandardYoungTableau inner outer)
    (k : Fin (outer.card - inner.card + 1)) :
    (chainEquiv inner outer T : _ → YoungDiagram) k = T.initialDiagram k :=
  (rfl)

/-- The initial diagrams of the tableau of a saturated chain are the diagrams of the chain. -/
@[simp]
theorem initialDiagram_chainEquiv_symm (κ) (k : Fin (outer.card - inner.card + 1)) :
    ((chainEquiv inner outer).symm κ).initialDiagram k = κ.val k := by
  rw [← coe_chainEquiv_apply, Equiv.apply_symm_apply]

/-- In the tableau of a saturated chain, the label of a skew cell is below `k` exactly when the cell
lies in the `k`-th diagram of the chain. -/
theorem chainEquiv_symm_apply_lt_iff (κ)
    (c : ↥(outer.cells \ inner.cells)) (k : Fin (outer.card - inner.card + 1)) :
    ((chainEquiv inner outer).symm κ c : ℕ) < k ↔ (c : ℕ × ℕ) ∈ κ.val k := by
  rw [← coe_mem_initialDiagram, initialDiagram_chainEquiv_symm]

end SkewStandardYoungTableau

end TauCeti

namespace YoungDiagram

open TauCeti

/-- The saturated chains from `inner` to `outer` in Young's lattice are as many as the standard
tableaux of shape `outer / inner`. -/
theorem natCard_saturatedChain (inner outer : YoungDiagram) :
    Nat.card {κ : Fin (outer.card - inner.card + 1) → YoungDiagram //
      κ 0 = inner ∧ κ (Fin.last _) = outer ∧
        ∀ i : Fin (outer.card - inner.card), κ i.castSucc ⋖ κ i.succ} =
      Fintype.card (SkewStandardYoungTableau inner outer) := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (SkewStandardYoungTableau.chainEquiv inner outer)]

/-- **The saturated chains from the empty diagram to `μ` in Young's lattice** are as many as the
standard tableaux of shape `μ`. -/
theorem natCard_saturatedChain_bot (μ : YoungDiagram) :
    Nat.card {κ : Fin (μ.card + 1) → YoungDiagram //
      κ 0 = ⊥ ∧ κ (Fin.last _) = μ ∧ ∀ i : Fin μ.card, κ i.castSucc ⋖ κ i.succ} =
      standardCount μ := by
  have h := natCard_saturatedChain ⊥ μ
  have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  rwa [Fintype.card_congr (SkewStandardYoungTableau.botEquiv μ), ← standardCount_def, hbot,
    Nat.sub_zero] at h

end YoungDiagram
