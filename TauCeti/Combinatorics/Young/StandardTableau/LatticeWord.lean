/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.RobinsonSchensted
public import TauCeti.Combinatorics.Young.StandardTableau.Order
public import TauCeti.Combinatorics.Young.StandardTableau.Corner.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Descent
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.Data.List.OfFn

/-!
# Standard tableaux and lattice recording words

The row word of a standard Young tableau records the row containing each label, in increasing
order of labels. It is a lattice word: every prefix contains at least as many entries in row `i`
as in row `i + 1`. Conversely, a lattice word with `μ.rowLen i` occurrences of each letter `i`
determines a unique standard tableau of shape `μ`. For `k < μ.card`, the number of letters `i`
among the first `k` letters is the length of row `i` in the diagram of the cells labelled below `k`
(`TauCeti.StandardYoungTableau.count_take_rowWord`).

This identifies the recording words of Robinson–Schensted insertion with standard recording
tableaux. The bijection uses the existing corner restriction and extension of standard tableaux:
the final letter specifies the corner occupied by the largest label. The labels of a tableau are the
positions of the letters of its row word (`TauCeti.StandardYoungTableau.idxOfNth_rowWord`), and its
descents are the ascents of the row word
(`TauCeti.StandardYoungTableau.mem_descents_iff_getElem_rowWord`).

Being a lattice word is decidable, so the standard tableaux of a concrete shape can be listed by
filtering the rearrangements of one word (`TauCeti.StandardYoungTableau.image_rowWord_univ`), and
sums over their descent sets computed
(`TauCeti.StandardYoungTableau.sum_descents_eq_sum_isLatticeWord`).

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 4.1.
* B. E. Sagan, *The Symmetric Group*, second edition, Springer GTM 203 (2001), Section 3.1.
-/

public section

namespace TauCeti.StandardYoungTableau

open List YoungTableau

variable {μ : YoungDiagram} {c : ℕ × ℕ}

/-- The rows containing the labels `0, …, μ.card - 1`, in that order. -/
def rowWord (T : StandardYoungTableau μ) : List ℕ :=
  List.ofFn (rowIndex T.toTableau)

/-- The row word lists the row index of each label. -/
theorem rowWord_def (T : StandardYoungTableau μ) :
    T.rowWord = List.ofFn (rowIndex T.toTableau) := (rfl)

/-- A row word has one letter per cell. -/
@[simp]
theorem length_rowWord (T : StandardYoungTableau μ) : T.rowWord.length = μ.card := by
  simp [rowWord]

/-- The letter at a label's position is the row containing that label. -/
@[simp]
theorem getElem_rowWord (T : StandardYoungTableau μ) (k : ℕ) (hk : k < T.rowWord.length) :
    T.rowWord[k] = rowIndex T.toTableau ⟨k, by simpa using hk⟩ := by
  simp [rowWord]

/-- **The descents of a tableau are the ascents of its row word**: `i` is a descent exactly when the
letter at the position `i + 1` is greater than the letter at the position `i`. -/
theorem mem_descents_iff_getElem_rowWord {T : StandardYoungTableau μ} {i : ℕ} :
    i ∈ T.descents ↔ ∃ h : i + 1 < T.rowWord.length, T.rowWord[i] < T.rowWord[i + 1] := by
  simp

/-- The label of the cell `(i, j)` is the position of the `j`-th letter `i` in the row word,
counting both positions and occurrences from `0`. -/
@[simp]
theorem idxOfNth_rowWord (T : StandardYoungTableau μ) (c : ↥μ.cells) :
    T.rowWord.idxOfNth c.val.1 c.val.2 = T c := by
  have hrow : rowIndex T.toTableau (T c) = c.val.1 := by
    rw [← toTableau_apply, rowIndex_apply]
  have hcol : colIndex T.toTableau (T c) = c.val.2 := by
    rw [← toTableau_apply, colIndex_apply]
  have hlt : (T c : ℕ) < T.rowWord.length := by simp
  have hcount : T.rowWord.countBefore c.val.1 (T c) = c.val.2 := by
    -- The labels below `T c` in the row of `c` are those in the columns before that of `c`.
    have hiff (x : Fin μ.card) : (x : ℕ) < T c ∧ rowIndex T.toTableau x = c.val.1 ↔
        colIndex T.toTableau x < c.val.2 ∧ rowIndex T.toTableau x = c.val.1 :=
      and_congr_left fun hx => by
        rw [← Fin.lt_def, T.lt_iff_colIndex_lt (hx.trans hrow.symm), hcol]
    rw [countBefore_eq_count_take, rowWord_def, count_take_ofFn]
    simp only [hiff]
    rw [card_filter_colIndex_lt_and_rowIndex_eq]
    exact min_eq_right (YoungDiagram.mem_iff_lt_rowLen.mp c.property).le
  have h := idxOfNth_countBefore_of_lt_length_of_beq (h := hlt) (x := c.val.1) (by simp [hrow])
  rwa [hcount] at h

/-- Standard tableaux are determined by their row words. -/
theorem rowWord_injective : Function.Injective (rowWord (μ := μ)) := by
  intro T U h
  exact rowIndex_injective μ (List.ofFn_injective h)

/-- Restoring a corner appends its row to the row word. -/
@[simp]
theorem rowWord_extend (hc : YoungDiagram.IsCorner μ c)
    (T : StandardYoungTableau (YoungDiagram.erase μ c)) :
    (extend hc T).rowWord = T.rowWord ++ [c.1] := by
  rw [rowWord_def, List.ofFn_congr hc.card_erase.symm, List.ofFn_succ']
  simp only [List.concat_eq_append]
  apply congrArg₂ (· ++ ·)
  · rw [rowWord_def]
    congr 1
    funext k
    rw [← toRowStandard_toTableau, toRowStandard_extend, RowStandardTableau.rowIndex_extend,
      toRowStandard_toTableau]
  · congr 1
    rw [← toRowStandard_toTableau, toRowStandard_extend, RowStandardTableau.rowIndex_extend_last]

/-- The number of occurrences of a row in the row word is its length. -/
@[simp]
theorem count_rowWord (T : StandardYoungTableau μ) (i : ℕ) : T.rowWord.count i = μ.rowLen i := by
  simpa only [rowWord_def, ← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map,
    ← Finset.filter_val, ← Finset.card_def, eq_comm] using
    card_filter_rowIndex_eq T.toTableau i

/-- For `k < μ.card`, the number of occurrences of a row among the first `k` letters of the row word
is its length in the diagram of the cells labelled below `k`. -/
@[simp]
theorem count_take_rowWord (T : StandardYoungTableau μ) (k : Fin μ.card) (i : ℕ) :
    (T.rowWord.take k).count i = (T.initialDiagram k).rowLen i := by
  rw [rowWord_def, List.count_take_ofFn, YoungDiagram.rowLen_eq_card]
  refine Finset.card_bij (fun j _ => (rowIndex T.toTableau j, colIndex T.toTableau j))
    (fun j hj => ?_) (fun _ _ _ _ h => rowIndex_colIndex_injective T.toTableau h) fun c hc => ?_
  · obtain ⟨-, hjk, hr⟩ := Finset.mem_filter.mp hj
    exact YoungDiagram.mem_row_iff.mpr ⟨mem_initialDiagram.mpr ⟨j, hjk, rfl⟩, hr⟩
  · obtain ⟨hc, hr⟩ := YoungDiagram.mem_row_iff.mp hc
    obtain ⟨j, hjk, rfl⟩ := mem_initialDiagram.mp hc
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, hr⟩, rfl⟩

/-- Every standard tableau has a lattice row word. -/
theorem isLatticeWord_rowWord (T : StandardYoungTableau μ) : T.rowWord.IsLatticeWord := by
  induction hn : μ.card using Nat.strong_induction_on generalizing μ with
  | ind n ih =>
    by_cases hμ : 0 < μ.card
    · let c := T.maxCell hμ
      have hc : YoungDiagram.IsCorner μ c := T.isCorner_maxCell hμ
      let U := restrict hc T (T.apply_maxCell hμ)
      have hU := ih (YoungDiagram.erase μ c).card (by have := hc.card_erase; omega) U rfl
      rw [← extend_restrict hc T (T.apply_maxCell hμ), rowWord_extend,
        isLatticeWord_append_singleton]
      refine ⟨hU, fun i hi => ?_⟩
      rw [count_rowWord, count_rowWord, hc.rowLen_erase,
        hc.rowLen_erase]
      have := hc.rowLen_eq_snd_add_one
      rw [hi] at this
      have hmono := μ.rowLen_anti i (i + 1) (by omega)
      simp only [hi, Nat.add_one_ne_self, ↓reduceIte]
      omega
    · have hzero : T.rowWord = [] := length_eq_zero_iff.mp (by rw [length_rowWord]; omega)
      simp [hzero]

/-- Lattice words with the prescribed row counts are exactly the row words of standard
tableaux of that shape. -/
theorem exists_rowWord_eq_iff (r : List ℕ) :
    (∃ T : StandardYoungTableau μ, T.rowWord = r) ↔
      r.IsLatticeWord ∧ ∀ i, r.count i = μ.rowLen i := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, rfl⟩
    exact ⟨T.isLatticeWord_rowWord, T.count_rowWord⟩
  · rintro ⟨hr, hshape⟩
    induction r using reverseRecOn generalizing μ with
    | nil =>
      let T := rowSuperstandard μ
      have hp : T.rowWord.Perm [] := List.perm_iff_count.mpr fun i => by
        rw [count_rowWord, ← hshape i]
      exact ⟨T, List.perm_nil.mp hp⟩
    | append_singleton r k ih =>
      have hr' := (isLatticeWord_append_singleton.mp hr).1
      have hk : μ.rowLen k = r.count k + 1 := by simpa using (hshape k).symm
      have hnext : μ.rowLen (k + 1) ≤ r.count k := by
        have := hr'.count_succ_le k
        have := hshape (k + 1)
        simp only [count_append, count_singleton, beq_iff_eq] at this
        split_ifs at this <;> omega
      have hc : YoungDiagram.IsCorner μ (k, r.count k) := by
        refine (YoungDiagram.isCorner_def _ _).mpr ⟨?_, ?_, ?_⟩
        · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        · simp only [YoungDiagram.mem_iff_lt_rowLen]
          omega
        · simp only [YoungDiagram.mem_iff_lt_rowLen]
          omega
      have hshape' (i : ℕ) : r.count i = (YoungDiagram.erase μ (k, r.count k)).rowLen i := by
        rw [hc.rowLen_erase]
        have := hshape i
        simp only [count_append, count_singleton, beq_iff_eq] at this
        split_ifs <;> split_ifs at this <;> omega
      obtain ⟨T, hT⟩ := ih hr' hshape'
      exact ⟨extend hc T, by rw [rowWord_extend, hT]⟩

/-- Standard tableaux of shape `μ` correspond to lattice words containing each row index
exactly as many times as that row has cells. -/
noncomputable def latticeWordEquiv (μ : YoungDiagram) :
    StandardYoungTableau μ ≃ {r : List ℕ // r.IsLatticeWord ∧ ∀ i, r.count i = μ.rowLen i} :=
  Equiv.ofBijective (fun T => ⟨T.rowWord, T.isLatticeWord_rowWord, T.count_rowWord⟩)
    ⟨fun _ _ h => rowWord_injective (congrArg Subtype.val h),
      fun r => (exists_rowWord_eq_iff r.val).mpr r.property |>.imp fun _ h => Subtype.ext h⟩

/-- The lattice-word correspondence sends a tableau to its row word. -/
@[simp]
theorem latticeWordEquiv_apply_val (T : StandardYoungTableau μ) :
    (latticeWordEquiv μ T).val = T.rowWord := (rfl)

/-- Decoding a lattice word recovers a tableau having exactly that row word. -/
@[simp]
theorem rowWord_latticeWordEquiv_symm (r : {r : List ℕ //
    r.IsLatticeWord ∧ ∀ i, r.count i = μ.rowLen i}) :
    ((latticeWordEquiv μ).symm r).rowWord = r.val :=
  congrArg Subtype.val ((latticeWordEquiv μ).apply_symm_apply r)

/-- **Listing the standard tableaux of a shape**: if the word `w` contains each row index of `μ` as
many times as that row has cells, then the row words of the standard tableaux of shape `μ` are the
rearrangements of `w` that are lattice words. -/
theorem image_rowWord_univ {w : List ℕ} (hw : ∀ i, w.count i = μ.rowLen i) :
    (Finset.univ : Finset (StandardYoungTableau μ)).image rowWord =
      {r ∈ w.permutations'.toFinset | r.IsLatticeWord} := by
  ext r
  simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_rowWord_eq_iff,
    Finset.mem_filter, mem_toFinset, mem_permutations', perm_iff_count, hw, and_comm]

/-- **Sums over the descent sets of the standard tableaux of a shape**: if the word `w` contains
each row index of `μ` as many times as that row has cells, then the sum of a function of the descent
set over the standard tableaux of shape `μ` is its sum over the rearrangements of `w` that are
lattice words, evaluated at the ascents of each of them. -/
theorem sum_descents_eq_sum_isLatticeWord {M : Type*} [AddCommMonoid M] {w : List ℕ}
    (hw : ∀ i, w.count i = μ.rowLen i) (f : Finset ℕ → M) :
    ∑ T : StandardYoungTableau μ, f T.descents =
      ∑ r ∈ w.permutations'.toFinset with r.IsLatticeWord,
        f {i ∈ Finset.range (r.length - 1) | r.getD i 0 < r.getD (i + 1) 0} := by
  rw [← image_rowWord_univ hw, Finset.sum_image rowWord_injective.injOn]
  refine Finset.sum_congr rfl fun T _ => congrArg f (Finset.ext fun i => ?_)
  rw [mem_descents_iff_getElem_rowWord, Finset.mem_filter, Finset.mem_range]
  by_cases h : i + 1 < T.rowWord.length
  · rw [getD_eq_getElem _ _ h, getD_eq_getElem _ _ (Nat.lt_of_succ_lt h)]
    exact ⟨fun ⟨_, hlt⟩ => ⟨by omega, hlt⟩, fun ⟨_, hlt⟩ => ⟨h, hlt⟩⟩
  · exact iff_of_false (fun hi => h hi.1) fun hi => h (by omega)

end TauCeti.StandardYoungTableau
