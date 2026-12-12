/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Combinatorics.Young.KnuthCorrespondence
public import TauCeti.Combinatorics.Young.RSK
public import TauCeti.Data.List.FindIdx

/-!
# The symmetry of the Robinson--Schensted correspondence

Schützenberger's symmetry theorem: the Robinson--Schensted correspondence of the inverse
permutation `σ⁻¹` is that of `σ` with the insertion and recording tableaux exchanged,
`Equiv.Perm.rsk_inv`.

The proof is Fomin's growth-diagram argument. For a word `w` of distinct letters, consider the
insertion tableaux `G(i, k)` of the subwords formed by those of the first `i` letters whose value
is below `k`. Passing from `G(i, k)` to `G(i + 1, k)` adds at most one cell, in the row where the
`i`-th letter is inserted; passing from `G(i, k)` to `G(i, k + 1)` adds at most one cell, the cell
of the letter `k`. Label each edge of the `(i, k)` grid by the row of the added cell, if any.
The comparison `TauCeti.rowInsert_appendToRow` of inserting a letter into a tableau with and
without a strictly larger letter at the end of one of its rows shows that the labels of the top
and right edges of each unit square are given by Fomin's local rule from the labels of its bottom
and left edges, and this rule is symmetric under exchanging the two. Exchanging positions and
values transposes the grid, so the recording word of `σ⁻¹`, read off the top edge of the
transposed grid, lists the rows of the labels of the insertion tableau of `σ`, read off the right
edge of the original grid.

The symmetry extends to the Robinson--Schensted--Knuth correspondence of two-line arrays:
transposing a two-line array exchanges its insertion and recording tableaux
(`TauCeti.robinsonSchenstedKnuth_eq_swap_of_perm`), which for the matrices of natural numbers
that two-line arrays encode reads `RSK(Aᵀ) = (Q(A), P(A))`. The proof standardizes. Sorting the
bottom letters of a two-line array stably by a permutation `τ` writes it as the image of the
two-line array `(k, τ⁻¹ k)` of `τ⁻¹` under relabelling maps, monotone on the bottom letters, and
writes its transpose as the image of the two-line array of `τ`. Insertion commutes with such
relabellings when equal bottom letters arrive in increasing order
(`TauCeti.robinsonSchenstedKnuth_map`), and for the two-line arrays of `τ` and `τ⁻¹` the symmetry
is the one for permutations. In particular, a two-line array is symmetric exactly when its two
tableaux are equal, and symmetric two-line arrays correspond to single tableaux.

## Main results

* `Equiv.Perm.findIdx?_robinsonSchensted_ofFn_eq_some`: the label `k` lies in row `r` of the
  insertion tableau of `σ`, where `r` is the `k`-th letter of the recording word of `σ⁻¹`.
* `Equiv.Perm.rowWord_snd_fst_rsk_apply`: the row word of the insertion tableau of `σ` is the
  recording word of `σ⁻¹`.
* `Equiv.Perm.rsk_inv`: `rsk n σ⁻¹` exchanges the two tableaux of `rsk n σ`.
* `TauCeti.robinsonSchenstedKnuth_eq_swap_of_perm`: the transpose of a two-line array has the
  recording and insertion tableaux of the array as its insertion and recording tableaux.
* `TauCeti.robinsonSchenstedKnuth_fst_eq_snd_iff`: a two-line array is symmetric exactly when its
  insertion and recording tableaux are equal.
* `TauCeti.robinsonSchenstedKnuthSymmetricEquiv`: symmetric two-line arrays correspond to
  tableaux.

## References

* M.-P. Schützenberger, *Quelques remarques sur une construction de Schensted*, Math. Scand. 12
  (1963), 117--128.
* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* S. Fomin, *Schensted algorithms for dual graded graphs*, J. Algebraic Combin. 4 (1995), 5--45.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Sections 7.11 and 7.13.
-/

public section

namespace TauCeti

open List

/-! ### The growth diagram of a word of distinct letters -/

section GrowthDiagram

variable {n : ℕ}

/-- The insertion tableau of the letters with value below `k` among the first `i` letters of
`w`. -/
private def growth (w : List (Fin n)) (i k : ℕ) : List (List (Fin n)) :=
  (robinsonSchensted ((w.take i).filter fun x : Fin n => (x : ℕ) < k)).1

/-- The horizontal edge label of the growth diagram: the row of the cell that the `i`-th letter
adds to `growth w i k`, if that letter has value below `k`. -/
private def hLabel (w : List (Fin n)) (i k : ℕ) : Option ℕ :=
  (w[i]?.filter fun x : Fin n => (x : ℕ) < k).map fun x => rowInsertIndex x (growth w i k)

/-- The vertical edge label of the growth diagram: the row of `growth w i (k + 1)` containing
the letter `k`, if any. -/
private def vLabel (w : List (Fin n)) (i : ℕ) (k : Fin n) : Option ℕ :=
  (growth w i (k + 1)).findIdx? fun row => k ∈ row

/-- Fomin's local rule, sending the bottom and left edge labels of a unit square of the growth
diagram to its top and right edge labels. The flag records whether the square carries a point
of the permutation. -/
private def growthRule (b : Bool) (bot left : Option ℕ) : Option ℕ × Option ℕ :=
  if b then (some 0, some 0) else
    match bot, left with
    | some r, some s => if r = s then (some (r + 1), some (r + 1)) else (some r, some s)
    | bot, left => (bot, left)

private theorem growthRule_swap (b : Bool) (bot left : Option ℕ) :
    growthRule b left bot = (growthRule b bot left).swap := by
  unfold growthRule
  cases b
  · rcases bot with _ | r <;> rcases left with _ | s <;> simp [eq_comm]
    split_ifs <;> simp_all
  · simp

private theorem mem_flatten_growth_iff {w : List (Fin n)} {i k : ℕ} {x : Fin n} :
    x ∈ (growth w i k).flatten ↔ x ∈ w.take i ∧ (x : ℕ) < k := by
  rw [growth, (flatten_robinsonSchensted_fst_perm _).mem_iff, mem_filter, decide_eq_true_iff]

private theorem growth_zero_left (w : List (Fin n)) (k : ℕ) : growth w 0 k = [] := by
  simp [growth]

/-- At the full threshold `n`, the growth diagram is the insertion tableau of a prefix. -/
private theorem growth_n (w : List (Fin n)) (i : ℕ) :
    growth w i n = (robinsonSchensted (w.take i)).1 := by
  rw [growth, filter_eq_self.mpr fun x _ => by simp]

/-- Adding the `i`-th letter inserts it, if its value is below the threshold. -/
private theorem growth_succ_left (w : List (Fin n)) {i : ℕ} (hi : i < w.length) (k : ℕ) :
    growth w (i + 1) k =
      if (w[i] : ℕ) < k then rowInsert w[i] (growth w i k) else growth w i k := by
  have htake : w.take (i + 1) = w.take i ++ [w[i]] := by simp
  rw [growth, growth, htake, filter_append]
  split_ifs with h <;> simp [h]

/-- Adding a letter past the end of the word changes nothing. -/
private theorem growth_succ_left_of_le (w : List (Fin n)) {i : ℕ} (hi : w.length ≤ i) (k : ℕ) :
    growth w (i + 1) k = growth w i k := by
  rw [growth, growth, take_of_length_le (by omega), take_of_length_le hi]

private theorem forall_mem_flatten_growth_lt (w : List (Fin n)) (i : ℕ) (k : Fin n) :
    ∀ z ∈ (growth w i k).flatten, z < k := fun _ hz =>
  Fin.lt_def.mpr (mem_flatten_growth_iff.mp hz).2

private theorem forall_mem_headD_growth_le (w : List (Fin n)) (i : ℕ) (k : Fin n) :
    ∀ z ∈ (growth w i k).headD [], z ≤ k := fun z hz =>
  (forall_mem_flatten_growth_lt w i k z (by cases h : growth w i k <;> simp_all)).le

/-- Raising the threshold from `k` to `k + 1` adds the letter `k` at the end of some row, when
the letter `k` occurs. -/
private theorem growth_succ (w : List (Fin n)) (hw : w.Nodup) (i : ℕ) (k : Fin n) :
    (k ∉ w.take i → growth w i (k + 1) = growth w i k) ∧
      (k ∈ w.take i → ∃ s ≤ (growth w i k).length,
        growth w i (k + 1) = appendToRow k s (growth w i k)) := by
  induction i with
  | zero => simp [growth_zero_left]
  | succ i ih =>
    by_cases hi : i < w.length
    · have htake : w.take (i + 1) = w.take i ++ [w[i]] := by simp
      have hnot : w[i] ∉ w.take i := fun h =>
        disjoint_take_drop hw le_rfl h (mem_drop_iff_getElem.mpr ⟨0, by simpa, by simp⟩)
      have hA := forall_mem_flatten_growth_lt w i k
      rw [growth_succ_left w hi, growth_succ_left w hi, htake]
      simp only [mem_append, mem_singleton]
      rcases lt_trichotomy (w[i] : ℕ) k with hlt | heq | hgt
      · have hne : k ≠ w[i] := fun h => by simp [h] at hlt
        simp only [hlt, show (w[i] : ℕ) < k + 1 by omega, ↓reduceIte, hne, or_false]
        refine ⟨fun hk => by rw [ih.1 hk], fun hk => ?_⟩
        obtain ⟨s, hs, heq⟩ := ih.2 hk
        refine ⟨if rowInsertIndex w[i] (growth w i k) = s then s + 1 else s, ?_, ?_⟩
        · exact le_length_rowInsert _ hs
        · rw [heq]
          exact rowInsert_appendToRow (Fin.lt_def.mpr hlt) hA
      · have hk : w[i] = k := Fin.ext heq
        simp only [heq, lt_irrefl, show (k : ℕ) < k + 1 by omega, ↓reduceIte]
        rw [hk] at hnot ⊢
        simp only [or_true, not_true_eq_false, IsEmpty.forall_iff, forall_const, true_and]
        refine ⟨0, Nat.zero_le _, ?_⟩
        rw [ih.1 hnot]
        exact rowInsert_of_forall_le (forall_mem_headD_growth_le w i k)
      · have hne : k ≠ w[i] := fun h => by simp [h] at hgt
        simp only [show ¬ (w[i] : ℕ) < k by omega, show ¬ (w[i] : ℕ) < k + 1 by omega,
          ↓reduceIte, hne, or_false]
        exact ih
    · have htake : w.take (i + 1) = w.take i := by
        rw [take_of_length_le (by omega), take_of_length_le (by omega)]
      rw [growth_succ_left_of_le w (by omega), growth_succ_left_of_le w (by omega), htake]
      exact ih

private theorem hLabel_eq (w : List (Fin n)) {i : ℕ} (hi : i < w.length) (k : ℕ) :
    hLabel w i k = if (w[i] : ℕ) < k then some (rowInsertIndex w[i] (growth w i k)) else none := by
  unfold hLabel
  rw [getElem?_eq_getElem hi]
  by_cases h : (w[i] : ℕ) < k <;> simp [Option.filter, h]

private theorem hLabel_zero (w : List (Fin n)) (i : ℕ) : hLabel w i 0 = none := by
  unfold hLabel
  cases w[i]? <;> simp [Option.filter]

private theorem vLabel_zero (w : List (Fin n)) (k : Fin n) : vLabel w 0 k = none := by
  simp [vLabel, growth_zero_left]

private theorem vLabel_eq_none {w : List (Fin n)} {i : ℕ} {k : Fin n} (hk : k ∉ w.take i) :
    vLabel w i k = none := by
  rw [vLabel, findIdx?_eq_none_iff]
  intro row hrow
  simpa using fun hkrow => hk (mem_flatten_growth_iff.mp (mem_flatten_of_mem hrow hkrow)).1

private theorem vLabel_eq_some {w : List (Fin n)} {i s : ℕ} {k : Fin n}
    (hs : s ≤ (growth w i k).length) (h : growth w i (k + 1) = appendToRow k s (growth w i k)) :
    vLabel w i k = some s := by
  rw [vLabel, h]
  refine findIdx?_mem_appendToRow_self (fun row hrow hk => ?_) hs
  exact lt_irrefl k (forall_mem_flatten_growth_lt w i k k (mem_flatten_of_mem hrow hk))

/-- The top edge of the growth diagram is the recording word. -/
private theorem hLabel_n (w : List (Fin n)) {i : ℕ} (hi : i < w.length) :
    hLabel w i n = some ((robinsonSchensted w).2[i]'(by simpa using hi)) := by
  simp only [hLabel_eq w hi, w[i].isLt, ↓reduceIte, growth_n, getElem_robinsonSchensted_snd]

/-- Raising the threshold past `k` does not move the letter `k`. -/
private theorem findIdx?_growth_eq_vLabel (w : List (Fin n)) (hw : w.Nodup) (i : ℕ) (k : Fin n)
    (d : ℕ) (hd : k + 1 + d ≤ n) :
    (growth w i (k + 1 + d)).findIdx? (fun row => k ∈ row) = vLabel w i k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hm : k + 1 + d < n := by omega
    have hne : k ≠ (⟨k + 1 + d, hm⟩ : Fin n) := fun h => by
      have := congrArg Fin.val h
      simp only at this
      omega
    obtain ⟨h₁, h₂⟩ := growth_succ w hw i ⟨k + 1 + d, hm⟩
    rw [← ih (by omega), ← add_assoc]
    by_cases hmem : (⟨k + 1 + d, hm⟩ : Fin n) ∈ w.take i
    · obtain ⟨s, -, hs⟩ := h₂ hmem
      exact hs ▸ findIdx?_mem_appendToRow_of_ne hne _ _
    · exact congrArg _ (h₁ hmem)

/-- The right edge of the growth diagram lists the rows of the insertion tableau containing each
letter. -/
private theorem vLabel_length (w : List (Fin n)) (hw : w.Nodup) (k : Fin n) :
    vLabel w w.length k = (robinsonSchensted w).1.findIdx? (fun row => k ∈ row) := by
  rw [← findIdx?_growth_eq_vLabel w hw w.length k (n - (k + 1)) (by omega),
    show (k : ℕ) + 1 + (n - (k + 1)) = n by omega, growth_n, take_length]

/-- **Fomin's local rule** holds in the growth diagram of a word of distinct letters. -/
private theorem growthRule_hLabel_vLabel (w : List (Fin n)) (hw : w.Nodup) {i : ℕ}
    (hi : i < w.length) (k : Fin n) :
    (hLabel w i (k + 1), vLabel w (i + 1) k) =
      growthRule (w[i] = k) (hLabel w i k) (vLabel w i k) := by
  have hnot : w[i] ∉ w.take i := fun h =>
    disjoint_take_drop hw le_rfl h (mem_drop_iff_getElem.mpr ⟨0, by simpa, by simp⟩)
  have hA := forall_mem_flatten_growth_lt w i k
  have htake : w.take (i + 1) = w.take i ++ [w[i]] := by simp
  obtain ⟨G₁, G₂⟩ := growth_succ w hw i k
  rw [hLabel_eq w hi, hLabel_eq w hi]
  rcases lt_trichotomy (w[i] : ℕ) k with hlt | heq | hgt
  · have hne : w[i] ≠ k := fun h => by simp [h] at hlt
    have hk' : k ∈ w.take (i + 1) ↔ k ∈ w.take i := by
      rw [htake, mem_append, mem_singleton]
      exact or_iff_left (Ne.symm hne)
    have hlt' : (w[i] : ℕ) < k + 1 := by omega
    simp only [hlt, hlt', ↓reduceIte]
    rw [decide_eq_false hne]
    by_cases hk : k ∈ w.take i
    · obtain ⟨s, hs, hB⟩ := G₂ hk
      have hB' : growth w (i + 1) (k + 1) =
          appendToRow k (if rowInsertIndex w[i] (growth w i k) = s then s + 1 else s)
            (growth w (i + 1) k) := by
        simp only [growth_succ_left w hi, hlt, hlt', ↓reduceIte, hB]
        exact rowInsert_appendToRow (Fin.lt_def.mpr hlt) hA
      rw [vLabel_eq_some hs hB, vLabel_eq_some (by
          simp only [growth_succ_left w hi, hlt, ↓reduceIte]
          exact le_length_rowInsert _ hs) hB', hB,
        rowInsertIndex_appendToRow (Fin.lt_def.mpr hlt) hA hs]
      simp only [growthRule, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp_all
    · rw [vLabel_eq_none hk, vLabel_eq_none (by rwa [hk']), G₁ hk]
      simp [growthRule]
  · have hk : w[i] = k := Fin.ext heq
    rw [hk] at hnot
    have hB' : growth w (i + 1) (k + 1) = appendToRow k 0 (growth w (i + 1) k) := by
      simp only [growth_succ_left w hi, hk, lt_irrefl, show (k : ℕ) < k + 1 by omega,
        ↓reduceIte, G₁ hnot]
      exact rowInsert_of_forall_le (forall_mem_headD_growth_le w i k)
    rw [vLabel_eq_some (Nat.zero_le _) hB', vLabel_eq_none hnot, G₁ hnot, hk,
      rowInsertIndex_of_forall_le (forall_mem_headD_growth_le w i k)]
    simp [growthRule]
  · have hne : w[i] ≠ k := fun h => by simp [h] at hgt
    have hB' : growth w (i + 1) (k + 1) = growth w i (k + 1) := by
      simp only [growth_succ_left w hi, show ¬ (w[i] : ℕ) < k + 1 by omega, ↓reduceIte]
    simp only [show ¬ (w[i] : ℕ) < k by omega, show ¬ (w[i] : ℕ) < k + 1 by omega, ↓reduceIte,
      hne, decide_false, vLabel, hB']
    simp [growthRule]

/-- One column of the transposed growth diagram: if the horizontal labels at threshold `k` of
`w` are the vertical labels at position `k` of `w'`, then so are the vertical labels of `w` at
value `k` and the horizontal labels of `w'` at position `k`. -/
private theorem vLabel_eq_hLabel_of_forall {w w' : List (Fin n)} (hw : w.Nodup)
    (hw' : w'.Nodup) (hl : w.length = n) (hl' : w'.length = n)
    (hww' : ∀ i k : Fin n, w[(i : ℕ)]'(by omega) = k ↔ w'[(k : ℕ)]'(by omega) = i) (k : Fin n)
    (H : ∀ i : Fin n, hLabel w i k = vLabel w' k i) (i : ℕ) (hi : i ≤ n) :
    vLabel w i k = hLabel w' k i := by
  induction i with
  | zero => rw [vLabel_zero, hLabel_zero]
  | succ i ih =>
    have hi' : i < n := by omega
    have he : decide (w[i]'(by omega) = k) = decide (w'[(k : ℕ)]'(by omega) = ⟨i, hi'⟩) :=
      decide_eq_decide.mpr (hww' ⟨i, hi'⟩ k)
    calc vLabel w (i + 1) k
        = (growthRule (w[i]'(by omega) = k) (hLabel w i k) (vLabel w i k)).2 :=
          congrArg Prod.snd (growthRule_hLabel_vLabel w hw (by omega) k)
      _ = (growthRule (w[i]'(by omega) = k) (hLabel w' k i) (vLabel w' k ⟨i, hi'⟩)).1 := by
          rw [H ⟨i, hi'⟩, ih (by omega), growthRule_swap, Prod.snd_swap]
      _ = hLabel w' k (i + 1) := by
          rw [he]
          exact (congrArg Prod.fst (growthRule_hLabel_vLabel w' hw' (by omega) ⟨i, hi'⟩)).symm

/-- **Transposing the growth diagram.** If exchanging positions and values takes `w` to `w'`,
the horizontal labels of the growth diagram of `w` are the vertical labels of that of `w'`. -/
private theorem hLabel_eq_vLabel_of_forall {w w' : List (Fin n)} (hw : w.Nodup)
    (hw' : w'.Nodup) (hl : w.length = n) (hl' : w'.length = n)
    (hww' : ∀ i k : Fin n, w[(i : ℕ)]'(by omega) = k ↔ w'[(k : ℕ)]'(by omega) = i) (k : ℕ)
    (hk : k ≤ n) (i : Fin n) : hLabel w i k = vLabel w' k i := by
  induction k generalizing i with
  | zero => rw [hLabel_zero, vLabel_zero]
  | succ k ih =>
    have hk' : k < n := by omega
    have H := ih (by omega)
    have he : decide (w[(i : ℕ)]'(by omega) = ⟨k, hk'⟩) =
        decide (w'[k]'(by omega) = i) :=
      decide_eq_decide.mpr (hww' i ⟨k, hk'⟩)
    calc hLabel w i (k + 1)
        = (growthRule (w[(i : ℕ)]'(by omega) = ⟨k, hk'⟩) (hLabel w i k)
            (vLabel w i ⟨k, hk'⟩)).1 :=
          congrArg Prod.fst (growthRule_hLabel_vLabel w hw (by omega) ⟨k, hk'⟩)
      _ = (growthRule (w[(i : ℕ)]'(by omega) = ⟨k, hk'⟩) (hLabel w' k i) (vLabel w' k i)).2 := by
          rw [H i, vLabel_eq_hLabel_of_forall hw hw' hl hl' hww' ⟨k, hk'⟩ H i (by omega),
            growthRule_swap, Prod.fst_swap]
      _ = vLabel w' (k + 1) i := by
          rw [he]
          exact (congrArg Prod.snd (growthRule_hLabel_vLabel w' hw' (by omega) i)).symm

end GrowthDiagram

end TauCeti

namespace Equiv.Perm

open List TauCeti

variable {n : ℕ}

/-- **The symmetry of the Robinson--Schensted correspondence**, at the level of words: the label
`k` lies in the row of the insertion tableau of `σ` given by the `k`-th letter of the recording
word of `σ⁻¹`. -/
theorem findIdx?_robinsonSchensted_ofFn_eq_some (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (robinsonSchensted (ofFn σ)).1.findIdx? (fun row => k ∈ row) =
      some ((robinsonSchensted (ofFn ⇑σ⁻¹)).2[(k : ℕ)]'(by simp)) := by
  have hw : (ofFn σ).Nodup := nodup_ofFn.mpr σ.injective
  have hw' : (ofFn ⇑σ⁻¹).Nodup := nodup_ofFn.mpr σ⁻¹.injective
  have hww' (i k : Fin n) :
      (ofFn σ)[(i : ℕ)]'(by simp) = k ↔ (ofFn ⇑σ⁻¹)[(k : ℕ)]'(by simp) = i := by
    simp only [List.getElem_ofFn, Equiv.Perm.inv_eq_iff_eq]
    exact eq_comm
  rw [← vLabel_length _ hw, length_ofFn,
    vLabel_eq_hLabel_of_forall hw hw' length_ofFn length_ofFn hww' k
      (fun i => hLabel_eq_vLabel_of_forall hw hw' length_ofFn length_ofFn hww' k k.isLt.le i)
      n le_rfl,
    hLabel_n _ (by simp)]

/-- The insertion tableau of `σ` has the recording word of `σ⁻¹` as its row word. -/
theorem rowWord_snd_fst_rsk_apply (σ : Equiv.Perm (Fin n)) :
    (rsk n σ).2.1.rowWord = (robinsonSchensted (ofFn ⇑σ⁻¹)).2 := by
  have hcard : (YoungDiagram.ofPartition (rsk n σ).1).card = n :=
    YoungDiagram.card_ofPartition _
  refine ext_getElem (by simp [hcard]) fun k hk hk' => ?_
  have hkn : k < n := by simpa using hk'
  apply Option.some.inj
  rw [StandardYoungTableau.getElem_rowWord, ← StandardYoungTableau.findIdx?_mem_toRows,
    ← findIdx?_mem_map_map Fin.val_injective,
    map_val_toRows_rsk_apply σ]
  have := findIdx?_robinsonSchensted_ofFn_eq_some σ ⟨k, hkn⟩
  rw [← findIdx?_mem_map_map Fin.val_injective] at this
  exact this

/-- **Schützenberger's symmetry theorem.** The Robinson--Schensted correspondence of the
inverse permutation exchanges the insertion and recording tableaux. -/
theorem rsk_inv (σ : Equiv.Perm (Fin n)) :
    rsk n σ⁻¹ = ⟨(rsk n σ).1, (rsk n σ).2.2, (rsk n σ).2.1⟩ := by
  have h₁ : (rsk n σ).2.1.rowWord = (rsk n σ⁻¹).2.2.rowWord := by
    rw [rowWord_snd_fst_rsk_apply, rowWord_rsk_apply]
  have h₂ : (rsk n σ⁻¹).2.1.rowWord = (rsk n σ).2.2.rowWord := by
    rw [rowWord_snd_fst_rsk_apply, inv_inv, rowWord_rsk_apply]
  generalize rsk n σ⁻¹ = x at h₁ h₂ ⊢
  generalize rsk n σ = y at h₁ h₂ ⊢
  obtain ⟨μ, P, Q⟩ := x
  obtain ⟨ν, R, S⟩ := y
  dsimp only at h₁ h₂ ⊢
  obtain rfl : μ = ν := by
    apply YoungDiagram.ofPartition_injective
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_rowLen, ← StandardYoungTableau.count_rowWord Q,
      ← StandardYoungTableau.count_rowWord R, h₁]
  rw [StandardYoungTableau.rowWord_injective h₁, StandardYoungTableau.rowWord_injective h₂]

end Equiv.Perm

namespace TauCeti

open List

/-! ### The symmetry of the Robinson--Schensted--Knuth correspondence -/

section TwoLineArray

/-- The bottom word of the two-line array `(k, g k)` is the word of `g`. -/
private theorem map_snd_ofFn {γ : Type*} {n : ℕ} (g : Fin n → γ) :
    (ofFn fun k => (k, g k)).map Prod.snd = ofFn g := by
  simp [map_ofFn, Function.comp_def]

/-- The recording tableau of the two-line array `(k, σ k)` of a permutation `σ` is the insertion
tableau of `σ⁻¹`: both are tableaux without repeated entries, and by
`Equiv.Perm.findIdx?_robinsonSchensted_ofFn_eq_some` each label `k` lies in the same row of
both. -/
private theorem robinsonSchenstedKnuth_ofFn_snd {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (robinsonSchenstedKnuth (ofFn fun k => (k, σ k))).2 = (robinsonSchensted (ofFn ⇑σ⁻¹)).1 := by
  have htop : ((ofFn fun k => (k, σ k)).map Prod.fst).Nodup := by
    rw [map_ofFn]
    exact nodup_ofFn.mpr fun _ _ h => h
  have hsorted : ((ofFn fun k => (k, σ k)).map toLex).SortedLE := by
    rw [map_ofFn, sortedLE_ofFn_iff]
    exact StrictMono.monotone fun i j hij => Prod.Lex.toLex_lt_toLex.mpr (.inl hij)
  have hQ : (robinsonSchenstedKnuth (ofFn fun k => (k, σ k))).2.flatten.Nodup :=
    (flatten_robinsonSchenstedKnuth_snd_perm _).nodup_iff.mpr htop
  have hP : (robinsonSchensted (ofFn ⇑σ⁻¹)).1.flatten.Nodup :=
    (flatten_robinsonSchensted_fst_perm _).nodup_iff.mpr (nodup_ofFn.mpr σ⁻¹.injective)
  refine (isTableauRows_robinsonSchenstedKnuth_snd hsorted).eq_of_forall_mem_getD_iff
    (isTableauRows_robinsonSchensted_fst _) hQ hP fun i k => ?_
  have hrow := findIdx?_robinsonSchenstedKnuth_snd htop (k := k) (by simp)
  simp only [List.getElem_ofFn, map_snd_ofFn] at hrow
  rw [mem_getD_iff_findIdx?_eq_some hQ, mem_getD_iff_findIdx?_eq_some hP, hrow,
    Equiv.Perm.findIdx?_robinsonSchensted_ofFn_eq_some]
  simp only [inv_inv]
  rw [getElem?_eq_getElem]

/-- **Schützenberger's symmetry for two-line arrays of permutations**: the two-line array of `σ⁻¹`
has the insertion and recording tableaux of the two-line array of `σ`, exchanged. -/
private theorem robinsonSchenstedKnuth_ofFn_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    robinsonSchenstedKnuth (ofFn fun k => (k, σ⁻¹ k)) =
      (robinsonSchenstedKnuth (ofFn fun k => (k, σ k))).swap := by
  refine Prod.ext ?_ ?_
  · rw [robinsonSchenstedKnuth_fst, Prod.fst_swap, robinsonSchenstedKnuth_ofFn_snd, map_snd_ofFn]
  · rw [robinsonSchenstedKnuth_ofFn_snd, inv_inv, Prod.snd_swap, robinsonSchenstedKnuth_fst,
      map_snd_ofFn]

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-! The standardization of a two-line array `(u k, v k)`, sorted lexicographically: `τ` sorts the
bottom letters `v` stably, so that the array is the image of the two-line array of `τ⁻¹` under
`u` on top and the monotone `v ∘ τ` at the bottom, and its transpose is the image of the two-line
array of `τ` under `v ∘ τ` on top and `u` at the bottom. -/

section Standardization

variable {n : ℕ} {u : Fin n → α} {v : Fin n → β}

/-- The letters of `τ⁻¹` with equal values under `v ∘ τ` occur in increasing order. -/
private theorem pairwise_ofFn_inv_sort (v : Fin n → β) :
    (ofFn ⇑(Tuple.sort v)⁻¹).Pairwise fun a b =>
      v (Tuple.sort v a) = v (Tuple.sort v b) → a ≤ b := by
  rw [pairwise_ofFn]
  intro i j hij hfij
  simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at hfij
  exact ((Tuple.isStable_iff v _).mp (Tuple.isStable_sort v) hfij).mp hij.le

/-- The letters of `τ` with equal values under `u` occur in increasing order. -/
private theorem pairwise_ofFn_sort (hlex : Monotone fun k => toLex (u k, v k)) :
    (ofFn ⇑(Tuple.sort v)).Pairwise fun a b => u a = u b → a ≤ b := by
  rw [pairwise_ofFn]
  intro i j hij huij
  by_contra hlt
  rw [not_le] at hlt
  -- Otherwise the lexicographic order of the pairs forces `v (τ j) ≤ v (τ i)`, so the two bottom
  -- letters are equal, and stability of `τ` contradicts `τ j < τ i`.
  have hvle : v (Tuple.sort v j) ≤ v (Tuple.sort v i) :=
    ((Prod.Lex.toLex_le_toLex.mp (hlex hlt.le)).resolve_left (huij ▸ lt_irrefl _)).2
  exact hlt.not_ge (Tuple.isStable_sort v hij.le
    (le_antisymm (Tuple.monotone_sort v hij.le) hvle))

/-- The transposed pairs `(v (τ j), u (τ j))` are in lexicographic order. -/
private theorem monotone_toLex_sort (hlex : Monotone fun k => toLex (u k, v k)) :
    Monotone fun j => toLex (v (Tuple.sort v j), u (Tuple.sort v j)) := by
  intro i j hij
  rcases (Tuple.monotone_sort v hij).lt_or_eq with hlt | heq
  · exact (Prod.Lex.toLex_lt_toLex.mpr (.inl hlt)).le
  · exact Prod.Lex.toLex_le_toLex.mpr
      (.inr ⟨heq, Prod.Lex.monotone_fst _ _ (hlex (Tuple.isStable_sort v hij heq))⟩)

/-- The symmetry for a two-line array listed as `(u k, v k)`. -/
private theorem robinsonSchenstedKnuth_ofFn_eq_swap (hlex : Monotone fun k => toLex (u k, v k))
    {vs : List (β × α)} (hvs : (vs.map toLex).SortedLE)
    (hperm : vs.Perm (ofFn fun k => (v k, u k))) :
    robinsonSchenstedKnuth vs = (robinsonSchenstedKnuth (ofFn fun k => (u k, v k))).swap := by
  set τ := Tuple.sort v
  have hu : Monotone u := fun i j hij => Prod.Lex.monotone_fst _ _ (hlex hij)
  have hws : (ofFn fun k => (u k, v k)) =
      (ofFn fun k => (k, τ⁻¹ k)).map (Prod.map u (v ∘ τ)) := by
    simp [map_ofFn, Function.comp_def]
  -- The transpose `vs` is the sorted rearrangement `(v (τ j), u (τ j))` of the swapped pairs.
  have hvs_eq : vs = (ofFn fun j => (j, τ j)).map (Prod.map (v ∘ τ) u) := by
    have hcomp : (ofFn fun j => (j, τ j)).map (Prod.map (v ∘ τ) u) =
        ofFn fun j => (v (τ j), u (τ j)) := by
      simp [map_ofFn, Function.comp_def]
    rw [hcomp]
    refine map_injective_iff.mpr toLex.injective (Perm.eq_of_sortedLE hvs ?_ ?_)
    · simpa [map_ofFn, Function.comp_def] using monotone_toLex_sort hlex
    · exact (hperm.trans (Equiv.Perm.ofFn_comp_perm τ fun k => (v k, u k)).symm).map toLex
  have hA : ((ofFn fun k => (k, τ⁻¹ k)).map Prod.snd).Pairwise
      fun a b => (v ∘ τ) a = (v ∘ τ) b → a ≤ b := by
    rw [map_snd_ofFn]
    exact pairwise_ofFn_inv_sort v
  have hB : ((ofFn fun j => (j, τ j)).map Prod.snd).Pairwise fun a b => u a = u b → a ≤ b := by
    rw [map_snd_ofFn]
    exact pairwise_ofFn_sort hlex
  have hsymm := robinsonSchenstedKnuth_ofFn_inv τ⁻¹
  rw [inv_inv] at hsymm
  rw [hvs_eq, hws, robinsonSchenstedKnuth_map (v ∘ τ) hu hB,
    robinsonSchenstedKnuth_map u (f := v ∘ τ) (Tuple.monotone_sort v) hA, hsymm]
  simp only [Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap]

end Standardization

/-- **The symmetry of the Robinson--Schensted--Knuth correspondence**: transposing a two-line array
exchanges its insertion and recording tableaux. Here `vs` is the transpose of the two-line array
`ws`: it has the pairs of `ws` with their two letters exchanged, listed in lexicographic order.
For the matrices of natural numbers that two-line arrays encode, this says
`RSK(Aᵀ) = (Q(A), P(A))`. -/
theorem robinsonSchenstedKnuth_eq_swap_of_perm {ws : List (α × β)} {vs : List (β × α)}
    (hws : (ws.map toLex).SortedLE) (hvs : (vs.map toLex).SortedLE)
    (hperm : vs.Perm (ws.map Prod.swap)) :
    robinsonSchenstedKnuth vs = (robinsonSchenstedKnuth ws).swap := by
  -- List `ws` as the pairs `(u k, v k)` of its entries; `(ws[k].1, ws[k].2)` is `ws[k]` by eta
  -- for pairs, and `Prod.swap ws[k]` is `(ws[k].2, ws[k].1)` by definition.
  have hofFn : (ofFn fun k : Fin ws.length => (ws[k].1, ws[k].2)) = ws := ofFn_getElem
  have hlex : Monotone fun k : Fin ws.length => toLex (ws[k].1, ws[k].2) :=
    sortedLE_ofFn_iff.mp ((ofFn_getElem_eq_map ws toLex).symm ▸ hws)
  conv_rhs => rw [← hofFn]
  exact robinsonSchenstedKnuth_ofFn_eq_swap hlex hvs
    (hperm.trans (Perm.of_eq (ofFn_getElem_eq_map ws Prod.swap).symm))

/-- Every two-line array has a transpose: the swapped pairs can be listed in lexicographic
order. -/
private theorem exists_sortedLE_perm_map_swap (ws : List (α × β)) :
    ∃ vs : List (β × α), (vs.map toLex).SortedLE ∧ vs.Perm (ws.map Prod.swap) := by
  refine ⟨(((ws.map Prod.swap).map toLex).insertionSort (· ≤ ·)).map ofLex, ?_, ?_⟩
  · simpa [map_map, Function.comp_def] using
      sortedLE_insertionSort (l := (ws.map Prod.swap).map toLex)
  · simpa [map_map, Function.comp_def] using
      (perm_insertionSort (· ≤ ·) ((ws.map Prod.swap).map toLex)).map ofLex

/-- **A two-line array is symmetric exactly when its insertion and recording tableaux are equal.**
Here `ws` is symmetric when it has the same pairs as its transpose; for the matrices of natural
numbers that two-line arrays encode, these are the symmetric matrices. -/
theorem robinsonSchenstedKnuth_fst_eq_snd_iff {ws : List (α × α)}
    (hws : (ws.map toLex).SortedLE) :
    (robinsonSchenstedKnuth ws).1 = (robinsonSchenstedKnuth ws).2 ↔
      ws.Perm (ws.map Prod.swap) := by
  refine ⟨fun h => ?_, fun h =>
    congrArg Prod.fst (robinsonSchenstedKnuth_eq_swap_of_perm hws hws h)⟩
  obtain ⟨vs, hvs, hperm⟩ := exists_sortedLE_perm_map_swap ws
  have hrsk : robinsonSchenstedKnuth vs = robinsonSchenstedKnuth ws := by
    rw [robinsonSchenstedKnuth_eq_swap_of_perm hws hvs hperm]
    exact Prod.ext h.symm h
  rwa [robinsonSchenstedKnuth_injOn hvs hws hrsk] at hperm

/-- **Symmetric two-line arrays correspond to tableaux**: the Robinson--Schensted--Knuth
correspondence restricts to a bijection from the symmetric two-line arrays onto the tableaux, by
sending a symmetric array to its insertion tableau, which is also its recording tableau. For
matrices of natural numbers, symmetric matrices correspond to single semistandard tableaux. -/
noncomputable def robinsonSchenstedKnuthSymmetricEquiv :
    {ws : List (α × α) // (ws.map toLex).SortedLE ∧ ws.Perm (ws.map Prod.swap)} ≃
      {P : List (List α) // P.IsTableauRows} :=
  Equiv.ofBijective
    (fun ws => ⟨(robinsonSchenstedKnuth ws.val).1, isTableauRows_robinsonSchenstedKnuth_fst _⟩)
    ⟨fun ws vs h => Subtype.ext <| robinsonSchenstedKnuth_injOn ws.property.1 vs.property.1 <|
        Prod.ext (congrArg Subtype.val h) <| by
          rw [← (robinsonSchenstedKnuth_fst_eq_snd_iff ws.property.1).mpr ws.property.2,
            ← (robinsonSchenstedKnuth_fst_eq_snd_iff vs.property.1).mpr vs.property.2]
          exact congrArg Subtype.val h,
      fun P => by
        obtain ⟨ws, hws, hrsk⟩ :=
          exists_robinsonSchenstedKnuth_eq_iff (p := (P.val, P.val)).mpr
            ⟨P.property, P.property, fun _ => rfl⟩
        exact ⟨⟨ws, hws, (robinsonSchenstedKnuth_fst_eq_snd_iff hws).mp (by rw [hrsk])⟩,
          Subtype.ext (congrArg Prod.fst hrsk)⟩⟩

/-- `TauCeti.robinsonSchenstedKnuthSymmetricEquiv` sends a symmetric two-line array to its
insertion tableau. -/
@[simp]
theorem robinsonSchenstedKnuthSymmetricEquiv_apply_coe
    (ws : {ws : List (α × α) // (ws.map toLex).SortedLE ∧ ws.Perm (ws.map Prod.swap)}) :
    (robinsonSchenstedKnuthSymmetricEquiv ws : List (List α)) = (robinsonSchenstedKnuth ws.val).1 :=
  (rfl)

end TwoLineArray

end TauCeti
