/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Basic
public import TauCeti.Order.Monotone.Unimodal

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD

/-!
# Unimodal lists

A list `l : List α` in a preorder is **unimodal** (`List.IsUnimodal l`) when there is a split index
`j` such that `l.take j` is weakly increasing (`List.SortedLE`) and `l.drop j` is weakly decreasing
(`List.SortedGE`). Constant lists and the empty list are unimodal. Unimodality of sequences
`ℕ → α` (`TauCeti.IsUnimodal`) is defined in `TauCeti.Order.Monotone.Unimodal` and linked to list
unimodality here by `⊥`-padding.

## Main definitions

* `List.IsUnimodal`: unimodality of a finite list in a preorder.

## Main results

* `List.isUnimodal_def`: characterization of `List.IsUnimodal` in terms of a split index `j`.
* `List.isUnimodal_nil`, `List.isUnimodal_singleton`, `List.isUnimodal_pair`,
  `List.isUnimodal_of_sortedLE`, `List.isUnimodal_of_sortedGE`, `List.isUnimodal_replicate`:
  basic unimodal lists.
* `List.IsUnimodal.reverse`, `List.IsUnimodal.map`, `List.IsUnimodal.sublist`: closure under
  reversal, monotone maps, and taking sublists.
* `List.isUnimodal_iff`: the **valley criterion** in a linear order — `l` is unimodal if and only
  if there are no indices `i < j < k` with `l[j] < l[i]` and `l[j] < l[k]`.
* `List.isUnimodal_iff_getD_bot`, `List.isUnimodal_iff_getD`: zero-padding bridge identifying
  `List.IsUnimodal l` with `TauCeti.IsUnimodal (fun i ↦ l.getD i ⊥)` in any linear order with a
  bottom element, and in particular with `0`-padding for `List ℕ`.
* `List.isUnimodal_of_logConcave`: positive log-concave lists in a linearly ordered strictly
  ordered semiring are unimodal.
* `List.isUnimodal_ofFn_of_symm`: a symmetric sequence on `0, …, R` that is monotone on
  `Set.Iic (R / 2)` gives a unimodal list (in any preorder).

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Cambridge University Press,
  2012, Section 2.5.
* R. P. Stanley, *Log-concave and unimodal sequences in algebra, combinatorics, and geometry*,
  Ann. New York Acad. Sci. 576 (1989), 500–535.
-/

public section

namespace List

section Preorder

variable {α : Type*} [Preorder α]

/-- A list `l : List α` in a preorder is **unimodal** when it splits as `l.take j` weakly
increasing followed by `l.drop j` weakly decreasing. -/
def IsUnimodal (l : List α) : Prop :=
  ∃ j, (l.take j).SortedLE ∧ (l.drop j).SortedGE

/-- A list `l : List α` is unimodal if and only if some prefix `l.take j` is weakly increasing
and the complementary suffix `l.drop j` is weakly decreasing. -/
theorem isUnimodal_def {l : List α} :
    l.IsUnimodal ↔ ∃ j, (l.take j).SortedLE ∧ (l.drop j).SortedGE :=
  Iff.rfl

/-- Indexwise characterization of `(l.take m).SortedLE`. -/
private theorem sortedLE_take_iff {l : List α} {m : ℕ} :
    (l.take m).SortedLE ↔
      ∀ a b (hab : a ≤ b) (hb : b < l.length), b < m → l[a] ≤ l[b] := by
  refine ⟨fun h a b hab hb hbm ↦ ?_,
    fun h ↦ sortedLE_of_getElem_le_getElem_of_le fun a b _ hb hab ↦ ?_⟩
  · have hle := h.getElem_le_getElem_of_le (i := a) (j := b)
      (hi := by simp; omega) (hj := by simp; omega) hab
    simpa [getElem_take] using hle
  · simp only [length_take, Nat.lt_min] at hb
    simpa [getElem_take] using h a b hab hb.right hb.left

/-- Indexwise characterization of `(l.drop m).SortedGE`. -/
private theorem sortedGE_drop_iff {l : List α} {m : ℕ} :
    (l.drop m).SortedGE ↔
      ∀ a b (hab : a ≤ b) (hb : b < l.length), m ≤ a → l[b] ≤ l[a] := by
  refine ⟨fun h a b hab hb hma ↦ ?_,
    fun h ↦ sortedGE_of_getElem_ge_getElem_of_le fun a b ha hb hba ↦ ?_⟩
  · have hle := h.getElem_ge_getElem_of_le (i := b - m) (j := a - m)
      (hi := by simp; omega) (hj := by simp; omega) (by omega)
    simpa [getElem_drop, Nat.add_sub_cancel' hma, Nat.add_sub_cancel' (hma.trans hab)] using hle
  · simp only [length_drop] at ha hb
    simpa [getElem_drop] using h (m + b) (m + a) (by omega) (by omega) (by omega)

/-- The empty list is unimodal. -/
@[simp]
theorem isUnimodal_nil : ([] : List α).IsUnimodal :=
  ⟨0, sortedLE_nil, sortedGE_nil⟩

/-- Every singleton list is unimodal. -/
@[simp]
theorem isUnimodal_singleton (a : α) : [a].IsUnimodal :=
  ⟨1, sortedLE_replicate 1, sortedGE_nil⟩

/-- Every two-element list in a preorder is unimodal. -/
@[simp]
theorem isUnimodal_pair (a b : α) : [a, b].IsUnimodal :=
  ⟨1, sortedLE_replicate 1, by simpa using (sortedLE_replicate (a := b) 1).reverse⟩

/-- Every weakly increasing list is unimodal. -/
theorem isUnimodal_of_sortedLE {l : List α} (hl : l.SortedLE) : l.IsUnimodal :=
  ⟨l.length, by simpa using hl, by simp [sortedGE_nil]⟩

/-- Every weakly decreasing list is unimodal. -/
theorem isUnimodal_of_sortedGE {l : List α} (hl : l.SortedGE) : l.IsUnimodal :=
  ⟨0, by simp [sortedLE_nil], by simpa using hl⟩

/-- Every constant list is unimodal. -/
@[simp]
theorem isUnimodal_replicate (n : ℕ) (a : α) : (replicate n a).IsUnimodal :=
  isUnimodal_of_sortedLE (sortedLE_replicate n)

/-- Reversing a list preserves unimodality. -/
theorem IsUnimodal.reverse {l : List α} (hl : l.IsUnimodal) : l.reverse.IsUnimodal := by
  obtain ⟨j, hinc, hdec⟩ := hl
  refine ⟨l.length - j, ?_, ?_⟩
  · rw [← List.reverse_drop]
    exact hdec.reverse
  · rw [← List.reverse_take]
    exact hinc.reverse

/-- A list is unimodal if and only if its reversal is unimodal. -/
@[simp]
theorem isUnimodal_reverse_iff {l : List α} : l.reverse.IsUnimodal ↔ l.IsUnimodal :=
  ⟨fun h ↦ by simpa using h.reverse, IsUnimodal.reverse⟩

/-- Applying a monotone map preserves unimodality of lists. -/
theorem IsUnimodal.map {β : Type*} [Preorder β] {l : List α} (hl : l.IsUnimodal)
    {f : α → β} (hf : Monotone f) : (l.map f).IsUnimodal := by
  obtain ⟨j, hinc, hdec⟩ := hl
  refine ⟨j, ?_, ?_⟩
  · rw [← map_take]
    exact (pairwise_map.2 (hinc.pairwise.imp fun h ↦ hf h)).sortedLE
  · rw [← map_drop]
    exact (pairwise_map.2 (hdec.pairwise.imp fun h ↦ hf h)).sortedGE

/-- Every sublist of a unimodal list is unimodal. -/
theorem IsUnimodal.sublist {s l : List α} (hs : s <+ l) (hl : l.IsUnimodal) : s.IsUnimodal := by
  obtain ⟨j, hinc, hdec⟩ := hl
  rw [← take_append_drop j l] at hs
  obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := sublist_append_iff.1 hs
  refine ⟨s₁.length, ?_, ?_⟩
  · rw [take_left]
    exact (hinc.pairwise.sublist h₁).sortedLE
  · rw [drop_left]
    exact (hdec.pairwise.sublist h₂).sortedGE

/-- A sequence on `0, …, R` that is symmetric under `i ↦ R - i` and monotone on `Set.Iic (R / 2)`
produces a unimodal list, in any preorder. -/
theorem isUnimodal_ofFn_of_symm (R : ℕ) (f : ℕ → α)
    (hsymm : ∀ i ≤ R, f (R - i) = f i) (hmono : MonotoneOn f (Set.Iic (R / 2))) :
    (List.ofFn fun i : Fin (R + 1) ↦ f i).IsUnimodal := by
  refine ⟨R / 2 + 1, sortedLE_take_iff.2 fun a b hab hb hbm ↦ ?_,
    sortedGE_drop_iff.2 fun a b hab hb hma ↦ ?_⟩
  · simp only [List.getElem_ofFn]
    exact hmono (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) hab
  · simp only [length_ofFn] at hb
    simp only [List.getElem_ofFn]
    rw [← hsymm a (by omega), ← hsymm b (by omega)]
    exact hmono (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)

end Preorder

section LinearOrder

variable {α : Type*} [LinearOrder α]

/-- **The valley criterion for unimodality.** In a linear order, a list is unimodal if and only if
it contains no valley: no indices `i < j < k` with `l[j] < l[i]` and `l[j] < l[k]`. -/
theorem isUnimodal_iff (l : List α) :
    l.IsUnimodal ↔ ∀ i j k (hij : i < j) (hjk : j < k) (hk : k < l.length),
      ¬(l[j] < l[i] ∧ l[j] < l[k]) := by
  constructor
  · rintro ⟨m, hinc, hdec⟩ i j k hij hjk hk ⟨hji, hjk'⟩
    by_cases hjm : j < m
    · exact hji.not_ge (sortedLE_take_iff.1 hinc i j hij.le (hjk.trans hk) hjm)
    · exact hjk'.not_ge (sortedGE_drop_iff.1 hdec j k hjk.le hk (not_lt.1 hjm))
  · intro hnovalley
    rcases eq_or_ne l.length 0 with hlen | hlen
    · rw [length_eq_zero_iff.1 hlen]
      exact isUnimodal_nil
    have hne : (Finset.univ : Finset (Fin l.length)).Nonempty :=
      Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hlen⟩⟩
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i : Fin l.length ↦ l[i.val]) hne
    refine ⟨m.val + 1, sortedLE_take_iff.2 fun i j hij hj hjm ↦ ?_,
      sortedGE_drop_iff.2 fun i j hij hj hmi ↦ ?_⟩
    · by_contra hlt
      have hji : l[j] < l[i] := not_le.1 hlt
      have hij_lt : i < j := lt_of_le_of_ne hij fun h ↦ by subst h; exact lt_irrefl _ hji
      have hjm_lt : l[j] < l[m.val] :=
        lt_of_lt_of_le hji (hm ⟨i, by omega⟩ (Finset.mem_univ _))
      have hjm_idx : j < m.val := lt_of_le_of_ne (by omega) fun heq ↦ by simp [heq] at hjm_lt
      exact hnovalley i j m.val hij_lt hjm_idx m.isLt ⟨hji, hjm_lt⟩
    · by_contra hlt
      have hij_val : l[i] < l[j] := not_le.1 hlt
      have hij_lt : i < j := lt_of_le_of_ne hij fun h ↦ by subst h; exact lt_irrefl _ hij_val
      have him_lt : l[i] < l[m.val] :=
        lt_of_lt_of_le hij_val (hm ⟨j, hj⟩ (Finset.mem_univ _))
      exact hnovalley m.val i j (by omega) hij_lt hj ⟨him_lt, hij_val⟩

/-- Forward direction of the `⊥`-padding bridge for unimodal lists. -/
private theorem IsUnimodal.getD_bot [OrderBot α] {l : List α} (hl : l.IsUnimodal) :
    TauCeti.IsUnimodal fun i ↦ l.getD i ⊥ := by
  rcases eq_or_ne l.length 0 with hlen | hlen
  · rw [length_eq_zero_iff.1 hlen]
    simp
  obtain ⟨m, hinc, hdec⟩ := hl
  have htake := sortedLE_take_iff.1 hinc
  have hdrop := sortedGE_drop_iff.1 hdec
  let p : ℕ :=
    if h0 : m = 0 then 0
    else if hlen' : l.length ≤ m then l.length - 1
    else if l[m - 1]'(by omega) ≤ l[m]'(by omega) then m else m - 1
  refine TauCeti.isUnimodal_def.2 ⟨p, fun a _ b hb hab ↦ ?_, fun a ha b _ hab ↦ ?_⟩
  · have hbp : b ≤ p := Set.mem_Iic.1 hb
    have hb_lt : b < l.length := by dsimp only [p] at hbp; split_ifs at hbp <;> omega
    dsimp only
    rw [getD_eq_getElem _ _ (hab.trans_lt hb_lt), getD_eq_getElem _ _ hb_lt]
    dsimp only [p] at hbp
    split_ifs at hbp with h0 hlen' hcmp
    · simp [show a = b by omega]
    · exact htake a b hab hb_lt (by omega)
    · rcases eq_or_lt_of_le hbp with hbm | hbm
      · rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · simpa [hbm] using (htake a (m - 1) (by omega) (by omega) (by omega)).trans hcmp
      · exact htake a b hab hb_lt hbm
    · exact htake a b hab hb_lt (by omega)
  · dsimp only
    by_cases hbl : b < l.length
    · rw [getD_eq_getElem _ _ (hab.trans_lt hbl), getD_eq_getElem _ _ hbl]
      have hap : p ≤ a := Set.mem_Ici.1 ha
      dsimp only [p] at hap
      split_ifs at hap with h0 hlen' hcmp
      · exact hdrop a b hab hbl (by omega)
      · simp [show a = b by omega]
      · exact hdrop a b hab hbl hap
      · rcases eq_or_lt_of_le hap with hma | hma
        · rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact (hdrop m b (by omega) hbl le_rfl).trans
              (by simpa [hma] using (not_le.1 hcmp).le)
        · exact hdrop a b hab hbl (by omega)
    · rw [getD_eq_default _ _ (not_lt.1 hbl)]; exact bot_le

/-- Unimodality of a list in a linear order with a bottom element is equivalent to unimodality of
its `⊥`-padded sequence `i ↦ l.getD i ⊥`. -/
theorem isUnimodal_iff_getD_bot [OrderBot α] (l : List α) :
    l.IsUnimodal ↔ TauCeti.IsUnimodal fun i ↦ l.getD i ⊥ := by
  refine ⟨IsUnimodal.getD_bot, fun h ↦ ?_⟩
  obtain ⟨j, hinc, hdec⟩ := TauCeti.isUnimodal_def.1 h
  refine ⟨j, sortedLE_take_iff.2 fun a b hab hb hbm ↦ ?_,
    sortedGE_drop_iff.2 fun a b hab hb hja ↦ ?_⟩
  · have hle := hinc (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) hab
    dsimp only at hle
    rwa [getD_eq_getElem _ _ (by omega), getD_eq_getElem _ _ hb] at hle
  · have hle := hdec (Set.mem_Ici.2 hja) (Set.mem_Ici.2 (hja.trans hab)) hab
    dsimp only at hle
    rwa [getD_eq_getElem _ _ hb, getD_eq_getElem _ _ (by omega)] at hle

/-- Padding a list of natural numbers by zeros preserves unimodality. -/
theorem isUnimodal_iff_getD (l : List ℕ) :
    l.IsUnimodal ↔ TauCeti.IsUnimodal fun i ↦ l.getD i 0 :=
  isUnimodal_iff_getD_bot l

end LinearOrder

section LogConcave

variable {α : Type*} [Semiring α] [LinearOrder α] [IsStrictOrderedRing α]

/-- Once a positive log-concave list steps down, all subsequent steps are nonincreasing. -/
private theorem logConcave_step_down (l : List α) (hpos : ∀ x ∈ l, 0 < x)
    (hlc : ∀ i (h : i + 2 < l.length), l[i] * l[i + 2] ≤ l[i + 1] ^ 2) :
    ∀ d i (h : i + d + 1 < l.length), l[i + 1] ≤ l[i] → l[i + d + 1] ≤ l[i + d] := by
  intro d
  induction d with
  | zero => intro i _ hle; exact hle
  | succ d ih =>
    intro i h hle
    have hprev := ih i (by omega) hle
    have hpos_i : 0 < l[i + d] := hpos _ (getElem_mem _)
    have hpos_i1 : 0 < l[i + d + 1] := hpos _ (getElem_mem _)
    have hmul : l[i + d] * l[i + d + 2] ≤ l[i + d] * l[i + d + 1] := by
      calc l[i + d] * l[i + d + 2] ≤ l[i + d + 1] ^ 2 := hlc (i + d) (by omega)
        _ = l[i + d + 1] * l[i + d + 1] := sq _
        _ ≤ l[i + d] * l[i + d + 1] := mul_le_mul_of_nonneg_right hprev hpos_i1.le
    exact le_of_mul_le_mul_left hmul hpos_i

/-- **Positive log-concave lists are unimodal.** If every entry of `l` is positive and
`l[i] * l[i + 2] ≤ l[i + 1] ^ 2` for every `i + 2 < l.length`, then `l` is unimodal. -/
theorem isUnimodal_of_logConcave (l : List α) (hpos : ∀ x ∈ l, 0 < x)
    (hlc : ∀ i (h : i + 2 < l.length), l[i] * l[i + 2] ≤ l[i + 1] ^ 2) :
    l.IsUnimodal := by
  rw [isUnimodal_iff]
  have hdec := logConcave_step_down l hpos hlc
  intro i j k hij hjk hk ⟨hji, hjk'⟩
  have hex : ∃ t, ∃ _ : i ≤ t ∧ t < j, l[t + 1]'(by omega) ≤ l[t]'(by omega) := by
    by_contra! hall
    have hle : ((l.take (j + 1)).drop i).SortedLE := by
      rw [sortedLE_iff_isChain, isChain_iff_getElem]
      intro m hm
      simp only [length_drop, length_take] at hm
      simp only [getElem_drop, getElem_take]
      exact (hall (i + m) ⟨by omega, by omega⟩).le
    have hij_le : l[i] ≤ l[j] := by
      have h := hle.getElem_le_getElem_of_le (i := 0) (j := j - i) (hi := by simp; omega)
        (hj := by simp; omega) (Nat.zero_le _)
      simpa [getElem_drop, getElem_take, Nat.add_sub_cancel' hij.le] using h
    exact hji.not_ge hij_le
  obtain ⟨t, ⟨_, htj⟩, htle⟩ := hex
  have hdrop_ge : (l.drop t).SortedGE := by
    rw [sortedGE_iff_isChain, isChain_iff_getElem]
    intro m hm
    simp only [length_drop] at hm
    simp only [getElem_drop]
    simpa [Nat.add_assoc] using hdec m t (by omega) htle
  exact hjk'.not_ge (sortedGE_drop_iff.1 hdrop_ge j k hjk.le hk htj.le)

end LogConcave

end List
