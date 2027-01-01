/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import TauCeti.Combinatorics.Young.Schensted.WordShape

import TauCeti.Data.List.OfFn
import TauCeti.Data.Multiset.Count.LE

/-!
# The growth diagram of a permutation

For a permutation `σ` of `Fin n` and natural numbers `i`, `k` let `σ.rskGrowth i k` be the shape of
the insertion tableau of the letters less than `k` among the first `i` letters of the word
`σ 0, σ 1, …, σ (n - 1)`. This array of Young diagrams is Fomin's *growth diagram* of `σ`. Around
each unit square with `i, k < n`, with corners `ν = G i k`, `μ = G (i + 1) k`, `lam = G i (k + 1)`
and `ρ = G (i + 1) (k + 1)`, it satisfies *Fomin's local rules*, which compute `ρ` from the other
three corners and from whether `σ i = k`:

* if `μ ≠ lam`, then `ρ` is the union of `μ` and `lam`;
* if `μ = lam ≠ ν`, then `μ` is `ν` with a cell added in some row `r`, and `ρ` is `μ` with a cell
  added in row `r + 1`;
* if `μ = lam = ν` and `σ i ≠ k`, then `ρ = ν`;
* if `σ i = k`, then `μ = lam = ν`, and `ρ` is `ν` with a cell added in row `0`.

With the empty diagrams on the left and lower edges these rules determine the growth diagram for
`0 ≤ i, k ≤ n`, and they are symmetric in `μ` and `lam`. In both directions the growth diagram is
constant from `n` on. So the growth diagram of `σ⁻¹` is the reflection of that of `σ`. This is the
reason for the symmetry of the Robinson--Schensted correspondence, which is deduced in
`TauCeti.Combinatorics.Young.Schensted.Symmetry`.

## Main definitions

* `Equiv.Perm.rskGrowth`: the growth diagram of a permutation.
* `Equiv.Perm.IsRSKGrowth`: the boundary conditions and local rules for the growth diagram of a
  permutation.

## Main results

* `Equiv.Perm.rowLen_rskGrowth_succ_right`, `Equiv.Perm.rowLen_rskGrowth_succ_left_of_le`: the cells
  added along the right and upper edges of the growth diagram lie in the rows containing the labels
  of the insertion tableau and in the rows given by the recording word.
* `Equiv.Perm.isRSKGrowth_rskGrowth`: the growth diagram satisfies Fomin's local rules.
* `Equiv.Perm.IsRSKGrowth.eq_rskGrowth`: the empty boundary and the local rules determine the growth
  diagram for `0 ≤ i, k ≤ n`.
* `Equiv.Perm.rskGrowth_inv`: inverting a permutation reflects its growth diagram. In particular
  the words of a permutation and of its inverse have the same shape
  (`Equiv.Perm.wordShape_ofFn_inv`).

## References

* S. Fomin, *Duality of graded graphs*, J. Algebraic Combin. 3 (1994), 357--404.
* S. Fomin, *Schensted algorithms for dual graded graphs*, J. Algebraic Combin. 4 (1995), 5--45.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Section 7.13, pp. 327--330.
* Axiom Math, *Stanley's Enumerative Combinatorics formalized in Lean 4*
  (https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0), by Colin Defant. The predicate
  `Equiv.Perm.IsRSKGrowth` and the proof of `Equiv.Perm.rskGrowth_inv` from the symmetry of the
  local rules follow `EnumerativeCombinatorics.IsGrowthDiagram` in
  `EnumerativeCombinatorics/YoungTableau/GrowthDiagram/LocalRules.lean` and
  `EnumerativeCombinatorics.growthDiagram_inv` in
  `EnumerativeCombinatorics/YoungTableau/GrowthDiagram.lean`. There the growth diagram is defined
  by the local rules; here it is defined by insertion, and the comparison of the two, with its case
  distinction, follows `EnumerativeCombinatorics.shapeBelow_rowInsert_succ` and
  `EnumerativeCombinatorics.growthDiagram_eq_shapeBelow`, and
  `Equiv.Perm.rowLen_rskGrowth_succ_right` follows `EnumerativeCombinatorics.rowCounts_succ`, in
  `EnumerativeCombinatorics/YoungTableau/GrowthDiagram/RowInsertion.lean`.
-/

public section

open List TauCeti

namespace Equiv.Perm

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {G : ℕ → ℕ → YoungDiagram}

/-! ### The growth diagram -/

/-- The **growth diagram** of a permutation `σ` of `Fin n`: the shape of the insertion tableau of
the letters less than `k` among the first `i` letters of `σ 0, σ 1, …, σ (n - 1)`. -/
def rskGrowth (σ : Equiv.Perm (Fin n)) (i k : ℕ) : YoungDiagram :=
  (((ofFn σ).take i).filter fun x : Fin n => (x : ℕ) < k).wordShape

/-- The defining equation of the growth diagram. -/
theorem rskGrowth_def (σ : Equiv.Perm (Fin n)) (i k : ℕ) :
    σ.rskGrowth i k = (((ofFn σ).take i).filter fun x : Fin n => (x : ℕ) < k).wordShape :=
  (rfl)

/-- The left edge of the growth diagram consists of empty diagrams. -/
@[simp]
theorem rskGrowth_zero_left (σ : Equiv.Perm (Fin n)) (k : ℕ) : σ.rskGrowth 0 k = ⊥ := by
  simp [rskGrowth]

/-- The lower edge of the growth diagram consists of empty diagrams. -/
@[simp]
theorem rskGrowth_zero_right (σ : Equiv.Perm (Fin n)) (i : ℕ) : σ.rskGrowth i 0 = ⊥ := by
  simp [rskGrowth]

/-- The growth diagram is constant in the position from `n` on. -/
@[simp]
theorem rskGrowth_min_left (σ : Equiv.Perm (Fin n)) (i k : ℕ) :
    σ.rskGrowth (min i n) k = σ.rskGrowth i k := by
  rw [rskGrowth, rskGrowth, take_eq_take_iff.mpr
    (by simp : min (min i n) (ofFn σ).length = min i (ofFn σ).length)]

/-- The growth diagram is constant in the bound on the letters from `n` on. -/
@[simp]
theorem rskGrowth_min_right (σ : Equiv.Perm (Fin n)) (i k : ℕ) :
    σ.rskGrowth i (min k n) = σ.rskGrowth i k := by
  simp [rskGrowth]

/-- From position `n` on, the growth diagram gives the shapes of the insertion tableaux of the
letters of the whole word less than `k`. -/
theorem rskGrowth_of_le_left (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : n ≤ i) (k : ℕ) :
    σ.rskGrowth i k = ((ofFn σ).filter fun x : Fin n => (x : ℕ) < k).wordShape := by
  rw [rskGrowth, take_of_length_le (by simpa using hi)]

/-- From the bound `n` on, the growth diagram gives the shapes of the insertion tableaux of the
prefixes of the word. -/
theorem rskGrowth_of_le_right (σ : Equiv.Perm (Fin n)) (i : ℕ) {k : ℕ} (hk : n ≤ k) :
    σ.rskGrowth i k = ((ofFn σ).take i).wordShape := by
  rw [rskGrowth, filter_eq_self.mpr fun x _ => decide_eq_true (x.isLt.trans_le hk)]

/-- Row `r` of the diagram at `(i, k)` has as many cells as row `r` of the insertion tableau of the
first `i` letters has entries less than `k`. -/
theorem rowLen_rskGrowth (σ : Equiv.Perm (Fin n)) (i k r : ℕ) :
    (σ.rskGrowth i k).rowLen r =
      ((robinsonSchensted ((ofFn σ).take i)).1.getD r []).countP fun x : Fin n => (x : ℕ) < k := by
  rw [rskGrowth]
  refine rowLen_wordShape_filter (fun a b hba ha => ?_) _ r
  simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at ha ⊢
  exact (Fin.le_def.mp hba).trans_lt ha

/-- Raising the bound from `k` to `k + 1` adds a cell in the row of the insertion tableau of the
first `i` letters that contains `k`, if there is one. -/
theorem rowLen_rskGrowth_succ_right (σ : Equiv.Perm (Fin n)) (i : ℕ) (k : Fin n) (r : ℕ) :
    (σ.rskGrowth i (k + 1)).rowLen r = (σ.rskGrowth i k).rowLen r +
      ((robinsonSchensted ((ofFn σ).take i)).1.getD r []).count k := by
  simp only [rowLen_rskGrowth, Nat.lt_succ_iff, Fin.val_fin_le, Fin.val_fin_lt]
  rw [add_comm]
  simpa only [Multiset.coe_countP, Multiset.coe_count] using
    Multiset.countP_le_eq_count_add_countP_lt
      ((robinsonSchensted ((ofFn σ).take i)).1.getD r [] : Multiset (Fin n)) k

/-- From the bound `n` on, raising the position from `i` to `i + 1` adds a cell in the row given by
the `i`-th letter of the recording word. -/
theorem rowLen_rskGrowth_succ_left_of_le (σ : Equiv.Perm (Fin n)) (i : Fin n) {k : ℕ} (hk : n ≤ k)
    (r : ℕ) :
    (σ.rskGrowth (i + 1) k).rowLen r = (σ.rskGrowth i k).rowLen r +
      if r = (robinsonSchensted (ofFn σ)).2[(i : ℕ)]'(by simp) then 1 else 0 := by
  rw [σ.rskGrowth_of_le_right _ hk, σ.rskGrowth_of_le_right _ hk, take_succ_ofFn,
    rowLen_wordShape_append_singleton, getElem_robinsonSchensted_snd, List.getElem_ofFn]

/-- The diagrams of the growth diagram grow with the position and with the bound on the letters. -/
@[gcongr]
theorem rskGrowth_le_rskGrowth (σ : Equiv.Perm (Fin n)) {i i' k k' : ℕ} (hi : i ≤ i')
    (hk : k ≤ k') : σ.rskGrowth i k ≤ σ.rskGrowth i' k' := by
  rw [σ.rskGrowth_def i' k']
  refine le_trans ?_ (((take_prefix_take_left hi).filter _).wordShape_le)
  refine YoungDiagram.le_of_forall_rowLen_le fun r => ?_
  rw [← rskGrowth_def, rowLen_rskGrowth, rowLen_rskGrowth]
  exact countP_mono_left fun x _ hx => by
    simpa using (of_decide_eq_true hx).trans_le hk

/-! ### Fomin's local rules -/

/-- The boundary conditions and **Fomin's local rules** for the growth diagram of a permutation `σ`
of `Fin n`, as conditions on an array `G` of Young diagrams indexed by `0, …, n` in both
directions. -/
structure IsRSKGrowth (σ : Equiv.Perm (Fin n)) (G : ℕ → ℕ → YoungDiagram) : Prop where
  /-- The left edge consists of empty diagrams. -/
  zero_left : ∀ k ≤ n, G 0 k = ⊥
  /-- The lower edge consists of empty diagrams. -/
  zero_right : ∀ i ≤ n, G i 0 = ⊥
  /-- If the two middle corners of a square differ, the upper right corner is their union. -/
  eq_sup : ∀ i k : Fin n, G (i + 1) k ≠ G i (k + 1) →
    G (i + 1) (k + 1) = G (i + 1) k ⊔ G i (k + 1)
  /-- If the two middle corners of a square agree and differ from the lower left corner, they arise
  from it by adding a cell, and the upper right corner arises from them by adding a cell in the next
  row. -/
  exists_eq_addCell : ∀ i k : Fin n, G (i + 1) k = G i (k + 1) → G (i + 1) k ≠ G i k →
    ∃ c c' : ℕ × ℕ, (G i k).IsAddable c ∧ G (i + 1) k = (G i k).addCell c ∧
      (G (i + 1) k).IsAddable c' ∧ c'.1 = c.1 + 1 ∧
      G (i + 1) (k + 1) = (G (i + 1) k).addCell c'
  /-- If three corners of a square agree and it carries no point of `σ`, all four agree. -/
  eq_of_eq_of_eq : ∀ i k : Fin n, G (i + 1) k = G i k → G i (k + 1) = G i k → σ i ≠ k →
    G (i + 1) (k + 1) = G i k
  /-- If a square carries a point of `σ`, its lower left and middle corners agree, and the upper
  right corner arises from them by adding a cell in the first row. -/
  eq_addCell_of_apply_eq : ∀ i k : Fin n, σ i = k →
    G (i + 1) k = G i k ∧ G i (k + 1) = G i k ∧
      G (i + 1) (k + 1) = (G i k).addCell (0, (G i k).rowLen 0)

/-- Around each unit square of the growth diagram, either the square carries a point of the
permutation, or two opposite edges are constant, or both edges leaving the lower left corner add a
cell, in rows `r` and `s`, and the edge opposite to the first adds a cell in row `r`, or in row
`s + 1` if `r = s`. -/
private theorem rskGrowth_square (σ : Equiv.Perm (Fin n)) (i k : Fin n) :
    (σ i = k ∧ σ.rskGrowth (i + 1) k = σ.rskGrowth i k ∧
        σ.rskGrowth i (k + 1) = σ.rskGrowth i k ∧ σ.rskGrowth (i + 1) (k + 1) =
          (σ.rskGrowth i k).addCell (0, (σ.rskGrowth i k).rowLen 0)) ∨
      σ i ≠ k ∧
        ((σ.rskGrowth (i + 1) k = σ.rskGrowth i k ∧
            σ.rskGrowth (i + 1) (k + 1) = σ.rskGrowth i (k + 1)) ∨
          (σ.rskGrowth i (k + 1) = σ.rskGrowth i k ∧
            σ.rskGrowth (i + 1) (k + 1) = σ.rskGrowth (i + 1) k) ∨
          ∃ r s, (∀ j, (σ.rskGrowth (i + 1) k).rowLen j =
                (σ.rskGrowth i k).rowLen j + if j = r then 1 else 0) ∧
              (∀ j, (σ.rskGrowth i (k + 1)).rowLen j =
                (σ.rskGrowth i k).rowLen j + if j = s then 1 else 0) ∧
              ∀ j, (σ.rskGrowth (i + 1) (k + 1)).rowLen j = (σ.rskGrowth i (k + 1)).rowLen j +
                if j = (if r = s then s + 1 else r) then 1 else 0) := by
  have hw : ((ofFn σ).take (i + 1)).Nodup :=
    (nodup_ofFn.mpr σ.injective).sublist (take_sublist _ _)
  have hle (u : List (Fin n)) : (u.filter fun x : Fin n => (x : ℕ) < k + 1) = u.filter (· ≤ k) :=
    filter_congr fun x _ => decide_eq_decide.mpr (Nat.lt_succ_iff.trans Fin.le_def.symm)
  have hlt (u : List (Fin n)) : (u.filter fun x : Fin n => (x : ℕ) < k) = u.filter (· < k) :=
    filter_congr fun x _ => decide_eq_decide.mpr Fin.lt_def.symm
  rw [take_succ_ofFn] at hw
  simp only [rskGrowth, take_succ_ofFn, hle, hlt]
  generalize (ofFn σ).take i = u at hw
  generalize σ i = x at hw
  obtain ⟨hx, hu⟩ := (nodup_concat u x).mp (by simpa using hw)
  have hfilter (hk : k ∉ u) : u.filter (· ≤ k) = u.filter (· < k) :=
    filter_congr fun a ha => by grind
  rcases lt_trichotomy x k with hxk | rfl | hxk
  · refine .inr ⟨hxk.ne, .inr ?_⟩
    simp only [filter_append, hxk, hxk.le, decide_true, filter_cons_of_pos, filter_nil]
    by_cases hk : k ∈ u
    · obtain ⟨s, hs, heq⟩ := exists_robinsonSchensted_filter_le_fst_eq_appendToRow
        (count_eq_one_of_mem hu hk)
      refine .inr ⟨rowInsertIndex x (robinsonSchensted (u.filter (· < k))).1, s, fun j => ?_,
        fun j => ?_, fun j => ?_⟩
      · exact rowLen_wordShape_append_singleton _ x j
      · rw [rowLen_wordShape, rowLen_wordShape, heq, length_getD_appendToRow k hs]
      · rw [rowLen_wordShape_append_singleton, heq, rowInsertIndex_appendToRow hxk
            (fun _ _ _ hz =>
              lt_of_mem_flatten_robinsonSchensted_filter_lt (mem_flatten_of_mem_getD hz))
            (fun _ hz =>
              (lt_of_mem_flatten_robinsonSchensted_filter_lt (mem_flatten_of_mem_getD hz)).le) hs]
    · exact .inl (by simp [hfilter hk])
  · refine .inl ⟨rfl, ?_⟩
    have h0 : rowInsertIndex x (robinsonSchensted (u.filter (· < x))).1 = 0 :=
      rowInsertIndex_of_forall_le fun _ => le_of_mem_headD_robinsonSchensted_filter_lt
    simp [filter_append, hfilter hx, wordShape_append_singleton, h0]
  · exact .inr ⟨hxk.ne', .inl (by simp [filter_append, hxk.not_ge, hxk.not_gt])⟩

/-- The growth diagram of a permutation satisfies Fomin's local rules. -/
theorem isRSKGrowth_rskGrowth (σ : Equiv.Perm (Fin n)) : σ.IsRSKGrowth σ.rskGrowth where
  zero_left k _ := σ.rskGrowth_zero_left k
  zero_right i _ := σ.rskGrowth_zero_right i
  eq_sup i k hne := by
    have hμ := σ.rskGrowth_le_rskGrowth (Nat.le_succ i) (le_refl k)
    have hlam := σ.rskGrowth_le_rskGrowth (le_refl i) (Nat.le_succ k)
    rcases σ.rskGrowth_square i k with
      ⟨-, h₁, h₂, -⟩ | ⟨-, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨r, s, h₁, h₂, h₃⟩⟩
    · exact absurd (h₁.trans h₂.symm) hne
    · rw [h₂, h₁, sup_of_le_right hlam]
    · rw [h₂, h₁, sup_of_le_left hμ]
    · have hrs : r ≠ s := by
        rintro rfl
        exact hne (YoungDiagram.rowLen_injective <| funext fun j => (h₁ j).trans (h₂ j).symm)
      rw [ite_eq_right hrs] at h₃
      rw [(YoungDiagram.isAddable_and_eq_addCell_iff.mpr h₃).2,
        (YoungDiagram.isAddable_and_eq_addCell_iff.mpr h₁).2, YoungDiagram.addCell_sup,
        sup_of_le_right hlam, h₂, ite_eq_right hrs, add_zero]
  exists_eq_addCell i k heq hne := by
    rcases σ.rskGrowth_square i k with ⟨-, h₁, -⟩ | ⟨-, ⟨h₁, -⟩ | ⟨h₁, -⟩ | ⟨r, s, h₁, h₂, h₃⟩⟩
    · exact absurd h₁ hne
    · exact absurd h₁ hne
    · exact absurd (heq.trans h₁) hne
    · obtain rfl : r = s := by
        have := h₁ r
        rw [heq, h₂ r] at this
        by_contra hrs
        simp [hrs] at this
      rw [ite_eq_left rfl, ← heq] at h₃
      obtain ⟨hc, hμ⟩ := YoungDiagram.isAddable_and_eq_addCell_iff.mpr h₁
      obtain ⟨hc', hρ⟩ := YoungDiagram.isAddable_and_eq_addCell_iff.mpr h₃
      exact ⟨_, _, hc, hμ, hc', rfl, hρ⟩
  eq_of_eq_of_eq i k h₁ h₂ hσ := by
    rcases σ.rskGrowth_square i k with ⟨h, -⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩ | ⟨r, s, h, -⟩⟩
    · exact absurd h hσ
    · exact h.trans h₂
    · exact h.trans h₁
    · simpa [h₁] using h r
  eq_addCell_of_apply_eq i k hσ := by
    rcases σ.rskGrowth_square i k with h | h
    · exact h.2
    · exact absurd hσ h.1

/-- **Fomin's local rules determine the growth diagram** for `0 ≤ i, k ≤ n`: an array with empty
left and lower edges that satisfies the local rules of `σ` agrees with the growth diagram of `σ` in
this range. -/
theorem IsRSKGrowth.eq_rskGrowth (h : σ.IsRSKGrowth G) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    G i k = σ.rskGrowth i k := by
  have h' := σ.isRSKGrowth_rskGrowth
  induction i generalizing k with
  | zero => rw [h.zero_left k hk, h'.zero_left k hk]
  | succ i ihi =>
    induction k with
    | zero => rw [h.zero_right _ hi, h'.zero_right _ hi]
    | succ k ihk =>
      have e₁ := ihi (by omega) (k := k) (by omega)
      have e₂ := ihi (by omega) hk
      have e₃ := ihk (by omega)
      by_cases hσ : σ ⟨i, hi⟩ = ⟨k, hk⟩
      · rw [(h.eq_addCell_of_apply_eq ⟨i, hi⟩ ⟨k, hk⟩ hσ).2.2,
          (h'.eq_addCell_of_apply_eq ⟨i, hi⟩ ⟨k, hk⟩ hσ).2.2, e₁]
      by_cases h₁ : σ.rskGrowth (i + 1) k = σ.rskGrowth i (k + 1)
      · by_cases h₂ : σ.rskGrowth (i + 1) k = σ.rskGrowth i k
        · rw [h.eq_of_eq_of_eq ⟨i, hi⟩ ⟨k, hk⟩ (by rw [e₃, e₁, h₂]) (by rw [e₂, e₁, ← h₁, h₂]) hσ,
            h'.eq_of_eq_of_eq ⟨i, hi⟩ ⟨k, hk⟩ h₂ (h₁ ▸ h₂) hσ, e₁]
        · obtain ⟨c, c', hc, hμ, hc', hcc', hρ⟩ :=
            h.exists_eq_addCell ⟨i, hi⟩ ⟨k, hk⟩ (by rw [e₃, e₂, h₁]) (by rwa [e₃, e₁])
          obtain ⟨d, d', hd, hμ', hd', hdd', hρ'⟩ :=
            h'.exists_eq_addCell ⟨i, hi⟩ ⟨k, hk⟩ h₁ h₂
          rw [e₁] at hc hμ
          rw [e₃] at hμ hc' hρ
          -- The cell added to the lower left corner is unique, and so is that in the next row.
          obtain rfl : c = d :=
            (YoungDiagram.erase_inj (YoungDiagram.mem_addCell_self _ c)).mp <| by
              rw [hc.erase_addCell, ← hμ, hμ', hd.erase_addCell]
          rw [hρ, hρ', hc'.eq_of_fst_eq hd' (hcc'.trans hdd'.symm)]
      · rw [h.eq_sup ⟨i, hi⟩ ⟨k, hk⟩ (by rwa [e₃, e₂]), h'.eq_sup ⟨i, hi⟩ ⟨k, hk⟩ h₁, e₂, e₃]

/-- The local rules are symmetric: the reflection of an array satisfying the local rules of `σ`
satisfies those of `σ⁻¹`. -/
theorem IsRSKGrowth.inv (h : σ.IsRSKGrowth G) : σ⁻¹.IsRSKGrowth fun i k => G k i where
  zero_left := h.zero_right
  zero_right := h.zero_left
  eq_sup i k hne := by
    rw [sup_comm]
    exact h.eq_sup k i hne.symm
  exists_eq_addCell i k heq hne := by
    simpa only [heq] using h.exists_eq_addCell k i heq.symm (heq ▸ hne)
  eq_of_eq_of_eq i k h₁ h₂ hσ := h.eq_of_eq_of_eq k i h₂ h₁ fun hk => hσ (by simp [← hk])
  eq_addCell_of_apply_eq i k hσ := by
    obtain ⟨h₁, h₂, h₃⟩ := h.eq_addCell_of_apply_eq k i (by simp [← hσ])
    exact ⟨h₂, h₁, h₃⟩

/-- **Inverting a permutation reflects its growth diagram.** -/
@[simp]
theorem rskGrowth_inv (σ : Equiv.Perm (Fin n)) (i k : ℕ) :
    σ⁻¹.rskGrowth i k = σ.rskGrowth k i := by
  rw [← rskGrowth_min_left, ← rskGrowth_min_right, ← σ.rskGrowth_min_left, ← σ.rskGrowth_min_right]
  exact (σ.isRSKGrowth_rskGrowth.inv.eq_rskGrowth (min_le_right _ _) (min_le_right _ _)).symm

/-- **The words of a permutation and of its inverse have the same shape.** -/
@[simp↓]
theorem wordShape_ofFn_inv (σ : Equiv.Perm (Fin n)) :
    (ofFn ⇑σ⁻¹).wordShape = (ofFn σ).wordShape := by
  have h (τ : Equiv.Perm (Fin n)) : τ.rskGrowth n n = (ofFn τ).wordShape := by
    rw [rskGrowth_of_le_right _ _ le_rfl, take_of_length_le (by simp)]
  rw [← h, ← h, rskGrowth_inv]

end Equiv.Perm
