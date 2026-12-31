/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.DyckWord.Zeta
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Combinatorics.Enumerative.Composition
import TauCeti.Data.Finset.Sort
import TauCeti.Data.Fintype.Fin

/-!
# Touch compositions from bounce differences

The zeta map turns the touches of a Dyck path into the initial North steps of its
image. To recover the gaps between touches, insert a North step at the start of
the image and an East step at each possible cut in its initial ascent. The successive
drops in bounce form the original touch composition, in order.

We track individual bounce labels. At a zero-area row the cut determines whether
the label increases. At every positive level the bounce recursion leads to an earlier
row one level below, in the same touch block. Thus every row at or beyond the chosen
touch point gains one, and every earlier row keeps its label.

## References

* E. Carlsson and A. Mellit, *A proof of the shuffle conjecture*, arXiv:1508.06239v3,
  §2.4, Proposition 2.2.
-/

public section

namespace TauCeti.DyckArea

open Finset
open Tuple (standardize)

noncomputable section

variable {n : ℕ} (a : DyckArea n)

/-- The number of North steps before the first East step, zero on the empty path. -/
def initialRise : ℕ := #{j | a.coarea j = 0}

theorem initialRise_def : a.initialRise = #{j | a.coarea j = 0} := (rfl)

/-- The rows of the initial ascent are exactly those in column zero. -/
@[simp]
theorem lt_initialRise_iff (j : Fin n) : j.val < a.initialRise ↔ a.coarea j = 0 :=
  Fin.lt_card_filter_univ_iff_apply_of_imp _ fun _ _ h he =>
    Nat.eq_zero_of_le_zero ((a.coarea_monotone h).trans_eq he)

/-- A row of the original path starts a touch block exactly when its image lies
in the initial ascent of the zeta path. -/
@[simp]
theorem coarea_zeta_standardize_eq_zero_iff (j : Fin n) :
    a.zeta.coarea (standardize a j) = 0 ↔ a j = 0 := by
  rw [← bounceLabel_eq_zero_iff, bounceLabel_zeta_standardize]

/-- The initial ascent after zeta has one step for each original touch block. -/
@[simp]
theorem initialRise_zeta : a.zeta.initialRise = a.touchComposition.length := by
  rw [initialRise_def, length_touchComposition]
  symm
  exact card_equiv (standardize a) fun j => by simp

/-- For a path starting with `ℓ` North steps, replace these by `i + 1` North
steps, an East step and `ℓ - i` North steps. An index past `ℓ` is clamped to `ℓ`.
This gives the paths defining the transformed touch statistic. -/
def insertInitialPeak (i : ℕ) : DyckArea (n + 1) where
  toFun := Fin.cons 0 fun j => if j.val < min i a.initialRise then j.val + 1 else a j
  toFun_eq_zero' j hj := by rw [Fin.ext (b := 0) hj]; simp
  toFun_le_add_one' j k hjk := by
    cases k using Fin.cases with
    | zero => simp at hjk
    | succ k =>
      have h := a.apply_le k
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, Fin.val_succ, Fin.cons_zero, Fin.cons_succ] at *
        split <;> omega
      | succ j =>
        simp only [Fin.val_succ, Fin.cons_succ] at *
        have := a.apply_le_apply_add_one (i := j) (j := k) (by omega)
        split_ifs <;> omega

@[simp]
theorem insertInitialPeak_apply_succ (i : ℕ) (j : Fin n) :
    a.insertInitialPeak i j.succ = if j.val < min i a.initialRise then j.val + 1 else a j := by
  simp only [insertInitialPeak, coe_mk, Fin.cons_succ]

/-- At the cut the new East step shifts the remaining North steps one column right. -/
@[simp]
theorem coarea_insertInitialPeak_succ (i : ℕ) (j : Fin n) :
    (a.insertInitialPeak i).coarea j.succ =
      if j.val < min i a.initialRise then 0 else a.coarea j + 1 := by
  rw [coarea_def, insertInitialPeak_apply_succ, Fin.val_succ]
  have := a.apply_add_coarea j
  split <;> omega

/-- The new first ascent ends immediately after the chosen cut. -/
@[simp]
theorem initialRise_insertInitialPeak (i : ℕ) :
    (a.insertInitialPeak i).initialRise = min i a.initialRise + 1 := by
  have h : a.initialRise ≤ n := by
    rw [initialRise_def]
    exact (card_filter_le _ _).trans (by simp)
  rw [initialRise_def, Fin.card_filter_univ_succ']
  simp only [coarea_insertInitialPeak_succ, ite_eq_left_iff, Nat.succ_ne_zero,
    imp_false, not_not, Fin.card_filter_val_lt, min_eq_right ((min_le_right _ _).trans h)]
  simp [coarea_def, add_comm]

/-! ### The cut in diagonal reading order -/

-- On level zero the diagonal rank counts the preceding touch points.
private theorem rank_lt_iff_lt_sizeUpTo {j : Fin n} (hj : a j = 0) (i : ℕ) :
    (standardize a j).val < i ↔ j.val < a.touchComposition.sizeUpTo i := by
  have hr := (a.zeta.lt_initialRise_iff (standardize a j)).mpr
    ((a.coarea_zeta_standardize_eq_zero_iff j).mpr hj)
  rw [initialRise_zeta] at hr
  let r : Fin a.touchComposition.length := ⟨(standardize a j).val, hr⟩
  have he : a.touchComposition.boundary r.castSucc = j.castSucc := by
    rw [← Composition.orderEmbOfFin_boundaries, orderEmbOfFin_eq_iff]
    refine ⟨(a.castSucc_mem_touchComposition_boundaries j).mpr hj, ?_⟩
    rw [touchComposition_boundaries, filter_insert, ite_eq_right (Fin.le_last _).not_gt,
      filter_map, card_map]
    simp only [Function.comp_def, Fin.coe_castSuccEmb, Fin.castSucc_lt_castSucc_iff,
      filter_filter, Fin.val_castSucc, r]
    rw [← Fin.card_Iio (standardize a j)]
    refine card_equiv (standardize a) fun k => ?_
    simp [Tuple.standardize_lt_standardize_iff, Prod.Lex.toLex_lt_toLex, hj]
  have e : a.touchComposition.sizeUpTo (standardize a j) = j.val := by
    simpa only [Composition.val_boundary, Fin.val_castSucc, r] using congrArg Fin.val he
  have hi := (a.touchComposition.val_index_eq_iff j (standardize a j)).mpr
    ⟨e.le, e.ge.trans_lt (a.touchComposition.sizeUpTo_strict_mono hr)⟩
  rw [← hi, Composition.index_lt_iff]

-- In the bounce recursion the predecessor of a positive row is on the same
-- side of every cut. A touch between them would force a later visit to the
-- preceding level, contradicting the column of the transformed row.
private theorem cut_le_prev_iff {k j : Fin n}
    (hc : a.zeta.coarea (standardize a j) = (standardize a k).val + 1) (i : ℕ) :
    a.touchComposition.sizeUpTo i ≤ k.val ↔ a.touchComposition.sizeUpTo i ≤ j.val := by
  have he := a.zeta.bounceLabel_eq_succ hc
  simp only [bounceLabel_zeta_standardize] at he
  have hkj : k < j := by
    have := (a.lt_coarea_zeta_iff k j).mp (by omega)
    omega
  refine ⟨fun h => h.trans (Fin.le_def.mp hkj.le), fun h => ?_⟩
  let x : Fin n := ⟨a.touchComposition.sizeUpTo i, h.trans_lt j.isLt⟩
  have hx : a x = 0 := (a.castSucc_mem_touchComposition_boundaries x).mp
    (a.touchComposition.mem_boundaries_iff.mpr ⟨i, rfl⟩)
  have hxj : x < j := (Fin.le_def.mpr h).lt_of_ne (by intro e; rw [e] at hx; omega)
  obtain ⟨l, hxl, hlj, hl⟩ := a.exists_level_between (k := a k) hxj (by omega) (by omega)
  have hb := (a.lt_coarea_zeta_iff l j).mpr (.inr ⟨by omega, hlj⟩)
  have hn : ¬standardize a k < standardize a l := by omega
  rw [Tuple.standardize_lt_standardize_iff, Prod.Lex.toLex_lt_toLex] at hn
  exact Fin.le_def.mp (hxl.trans (le_of_not_gt fun hkl => hn (.inr ⟨hl.symm, hkl⟩)))

/-- After inserting at cut `i` in the zeta path, the bounce label of the row
corresponding to `j` increases by one precisely from the `i`-th touch point onward. -/
theorem bounceLabel_insertInitialPeak_zeta (i : ℕ) (j : Fin n) :
    (a.zeta.insertInitialPeak i).bounceLabel (standardize a j).succ =
      a j + if a.touchComposition.sizeUpTo i ≤ j.val then 1 else 0 := by
  have hc := a.zeta.coarea_insertInitialPeak_succ i (standardize a j)
  simp only [lt_min_iff, lt_initialRise_iff, coarea_zeta_standardize_eq_zero_iff] at hc
  by_cases hj : a j = 0
  · simp only [a.rank_lt_iff_lt_sizeUpTo hj, hj, and_true,
      (a.coarea_zeta_standardize_eq_zero_iff j).mpr hj] at hc
    rcases lt_or_ge j.val (a.touchComposition.sizeUpTo i) with h | h
    · rw [ite_eq_left h] at hc
      rw [bounceLabel_eq_zero _ hc, hj, ite_eq_right h.not_ge]
    · rw [ite_eq_right h.not_gt] at hc
      rw [bounceLabel_eq_succ _ (i := 0) hc, bounceLabel_zero, hj, ite_eq_left h]
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero
    ((a.coarea_zeta_standardize_eq_zero_iff j).not.mpr hj)
  have hrn : r < n := by have := a.zeta.apply_add_coarea (standardize a j); omega
  obtain ⟨k, hk⟩ := (standardize a).surjective ⟨r, hrn⟩
  have he : a.zeta.coarea (standardize a j) = (standardize a k).val + 1 := by
    rw [hk]; exact hr
  have hl := a.zeta.bounceLabel_eq_succ he
  simp only [bounceLabel_zeta_standardize] at hl
  rw [ite_eq_right (fun h => hj h.2), he, ← Fin.val_succ] at hc
  rw [bounceLabel_eq_succ _ hc, bounceLabel_insertInitialPeak_zeta i k, hl]
  simp only [a.cut_le_prev_iff he]
  omega
termination_by a j
decreasing_by simp only [bounceLabel_zeta_standardize] at hl; omega

/-- The bounce at cut `i` of the zeta path is the original area plus the
total size of the blocks remaining after the first `i` touches. -/
theorem bounce_insertInitialPeak_zeta (i : ℕ) :
    (a.zeta.insertInitialPeak i).bounce =
      a.area + (n - a.touchComposition.sizeUpTo i) := by
  rw [bounce_def, Fin.sum_univ_succ, ← Equiv.sum_comp (standardize a)]
  simp only [bounceLabel_insertInitialPeak_zeta, bounceLabel_zero, zero_add, sum_add_distrib,
    area_def, ← card_filter, Fin.card_filter_le_val]

/-! ### The transformed touch composition -/

private def bounceDifferences : List ℕ :=
  List.ofFn fun i : Fin a.initialRise =>
    (a.insertInitialPeak i).bounce - (a.insertInitialPeak (i.val + 1)).bounce

private theorem bounceDifferences_zeta :
    a.zeta.bounceDifferences = a.touchComposition.blocks := by
  rw [bounceDifferences, List.ofFn_congr a.initialRise_zeta, ← Composition.ofFn_blocksFun]
  apply congrArg List.ofFn
  funext i
  simp only [Fin.val_cast, bounce_insertInitialPeak_zeta]
  have := a.touchComposition.sizeUpTo_le (i.val + 1)
  have := a.touchComposition.sizeUpTo_succ' i
  omega

/-- The transformed touch composition of Carlsson and Mellit. Its parts are the
successive differences in bounce as the inserted East step moves up the initial
ascent. For the empty path the list of parts is empty. -/
def bounceTouchComposition : Composition n where
  blocks := a.bounceDifferences
  blocks_pos := by
    obtain ⟨b, rfl⟩ := (zetaEquiv n).surjective a
    rw [zetaEquiv_apply, bounceDifferences_zeta]
    exact b.touchComposition.blocks_pos
  blocks_sum := by
    obtain ⟨b, rfl⟩ := (zetaEquiv n).surjective a
    rw [zetaEquiv_apply, bounceDifferences_zeta, Composition.blocks_sum]

theorem blocks_bounceTouchComposition :
    a.bounceTouchComposition.blocks = List.ofFn fun i : Fin a.initialRise =>
      (a.insertInitialPeak i).bounce - (a.insertInitialPeak (i.val + 1)).bounce := (rfl)

/-- The part at position `i` is the drop in bounce across the corresponding North step. -/
@[simp]
theorem blocksFun_bounceTouchComposition (i : Fin a.bounceTouchComposition.length) :
    a.bounceTouchComposition.blocksFun i =
      (a.insertInitialPeak i).bounce - (a.insertInitialPeak (i.val + 1)).bounce := by
  simp only [Composition.blocksFun, List.get_eq_getElem, blocks_bounceTouchComposition,
    List.getElem_ofFn]

/-- The transformed composition has one part per initial North step. -/
@[simp]
theorem length_bounceTouchComposition :
    a.bounceTouchComposition.length = a.initialRise := by
  rw [← Composition.blocks_length, blocks_bounceTouchComposition, List.length_ofFn]

/-- Carlsson–Mellit Proposition 2.2. Zeta transforms the touch composition into
the successive bounce differences, preserving the order of the parts. -/
@[simp]
theorem bounceTouchComposition_zeta :
    a.zeta.bounceTouchComposition = a.touchComposition := by
  apply Composition.ext
  simp only [bounceTouchComposition, bounceDifferences_zeta]

/-- At any cut the excess bounce equals the sum of the remaining parts of
the transformed composition. -/
theorem bounce_insertInitialPeak (i : ℕ) :
    (a.insertInitialPeak i).bounce =
      a.bounce + (n - a.bounceTouchComposition.sizeUpTo i) := by
  obtain ⟨b, rfl⟩ := (zetaEquiv n).surjective a
  rw [zetaEquiv_apply, bounce_insertInitialPeak_zeta, bounce_zeta, bounceTouchComposition_zeta]

end

end TauCeti.DyckArea
