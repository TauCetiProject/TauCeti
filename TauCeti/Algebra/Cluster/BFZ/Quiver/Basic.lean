/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BFZ.Quiver.Elementary

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Cast.Field
import Mathlib.Tactic.Ring

/-!
# The BFZ double-word weighted ice quiver `Q(w)`

This module establishes closed-form formulas for the matrix entries of `w.bfzFrozenQuiver`,
proves integrality of every non-extremal row and column (`List.isIntegralAt_bfzFrozenQuiver`),
and defines the BFZ weighted ice quiver `List.bfzQuiver` (`Q(w)`) by defrosting
`w.BFZMutable`. It also proves the closed-form entry formulas `List.bfzQuiver_matrix_same_color`
and `List.bfzQuiver_matrix_diff_color` and functoriality under index bijections
(`List.bfzQuiver_reindex`).
-/

public section

namespace List

open TauCeti

section ClosedFormAndDefrost

variable {I : Type*} [DecidableEq I]

private theorem two_dvd_add_of_pm_one {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (2 : ℤ) ∣ a + b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem two_dvd_bfzCross_aux {L H x y : ℕ} (hLH : L ≤ H) (hxy : x < y)
    (hLx : L ≠ x + 1) (hLy : L ≠ y + 1) (hHx : H ≠ x) (hHy : H ≠ y)
    {s₁ s₂ s₃ s₄ : ℤ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hs₃ : s₃ = 1 ∨ s₃ = -1) (hs₄ : s₄ = 1 ∨ s₄ = -1) :
    (2 : ℤ) ∣ (if L ≤ x ∧ x < H then s₁ else 0) + (if L ≤ y ∧ y < H then s₂ else 0) +
      (if x + 1 < L ∧ L ≤ y then s₃ else 0) + (if x < H ∧ H < y then s₄ else 0) := by
  by_cases h1 : L ≤ x ∧ x < H <;> by_cases h2 : L ≤ y ∧ y < H <;>
    by_cases h3 : x + 1 < L ∧ L ≤ y <;> by_cases h4 : x < H ∧ H < y
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, ite_eq_right h4, add_zero, add_zero]
    exact two_dvd_add_of_pm_one hs₁ hs₂
  · exfalso; omega
  · exfalso; omega
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, add_zero, add_zero]
    exact two_dvd_add_of_pm_one hs₁ hs₄
  · exfalso; omega
  · exfalso; omega
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h4, zero_add, add_zero]
    exact two_dvd_add_of_pm_one hs₂ hs₃
  · exfalso; omega
  · exfalso; omega
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_left h4, zero_add, zero_add]
    exact two_dvd_add_of_pm_one hs₃ hs₄
  · exfalso; omega
  · exfalso; omega
  · simp [h1, h2, h3, h4]

private theorem bfzFactorEmb_inr_ne_inl (w : List (I ⊕ I)) (m : Fin w.length) (a : I) :
    w.bfzFactorEmb m (.inr ()) ≠ w.bfzFactorEmb m (.inl a) :=
  (w.bfzFactorEmb m).injective.ne Sum.inr_ne_inl

private theorem bfzColorPos_congr {w : List (I ⊕ I)} {a b : I} (hab : a = b)
    {i : Fin (w.bfzColorCount a)} {j : Fin (w.bfzColorCount b)} (hij : (i : ℕ) = (j : ℕ)) :
    w.bfzColorPos a i = w.bfzColorPos b j := by
  subst hab; exact congrArg (w.bfzColorPos a) (Fin.ext hij)

private theorem fullMatrix_bfzFrozenQuiver_summand_same_color (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    {u v : w.BFZVertex} (hc : u.fst = v.fst) (m : Fin w.length) :
    (bfzElementaryMatrix A w[m]).extendByZero (w.bfzFactorEmb m) (w.bfzFactorEmb m) u v =
      if Sum.elim id id w[m] = v.fst ∧ w.bfzFactorEmb m (.inr ()) = v ∧
          w.bfzFactorEmb m (.inl v.fst) = u then
        (if w[m].isLeft then 1 else -1 : ℚ)
      else if Sum.elim id id w[m] = v.fst ∧ w.bfzFactorEmb m (.inl v.fst) = v ∧
          w.bfzFactorEmb m (.inr ()) = u then
        -(if w[m].isLeft then 1 else -1 : ℚ)
      else 0 := by
  by_cases hu : u ∈ Set.range (w.bfzFactorEmb m)
  · obtain ⟨u₀, hu₀⟩ := hu
    by_cases hv : v ∈ Set.range (w.bfzFactorEmb m)
    · obtain ⟨v₀, hv₀⟩ := hv
      rw [← hu₀, ← hv₀, Matrix.extendByZero_apply]
      rcases u₀ with a | ⟨⟨⟩⟩ <;> rcases v₀ with b | ⟨⟨⟩⟩
      · have ha : a = v.fst := (congrArg Sigma.fst hu₀).trans hc
        have hb : b = v.fst := congrArg Sigma.fst hv₀
        subst ha hb
        by_cases hm : Sum.elim id id w[m] = v.fst
        · rw [show bfzElementaryMatrix A w[m] (.inl v.fst) (.inl v.fst) = 0 by
              rw [← hm, bfzElementaryMatrix_inl_self_inl_self]]
          simp [w.bfzFactorEmb_inr_ne_inl m v.fst]
        · rw [bfzElementaryMatrix_inl_inl_of_ne A w[m] (Ne.symm hm) (Ne.symm hm)]
          simp only [Fin.getElem_fin] at hm ⊢
          simp [hm]
      · have ha : a = v.fst := (congrArg Sigma.fst hu₀).trans hc
        have hm : Sum.elim id id w[m] = v.fst := congrArg Sigma.fst hv₀
        subst ha
        rw [show bfzElementaryMatrix A w[m] (.inl v.fst) (.inr ()) =
              if w[m].isLeft then 1 else -1 by rw [← hm, bfzElementaryMatrix_inl_self_inr]]
        simp only [Fin.getElem_fin] at hm ⊢
        simp [hm]
      · have hb : b = v.fst := congrArg Sigma.fst hv₀
        have hm : Sum.elim id id w[m] = v.fst := (congrArg Sigma.fst hu₀).trans hc
        subst hb
        rw [show bfzElementaryMatrix A w[m] (.inr ()) (.inl v.fst) =
              -(if w[m].isLeft then 1 else -1 : ℚ) by
            rw [← hm, bfzElementaryMatrix_inr_inl_self]]
        simp only [Fin.getElem_fin] at hm ⊢
        simp [hm, (w.bfzFactorEmb_inr_ne_inl m v.fst).symm]
      · rw [bfzElementaryMatrix_inr_inr]
        simp
    · rw [Matrix.extendByZero_apply_of_notMem_range_right _ _ _ _ hv]
      have h1 : w.bfzFactorEmb m (.inr ()) ≠ v := fun h ↦ hv ⟨.inr (), h⟩
      have h2 : w.bfzFactorEmb m (.inl v.fst) ≠ v := fun h ↦ hv ⟨.inl v.fst, h⟩
      simp [h1, h2]
  · rw [Matrix.extendByZero_apply_of_notMem_range_left _ _ _ hu]
    have h1 : w.bfzFactorEmb m (.inl v.fst) ≠ u := fun h ↦ hu ⟨.inl v.fst, h⟩
    have h2 : w.bfzFactorEmb m (.inr ()) ≠ u := fun h ↦ hu ⟨.inr (), h⟩
    simp [h1, h2]

private theorem bfzFactorEmb_inl_ne_and_inr_ne_same_color (w : List (I ⊕ I))
    {u : w.BFZVertex} {v : w.BFZMutable} (hc : u.fst = v.val.fst)
    (h1 : (v.val.snd : ℕ) = (u.snd : ℕ) + 1) (m : Fin w.length) :
    ¬ (w.bfzFactorEmb m (.inl v.val.fst) = v.val ∧ w.bfzFactorEmb m (.inr ()) = u) := by
  rintro ⟨hv_in, hu_in⟩
  have _hlo := (bfzFactorEmb_inr_eq_iff w m u).mp hu_in
  have hhi := (bfzFactorEmb_inl_eq_iff w m v.val.fst v.val).mp hv_in
  have hlo_v : (w.bfzColorPos v.val.fst
      ⟨(v.val.snd : ℕ) - 1, by have := v.property.2; omega⟩ : ℕ) + 1 ≤ (m : ℕ) := by
    simpa [bfzIntervalLo, v.property.1] using hhi.2.1
  have hlo_u : w.bfzIntervalLo u ≤ (w.bfzColorPos v.val.fst
      ⟨(v.val.snd : ℕ) - 1, by have := v.property.2; omega⟩ : ℕ) := by
    unfold bfzIntervalLo
    split_ifs with hu0
    · refine Nat.succ_le_of_lt ?_
      rw [bfzColorPos_congr hc (j := ⟨(u.snd : ℕ) - 1, by have := v.property.2; omega⟩) rfl]
      exact bfzColorPos_strictMono w v.val.fst (Fin.mk_lt_mk.mpr (by omega))
    · exact Nat.zero_le _
  omega

private theorem fullMatrix_bfzFrozenQuiver_same_color_succ (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    {u : w.BFZVertex} {v : w.BFZMutable} (hc : u.fst = v.val.fst)
    (h1 : (v.val.snd : ℕ) = (u.snd : ℕ) + 1) :
    (w.bfzFrozenQuiver A s hs hA).fullMatrix u v.val =
      (if w[w.bfzColorPos v.val.fst ⟨u.snd, by have := v.property.2; omega⟩].isLeft
        then 1 else -1 : ℚ) := by
  have hu_lt : (u.snd : ℕ) < w.bfzColorCount v.val.fst := by have := v.property.2; omega
  set m₀ := w.bfzColorPos v.val.fst ⟨u.snd, hu_lt⟩
  rw [fullMatrix_bfzFrozenQuiver, Matrix.sum_apply]
  simp_rw [fullMatrix_bfzFrozenQuiver_summand_same_color w A hc]
  rw [Finset.sum_eq_single m₀]
  · have hm₀ : Sum.elim id id w[m₀] = v.val.fst := w.bfzColorPos_color _ _
    have hv_eq : w.bfzFactorEmb m₀ (.inr ()) = v.val :=
      (bfzFactorEmb_inr_eq_iff w m₀ v.val).mpr ⟨v.property.1, by simp [bfzIntervalLo, m₀, h1]⟩
    have hu_eq : w.bfzFactorEmb m₀ (.inl v.val.fst) = u :=
      (bfzFactorEmb_inl_eq_iff w m₀ v.val.fst u).mpr ⟨hc.symm,
        (bfzColorCount_take_eq_iff w u m₀ m₀.isLt.le).mp
          ((congrArg (fun c : I ↦ (w.take m₀).bfzColorCount c) hc).trans
            (w.bfzColorCount_take_bfzColorPos _ _))⟩
    simp only [Fin.getElem_fin] at hm₀ ⊢
    simp [m₀, hm₀, hv_eq, hu_eq]
  · intro m _ hm
    have hne1 : w.bfzFactorEmb m (.inr ()) ≠ v.val := fun h ↦ by
      have hlo := (bfzFactorEmb_inr_eq_iff w m v.val).mp h
      simp only [bfzIntervalLo, v.property.1, ↓reduceDIte] at hlo
      have hpos : w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1, by have := v.property.2; omega⟩ =
          m₀ := bfzColorPos_congr rfl (by dsimp; omega)
      have := hlo.2
      exact hm (Fin.ext (by rw [← hpos]; omega))
    simp [hne1, bfzFactorEmb_inl_ne_and_inr_ne_same_color w hc h1 m]
  · simp

private theorem fullMatrix_bfzFrozenQuiver_same_color_pred (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    {u : w.BFZVertex} {v : w.BFZMutable} (hc : u.fst = v.val.fst)
    (h2 : (u.snd : ℕ) = (v.val.snd : ℕ) + 1) :
    (w.bfzFrozenQuiver A s hs hA).fullMatrix u v.val =
      -(if w[w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩].isLeft then 1 else -1 : ℚ) := by
  set m₀ := w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩
  rw [fullMatrix_bfzFrozenQuiver, Matrix.sum_apply]
  simp_rw [fullMatrix_bfzFrozenQuiver_summand_same_color w A hc]
  rw [Finset.sum_eq_single m₀]
  · have hm₀ : Sum.elim id id w[m₀] = v.val.fst := w.bfzColorPos_color _ _
    have hv_eq : w.bfzFactorEmb m₀ (.inl v.val.fst) = v.val :=
      (bfzFactorEmb_inl_eq_iff w m₀ v.val.fst v.val).mpr ⟨rfl,
        (bfzColorCount_take_eq_iff w v.val m₀ m₀.isLt.le).mp (w.bfzColorCount_take_bfzColorPos _ _)⟩
    have hu_eq : w.bfzFactorEmb m₀ (.inr ()) = u :=
      (bfzFactorEmb_inr_eq_iff w m₀ u).mpr ⟨by omega, by
        have hu0 : 0 < (u.snd : ℕ) := by omega
        have hpos_eq : w.bfzColorPos u.fst ⟨(u.snd : ℕ) - 1, by omega⟩ = m₀ :=
          bfzColorPos_congr hc (by dsimp; omega)
        simp [bfzIntervalLo, hu0, hpos_eq]⟩
    have huv_ne : u ≠ v.val := hu_eq ▸ hv_eq ▸ w.bfzFactorEmb_inr_ne_inl m₀ v.val.fst
    simp only [Fin.getElem_fin] at hm₀ ⊢
    simp [m₀, hm₀, hv_eq, hu_eq, huv_ne]
  · intro m _ hm
    have hne1 : ¬ (Sum.elim id id w[m] = v.val.fst ∧ w.bfzFactorEmb m (.inr ()) = v.val ∧
        w.bfzFactorEmb m (.inl v.val.fst) = u) := by
      rintro ⟨_, hv_in, hu_in⟩
      have hlo := (bfzFactorEmb_inr_eq_iff w m v.val).mp hv_in
      have hinl := (bfzFactorEmb_inl_eq_iff w m v.val.fst u).mp hu_in
      simp only [bfzIntervalLo, v.property.1, ↓reduceDIte] at hlo
      have hpos_eq : w.bfzColorPos u.fst ⟨(u.snd : ℕ) - 1, by omega⟩ = m₀ :=
        bfzColorPos_congr hc (by dsimp; omega)
      have hle_u : (m₀ : ℕ) + 1 ≤ w.bfzIntervalLo u := by
        simp [bfzIntervalLo, show 0 < (u.snd : ℕ) by omega, hpos_eq]
      have hpos_lt : (w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1,
          by have := v.property.2; omega⟩ : ℕ) < m₀ :=
        bfzColorPos_strictMono w v.val.fst (Fin.mk_lt_mk.mpr (by have := v.property.1; omega))
      have := hlo.2
      omega
    have hne2 : ¬ (Sum.elim id id w[m] = v.val.fst ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val ∧
        w.bfzFactorEmb m (.inr ()) = u) := by
      rintro ⟨hmc, hv_in, _⟩
      obtain ⟨_, hpos⟩ := bfzFactorEmb_inl_eq_and_color w hmc hv_in
      dsimp only [m₀] at hm
      exact hm (hpos.trans (bfzColorPos_congr rfl rfl))
    simp only [Fin.getElem_fin] at hne1 hne2 ⊢
    simp [hne1, hne2]
  · simp

private theorem fullMatrix_bfzFrozenQuiver_same_color_other (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    {u : w.BFZVertex} {v : w.BFZMutable} (hc : u.fst = v.val.fst)
    (h1 : (v.val.snd : ℕ) ≠ (u.snd : ℕ) + 1) (h2 : (u.snd : ℕ) ≠ (v.val.snd : ℕ) + 1) :
    (w.bfzFrozenQuiver A s hs hA).fullMatrix u v.val = 0 := by
  rw [fullMatrix_bfzFrozenQuiver, Matrix.sum_apply]
  simp_rw [fullMatrix_bfzFrozenQuiver_summand_same_color w A hc]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hne1 : ¬ (Sum.elim id id w[m] = v.val.fst ∧ w.bfzFactorEmb m (.inr ()) = v.val ∧
      w.bfzFactorEmb m (.inl v.val.fst) = u) := by
    rintro ⟨_, hv_in, hu_in⟩
    have hlo := (bfzFactorEmb_inr_eq_iff w m v.val).mp hv_in
    have hhi := (bfzFactorEmb_inl_eq_iff w m v.val.fst u).mp hu_in
    have hpos : m = w.bfzColorPos v.val.fst
        ⟨(v.val.snd : ℕ) - 1, by have := v.property.2; omega⟩ := by
      apply Fin.ext
      simp only [bfzIntervalLo, v.property.1, ↓reduceDIte] at hlo
      have := hlo.2; omega
    have hsnd1 : (w.take m).bfzColorCount v.val.fst = (v.val.snd : ℕ) - 1 := by
      rw [hpos]; exact w.bfzColorCount_take_bfzColorPos _ _
    have hsnd2 : (w.take m).bfzColorCount v.val.fst = u.snd :=
      (congrArg (fun c : I ↦ (w.take m).bfzColorCount c) hc).symm.trans
        ((bfzColorCount_take_eq_iff w u m m.isLt.le).mpr hhi.2)
    have := v.property.1
    omega
  have hne2 : ¬ (Sum.elim id id w[m] = v.val.fst ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val ∧
      w.bfzFactorEmb m (.inr ()) = u) := by
    rintro ⟨hmc, hv_in, hu_in⟩
    have hlo := (bfzFactorEmb_inr_eq_iff w m u).mp hu_in
    obtain ⟨_, hpos⟩ := bfzFactorEmb_inl_eq_and_color w hmc hv_in
    have hpos' : m = w.bfzColorPos u.fst ⟨(u.snd : ℕ) - 1, by omega⟩ := by
      apply Fin.ext
      simp only [bfzIntervalLo, hlo.1, ↓reduceDIte] at hlo
      have := hlo.2; omega
    have hsnd1 : (w.take m).bfzColorCount u.fst = (u.snd : ℕ) - 1 := by
      rw [hpos']; exact w.bfzColorCount_take_bfzColorPos _ _
    have hsnd2 : (w.take m).bfzColorCount v.val.fst = v.val.snd := by
      rw [hpos]; exact w.bfzColorCount_take_bfzColorPos _ _
    have hsnd1' : (w.take m).bfzColorCount v.val.fst = (u.snd : ℕ) - 1 :=
      (congrArg (fun c : I ↦ (w.take m).bfzColorCount c) hc).symm.trans hsnd1
    omega
  simp only [Fin.getElem_fin] at hne1 hne2 ⊢
  simp [hne1, hne2]

private theorem fullMatrix_bfzFrozenQuiver_same_color (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    {u : w.BFZVertex} {v : w.BFZMutable} (hc : u.fst = v.val.fst) :
    (w.bfzFrozenQuiver A s hs hA).fullMatrix u v.val =
      if _h1 : (v.val.snd : ℕ) = (u.snd : ℕ) + 1 then
        (if w[w.bfzColorPos v.val.fst ⟨u.snd, by
            have := v.property.2; omega⟩].isLeft then 1 else -1 : ℚ)
      else if _h2 : (u.snd : ℕ) = (v.val.snd : ℕ) + 1 then
        -(if w[w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩].isLeft then 1 else -1 : ℚ)
      else 0 := by
  by_cases h1 : (v.val.snd : ℕ) = (u.snd : ℕ) + 1
  · rw [dite_eq_left h1]
    exact fullMatrix_bfzFrozenQuiver_same_color_succ w A s hs hA hc h1
  · by_cases h2 : (u.snd : ℕ) = (v.val.snd : ℕ) + 1
    · rw [dite_eq_right h1, dite_eq_left h2]
      exact fullMatrix_bfzFrozenQuiver_same_color_pred w A s hs hA hc h2
    · rw [dite_eq_right h1, dite_eq_right h2]
      exact fullMatrix_bfzFrozenQuiver_same_color_other w A s hs hA hc h1 h2

private noncomputable def bfzCrossNum (w : List (I ⊕ I)) (u : w.BFZVertex)
    (v : w.BFZMutable) : ℤ :=
  let L := w.bfzIntervalLo u
  let H := w.bfzIntervalHi u
  let mLo := w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1, by have := v.property.2; omega⟩
  let mHi := w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩
  let x := (mLo : ℕ)
  let y := (mHi : ℕ)
  let t₁ : ℤ := if L ≤ x ∧ x < H then (if w[mLo].isLeft then 1 else -1) else 0
  let t₂ : ℤ := if L ≤ y ∧ y < H then -(if w[mHi].isLeft then 1 else -1) else 0
  let t₃ : ℤ := if h : 0 < (u.snd : ℕ) then
    if x + 1 < L ∧ L ≤ y then
      -(if w[w.bfzColorPos u.fst ⟨(u.snd : ℕ) - 1, by omega⟩].isLeft then 1 else -1)
    else 0 else 0
  let t₄ : ℤ := if h : (u.snd : ℕ) < w.bfzColorCount u.fst then
    if x < H ∧ H < y then
      (if w[w.bfzColorPos u.fst ⟨u.snd, h⟩].isLeft then 1 else -1)
    else 0 else 0
  t₁ + t₂ + t₃ + t₄

private theorem two_dvd_bfzCrossNum (w : List (I ⊕ I)) {u : w.BFZVertex}
    {v : w.BFZMutable} (huv : u.fst ≠ v.val.fst) :
    (2 : ℤ) ∣ bfzCrossNum w u v := by
  unfold bfzCrossNum
  dsimp only
  set L := w.bfzIntervalLo u
  set H := w.bfzIntervalHi u
  set mLo := w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1, by have := v.property.2; omega⟩
  set mHi := w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩
  set x := (mLo : ℕ)
  set y := (mHi : ℕ)
  have hxy : x < y := bfzColorPos_strictMono w v.val.fst (Fin.mk_lt_mk.mpr (by
    have := v.property.1; omega))
  have hLx := bfzIntervalLo_ne_bfzColorPos_add_one w huv ⟨(v.val.snd : ℕ) - 1, by
    have := v.property.2; omega⟩
  have hLy := bfzIntervalLo_ne_bfzColorPos_add_one w huv ⟨v.val.snd, v.property.2⟩
  have hHx := bfzIntervalHi_ne_bfzColorPos w huv ⟨(v.val.snd : ℕ) - 1, by
    have := v.property.2; omega⟩
  have hHy := bfzIntervalHi_ne_bfzColorPos w huv ⟨v.val.snd, v.property.2⟩
  set s₁ : ℤ := if w[mLo].isLeft then 1 else -1
  set s₂ : ℤ := -(if w[mHi].isLeft then 1 else -1)
  set s₃ : ℤ := if h : 0 < (u.snd : ℕ) then
    -(if w[w.bfzColorPos u.fst ⟨(u.snd : ℕ) - 1, by omega⟩].isLeft then 1 else -1) else 1
  set s₄ : ℤ := if h : (u.snd : ℕ) < w.bfzColorCount u.fst then
    (if w[w.bfzColorPos u.fst ⟨u.snd, h⟩].isLeft then 1 else -1) else 1
  have hs₁ : s₁ = 1 ∨ s₁ = -1 := by dsimp [s₁]; split_ifs <;> simp
  have hs₂ : s₂ = 1 ∨ s₂ = -1 := by dsimp [s₂]; split_ifs <;> simp
  have hs₃ : s₃ = 1 ∨ s₃ = -1 := by dsimp [s₃]; split_ifs <;> simp
  have hs₄ : s₄ = 1 ∨ s₄ = -1 := by dsimp [s₄]; split_ifs <;> simp
  have hdvd := two_dvd_bfzCross_aux (w.bfzIntervalLo_le_bfzIntervalHi u)
    hxy hLx hLy hHx hHy hs₁ hs₂ hs₃ hs₄
  have ht₃ : (if h : 0 < (u.snd : ℕ) then if x + 1 < L ∧ L ≤ y then
      -(if w[w.bfzColorPos u.fst ⟨(u.snd : ℕ) - 1, by omega⟩].isLeft then 1 else -1 : ℤ)
      else 0 else 0) = if x + 1 < L ∧ L ≤ y then s₃ else 0 := by
    by_cases h0 : 0 < (u.snd : ℕ)
    · simp [s₃, h0]
    · have hL0 : L = 0 := by simp [L, bfzIntervalLo, h0]
      simp [h0, show ¬ (x + 1 < L ∧ L ≤ y) by omega]
  have ht₄ : (if h : (u.snd : ℕ) < w.bfzColorCount u.fst then if x < H ∧ H < y then
      (if w[w.bfzColorPos u.fst ⟨u.snd, h⟩].isLeft then 1 else -1 : ℤ) else 0 else 0) =
      if x < H ∧ H < y then s₄ else 0 := by
    by_cases hlt : (u.snd : ℕ) < w.bfzColorCount u.fst
    · simp [s₄, hlt]
    · have hH : H = w.length := by simp [H, bfzIntervalHi, hlt]
      simp [hlt, show ¬ (x < H ∧ H < y) by have := mHi.isLt; omega]
  rw [ht₃, ht₄]
  exact hdvd

private theorem fullMatrix_bfzFrozenQuiver_summand_diff_color_inl_inl (w : List (I ⊕ I))
    (A : Matrix I I ℤ) {u : w.BFZVertex} {v : w.BFZMutable} (huv : u.fst ≠ v.val.fst)
    (m : Fin w.length) (hu₀ : w.bfzFactorEmb m (.inl u.fst) = u)
    (hv₀ : w.bfzFactorEmb m (.inl v.val.fst) = v.val) :
    bfzElementaryMatrix A w[m] (.inl u.fst) (.inl v.val.fst) =
      (if Sum.elim id id w[m] = v.val.fst then
        if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inr ()) = v.val then
          ((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          -((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else 0
      else if Sum.elim id id w[m] = u.fst then
        if w.bfzFactorEmb m (.inr ()) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          -((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          ((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else 0
      else 0) := by
  by_cases hmv : Sum.elim id id w[m] = v.val.fst
  · rw [show bfzElementaryMatrix A w[m] (.inl u.fst) (.inl v.val.fst) =
          -((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst by
        rw [← hmv, bfzElementaryMatrix_inl_inl_self_of_ne A w[m] (hmv.symm ▸ huv)]]
    simp only [Fin.getElem_fin] at hmv ⊢
    simp [hmv, hu₀, hv₀, hv₀ ▸ w.bfzFactorEmb_inr_ne_inl m v.val.fst]
  · by_cases hmu : Sum.elim id id w[m] = u.fst
    · rw [show bfzElementaryMatrix A w[m] (.inl u.fst) (.inl v.val.fst) =
            ((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst by
          rw [← hmu, bfzElementaryMatrix_inl_self_inl_of_ne A w[m] (hmu.symm ▸ huv.symm)]]
      simp only [Fin.getElem_fin] at hmv hmu ⊢
      simp [hmu, huv, hu₀, hv₀, hu₀ ▸ w.bfzFactorEmb_inr_ne_inl m u.fst]
    · rw [bfzElementaryMatrix_inl_inl_of_ne A w[m] (Ne.symm hmu) (Ne.symm hmv)]
      simp only [Fin.getElem_fin] at hmv hmu ⊢
      simp [hmv, hmu]

private theorem fullMatrix_bfzFrozenQuiver_summand_diff_color (w : List (I ⊕ I))
    (A : Matrix I I ℤ) {u : w.BFZVertex} {v : w.BFZMutable} (huv : u.fst ≠ v.val.fst)
    (m : Fin w.length) :
    (bfzElementaryMatrix A w[m]).extendByZero (w.bfzFactorEmb m) (w.bfzFactorEmb m) u v.val =
      (if Sum.elim id id w[m] = v.val.fst then
        if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inr ()) = v.val then
          ((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          -((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else 0
      else if Sum.elim id id w[m] = u.fst then
        if w.bfzFactorEmb m (.inr ()) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          -((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          ((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else 0
      else 0) := by
  by_cases hu : u ∈ Set.range (w.bfzFactorEmb m)
  · obtain ⟨u₀, hu₀⟩ := hu
    by_cases hv : v.val ∈ Set.range (w.bfzFactorEmb m)
    · obtain ⟨v₀, hv₀⟩ := hv
      rw [show (bfzElementaryMatrix A w[m]).extendByZero (w.bfzFactorEmb m) (w.bfzFactorEmb m)
          u v.val = bfzElementaryMatrix A w[m] u₀ v₀ by
        rw [← hu₀, ← hv₀, Matrix.extendByZero_apply]]
      rcases u₀ with a | ⟨⟨⟩⟩ <;> rcases v₀ with b | ⟨⟨⟩⟩
      · have ha : a = u.fst := congrArg Sigma.fst hu₀
        have hb : b = v.val.fst := congrArg Sigma.fst hv₀
        subst ha hb
        exact fullMatrix_bfzFrozenQuiver_summand_diff_color_inl_inl w A huv m hu₀ hv₀
      · have ha : a = u.fst := congrArg Sigma.fst hu₀
        have hmv : Sum.elim id id w[m] = v.val.fst := congrArg Sigma.fst hv₀
        subst ha
        rw [show bfzElementaryMatrix A w[m] (.inl u.fst) (.inr ()) =
              ((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst by
            rw [← hmv, bfzElementaryMatrix_inl_inr_of_ne A w[m] (hmv.symm ▸ huv)]]
        simp only [Fin.getElem_fin] at hmv ⊢; simp [hmv, hu₀, hv₀]
      · have hb : b = v.val.fst := congrArg Sigma.fst hv₀
        have hmu : Sum.elim id id w[m] = u.fst := congrArg Sigma.fst hu₀
        subst hb
        rw [show bfzElementaryMatrix A w[m] (.inr ()) (.inl v.val.fst) =
              -((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst by
            rw [← hmu, bfzElementaryMatrix_inr_inl_of_ne A w[m] (hmu.symm ▸ huv.symm)]]
        simp only [Fin.getElem_fin] at hmu ⊢; simp [hmu, huv, hu₀, hv₀]
      · exact (huv ((congrArg Sigma.fst hu₀).symm.trans (congrArg Sigma.fst hv₀))).elim
    · rw [Matrix.extendByZero_apply_of_notMem_range_right _ _ _ _ hv]
      simp [show w.bfzFactorEmb m (.inr ()) ≠ v.val from fun h ↦ hv ⟨.inr (), h⟩,
        show w.bfzFactorEmb m (.inl v.val.fst) ≠ v.val from fun h ↦ hv ⟨.inl v.val.fst, h⟩]
  · rw [Matrix.extendByZero_apply_of_notMem_range_left _ _ _ hu]
    simp [show w.bfzFactorEmb m (.inr ()) ≠ u from fun h ↦ hu ⟨.inr (), h⟩,
      show w.bfzFactorEmb m (.inl u.fst) ≠ u from fun h ↦ hu ⟨.inl u.fst, h⟩]

private theorem fullMatrix_bfzFrozenQuiver_sum_color_v_rest (w : List (I ⊕ I))
    (A : Matrix I I ℤ) (u : w.BFZVertex) (v : w.BFZMutable) :
    let mLo := w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1, by have := v.property.2; omega⟩
    let mHi := w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩
    (∑ m ∈ (Finset.univ.erase mLo).erase mHi,
      if Sum.elim id id w[m] = v.val.fst then
        if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inr ()) = v.val then
          ((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          -((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else 0 else 0) = 0 := by
  simp only [Fin.getElem_fin]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm1 : m ≠ w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1, by have := v.property.2; omega⟩ :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
  have hm2 : m ≠ w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩ :=
    (Finset.mem_erase.mp hm).1
  by_cases hmc : Sum.elim id id w[m] = v.val.fst
  · have hv1 : w.bfzFactorEmb m (.inr ()) ≠ v.val := fun h ↦ by
      have hlo := (bfzFactorEmb_inr_eq_iff w m v.val).mp h
      simp only [bfzIntervalLo, v.property.1, ↓reduceDIte] at hlo
      have := hlo.2; exact hm1 (Fin.ext (by omega))
    have hv2 : w.bfzFactorEmb m (.inl v.val.fst) ≠ v.val := fun h ↦ by
      obtain ⟨_, hpos⟩ := bfzFactorEmb_inl_eq_and_color w hmc h
      exact hm2 (hpos.trans rfl)
    simp only [Fin.getElem_fin] at hmc ⊢
    simp [hmc, hv1, hv2]
  · simp only [Fin.getElem_fin] at hmc ⊢
    simp [hmc]

private theorem fullMatrix_bfzFrozenQuiver_sum_color_v (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    {u : w.BFZVertex} {v : w.BFZMutable} (huv : u.fst ≠ v.val.fst) :
    (∑ m : Fin w.length, if Sum.elim id id w[m] = v.val.fst then
        if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inr ()) = v.val then
          ((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          -((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else 0 else 0) =
      (((if w.bfzIntervalLo u ≤ (w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1,
            by have := v.property.2; omega⟩ : ℕ) ∧
          (w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1, by have := v.property.2; omega⟩ : ℕ) <
            w.bfzIntervalHi u then
          (if w[w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1,
            by have := v.property.2; omega⟩].isLeft then 1 else -1 : ℤ) else 0) +
        (if w.bfzIntervalLo u ≤ (w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩ : ℕ) ∧
          (w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩ : ℕ) < w.bfzIntervalHi u then
          -(if w[w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩].isLeft then 1 else -1 : ℤ)
        else 0) : ℤ) / 2 : ℚ) * A v.val.fst u.fst := by
  set mLo := w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1, by have := v.property.2; omega⟩
  set mHi := w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩
  have hne : mLo ≠ mHi := (bfzColorPos_strictMono w v.val.fst (Fin.mk_lt_mk.mpr (by
    have := v.property.1; omega))).ne
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mLo),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ mHi⟩),
    fullMatrix_bfzFrozenQuiver_sum_color_v_rest, add_zero]
  simp only [Fin.getElem_fin]
  have hmLo_c : Sum.elim id id w[(mLo : ℕ)] = v.val.fst := w.bfzColorPos_color _ _
  have hmHi_c : Sum.elim id id w[(mHi : ℕ)] = v.val.fst :=
    w.bfzColorPos_color _ _
  have hmLo_v1 : w.bfzFactorEmb mLo (.inr ()) = v.val :=
    (bfzFactorEmb_inr_eq_iff w mLo v.val).mpr
      ⟨v.property.1, by simp [bfzIntervalLo, v.property.1, mLo]⟩
  have hmLo_v2 : w.bfzFactorEmb mLo (.inl v.val.fst) ≠ v.val :=
    (bfzFactorEmb_inl_eq_iff w mLo v.val.fst v.val).not.mpr fun ⟨_, h1, _⟩ ↦ by
      simp only [bfzIntervalLo, v.property.1, ↓reduceDIte] at h1
      omega
  have hmHi_v1 : w.bfzFactorEmb mHi (.inr ()) ≠ v.val := fun h ↦ by
    have hlo := (bfzFactorEmb_inr_eq_iff w mHi v.val).mp h
    simp only [bfzIntervalLo, v.property.1, ↓reduceDIte] at hlo
    have := hlo.2; exact hne (Fin.ext (by omega))
  have hmHi_v2 : w.bfzFactorEmb mHi (.inl v.val.fst) = v.val :=
    (bfzFactorEmb_inl_eq_iff w mHi v.val.fst v.val).mpr ⟨rfl,
      (bfzColorCount_take_eq_iff w v.val mHi mHi.isLt.le).mp
        (w.bfzColorCount_take_bfzColorPos _ _)⟩
  have huLo : w.bfzFactorEmb mLo (.inl u.fst) = u ↔
      w.bfzIntervalLo u ≤ (mLo : ℕ) ∧ (mLo : ℕ) < w.bfzIntervalHi u := by
    rw [bfzFactorEmb_inl_eq_iff]
    have hne_hi := bfzIntervalHi_ne_bfzColorPos w huv ⟨(v.val.snd : ℕ) - 1, by
      have := v.property.2; omega⟩
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hne_hi.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨rfl, h1, h2.le⟩⟩
  have huHi : w.bfzFactorEmb mHi (.inl u.fst) = u ↔
      w.bfzIntervalLo u ≤ (mHi : ℕ) ∧ (mHi : ℕ) < w.bfzIntervalHi u := by
    rw [bfzFactorEmb_inl_eq_iff]
    have hne_hi := bfzIntervalHi_ne_bfzColorPos w huv ⟨v.val.snd, v.property.2⟩
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hne_hi.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨rfl, h1, h2.le⟩⟩
  simp only [hmLo_c, hmHi_c, ↓reduceIte, hmLo_v1, hmLo_v2, hmHi_v1, hmHi_v2, and_true,
    and_false, huLo, huHi]
  split_ifs <;> push_cast <;> ring

private theorem fullMatrix_bfzFrozenQuiver_sum_color_u_lo (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    {u : w.BFZVertex} {v : w.BFZMutable} (huv : u.fst ≠ v.val.fst) :
    (∑ m : Fin w.length, if Sum.elim id id w[m] = u.fst then
        if w.bfzFactorEmb m (.inr ()) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          -((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else 0 else 0) =
      ((if h : 0 < (u.snd : ℕ) then
          if (w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1,
                by have := v.property.2; omega⟩ : ℕ) + 1 < w.bfzIntervalLo u ∧
              w.bfzIntervalLo u ≤ (w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩ : ℕ) then
            -(if w[w.bfzColorPos u.fst ⟨(u.snd : ℕ) - 1, by omega⟩].isLeft then 1 else -1 : ℤ)
          else 0 else 0 : ℤ) / 2 : ℚ) * A v.val.fst u.fst := by
  set x := (w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1, by have := v.property.2; omega⟩ : ℕ)
  set y := (w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩ : ℕ)
  by_cases h0 : 0 < (u.snd : ℕ)
  · set m₀ := w.bfzColorPos u.fst ⟨(u.snd : ℕ) - 1, by omega⟩
    have hm₀_c : Sum.elim id id w[m₀] = u.fst := w.bfzColorPos_color _ _
    have hm₀_u : w.bfzFactorEmb m₀ (.inr ()) = u :=
      (bfzFactorEmb_inr_eq_iff w m₀ u).mpr ⟨h0, by simp [bfzIntervalLo, h0, m₀]⟩
    have hv_iff : w.bfzFactorEmb m₀ (.inl v.val.fst) = v.val ↔
        x + 1 < w.bfzIntervalLo u ∧ w.bfzIntervalLo u ≤ y := by
      rw [bfzFactorEmb_inl_eq_iff]
      have hlo_v : w.bfzIntervalLo v.val = x + 1 := by simp [bfzIntervalLo, v.property.1, x]
      have hhi_v : w.bfzIntervalHi v.val = y := by simp [bfzIntervalHi, v.property.2, y]
      have hm₀_val : (m₀ : ℕ) + 1 = w.bfzIntervalLo u := by simp [bfzIntervalLo, h0, m₀]
      have hLy := bfzIntervalLo_ne_bfzColorPos_add_one w huv ⟨v.val.snd, v.property.2⟩
      rw [hlo_v, hhi_v]
      constructor
      · rintro ⟨_, _, _⟩; exact ⟨by omega, by omega⟩
      · rintro ⟨_, _⟩; exact ⟨rfl, by omega, by omega⟩
    rw [Finset.sum_eq_single m₀]
    · simp only [hm₀_c, hm₀_u, h0, ↓reduceDIte, ↓reduceIte, true_and, hv_iff]
      simp only [Fin.getElem_fin]
      split_ifs <;> push_cast <;> ring
    · intro m _ hm
      have hne : w.bfzFactorEmb m (.inr ()) ≠ u := fun h ↦ by
        have hlo := (bfzFactorEmb_inr_eq_iff w m u).mp h
        simp only [bfzIntervalLo, h0, ↓reduceDIte] at hlo
        have := hlo.2; exact hm (Fin.ext (by omega))
      simp [hne]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [h0]
    · intro m _
      have hne : w.bfzFactorEmb m (.inr ()) ≠ u := fun h ↦
        h0 ((bfzFactorEmb_inr_eq_iff w m u).mp h).1
      simp [hne]

private theorem fullMatrix_bfzFrozenQuiver_sum_color_u_hi (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    {u : w.BFZVertex} {v : w.BFZMutable} (huv : u.fst ≠ v.val.fst) :
    (∑ m : Fin w.length, if Sum.elim id id w[m] = u.fst then
        if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          ((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else 0 else 0) =
      ((if h : (u.snd : ℕ) < w.bfzColorCount u.fst then
          if (w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1,
                by have := v.property.2; omega⟩ : ℕ) < w.bfzIntervalHi u ∧
              w.bfzIntervalHi u < (w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩ : ℕ) then
            (if w[w.bfzColorPos u.fst ⟨u.snd, h⟩].isLeft then 1 else -1 : ℤ)
          else 0 else 0 : ℤ) / 2 : ℚ) * A v.val.fst u.fst := by
  set x := (w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1, by have := v.property.2; omega⟩ : ℕ)
  set y := (w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩ : ℕ)
  by_cases hlt : (u.snd : ℕ) < w.bfzColorCount u.fst
  · set m₀ := w.bfzColorPos u.fst ⟨u.snd, hlt⟩
    have hm₀_c : Sum.elim id id w[m₀] = u.fst := w.bfzColorPos_color _ _
    have hm₀_u : w.bfzFactorEmb m₀ (.inl u.fst) = u :=
      (bfzFactorEmb_inl_eq_iff w m₀ u.fst u).mpr ⟨rfl,
        (bfzColorCount_take_eq_iff w u m₀ m₀.isLt.le).mp (w.bfzColorCount_take_bfzColorPos _ _)⟩
    have hv_iff : w.bfzFactorEmb m₀ (.inl v.val.fst) = v.val ↔
        x < w.bfzIntervalHi u ∧ w.bfzIntervalHi u < y := by
      rw [bfzFactorEmb_inl_eq_iff]
      have hlo_v : w.bfzIntervalLo v.val = x + 1 := by simp [bfzIntervalLo, v.property.1, x]
      have hhi_v : w.bfzIntervalHi v.val = y := by simp [bfzIntervalHi, v.property.2, y]
      have hm₀_val : (m₀ : ℕ) = w.bfzIntervalHi u := by simp [bfzIntervalHi, hlt, m₀]
      have hHy := bfzIntervalHi_ne_bfzColorPos w huv ⟨v.val.snd, v.property.2⟩
      rw [hlo_v, hhi_v, hm₀_val]
      constructor
      · rintro ⟨_, _, h2⟩; exact ⟨by omega, lt_of_le_of_ne h2 hHy⟩
      · rintro ⟨_, h2⟩; exact ⟨rfl, by omega, h2.le⟩
    rw [Finset.sum_eq_single m₀]
    · simp only [hm₀_c, hm₀_u, hlt, ↓reduceDIte, ↓reduceIte, true_and, hv_iff]
      simp only [Fin.getElem_fin]
      split_ifs <;> push_cast <;> ring
    · intro m _ hm
      by_cases hmc : Sum.elim id id w[m] = u.fst
      · have hne : w.bfzFactorEmb m (.inl u.fst) ≠ u := fun h ↦ by
          obtain ⟨_, hpos⟩ := bfzFactorEmb_inl_eq_and_color w hmc h
          exact hm (hpos.trans rfl)
        simp only [Fin.getElem_fin] at hmc ⊢
        simp [hmc, hne]
      · simp only [Fin.getElem_fin] at hmc ⊢
        simp [hmc]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hlt]
    · intro m _
      by_cases hmc : Sum.elim id id w[m] = u.fst
      · have hne : w.bfzFactorEmb m (.inl u.fst) ≠ u := fun h ↦ by
          obtain ⟨hl, _⟩ := bfzFactorEmb_inl_eq_and_color w hmc h
          exact hlt hl
        simp only [Fin.getElem_fin] at hmc ⊢
        simp [hmc, hne]
      · simp only [Fin.getElem_fin] at hmc ⊢
        simp [hmc]

private theorem fullMatrix_bfzFrozenQuiver_sum_color_u (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    {u : w.BFZVertex} {v : w.BFZMutable} (huv : u.fst ≠ v.val.fst) :
    (∑ m : Fin w.length, if Sum.elim id id w[m] = u.fst then
        if w.bfzFactorEmb m (.inr ()) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          -((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          ((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else 0 else 0) =
      (((if h : 0 < (u.snd : ℕ) then
          if (w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1,
                by have := v.property.2; omega⟩ : ℕ) + 1 < w.bfzIntervalLo u ∧
              w.bfzIntervalLo u ≤ (w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩ : ℕ) then
            -(if w[w.bfzColorPos u.fst ⟨(u.snd : ℕ) - 1, by omega⟩].isLeft then 1 else -1 : ℤ)
          else 0 else 0) +
        (if h : (u.snd : ℕ) < w.bfzColorCount u.fst then
          if (w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1,
                by have := v.property.2; omega⟩ : ℕ) < w.bfzIntervalHi u ∧
              w.bfzIntervalHi u < (w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩ : ℕ) then
            (if w[w.bfzColorPos u.fst ⟨u.snd, h⟩].isLeft then 1 else -1 : ℤ)
          else 0 else 0) : ℤ) / 2 : ℚ) * A v.val.fst u.fst := by
  have hsplit : (∑ m : Fin w.length, if Sum.elim id id w[m] = u.fst then
        if w.bfzFactorEmb m (.inr ()) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          -((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          ((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else 0 else 0) =
      (∑ m : Fin w.length, if Sum.elim id id w[m] = u.fst then
        if w.bfzFactorEmb m (.inr ()) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          -((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else 0 else 0) +
      (∑ m : Fin w.length, if Sum.elim id id w[m] = u.fst then
        if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          ((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else 0 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hmc : Sum.elim id id w[m] = u.fst
    · by_cases h1 : w.bfzFactorEmb m (.inr ()) = u
      · have h2 := h1 ▸ (w.bfzFactorEmb_inr_ne_inl m u.fst).symm
        simp only [Fin.getElem_fin] at hmc ⊢
        simp [hmc, h1, h2]
      · simp only [Fin.getElem_fin] at hmc ⊢
        simp [hmc, h1]
    · simp only [Fin.getElem_fin] at hmc ⊢
      simp [hmc]
  rw [hsplit, fullMatrix_bfzFrozenQuiver_sum_color_u_lo w A huv,
    fullMatrix_bfzFrozenQuiver_sum_color_u_hi w A huv]
  push_cast
  ring

private theorem fullMatrix_bfzFrozenQuiver_diff_color_split (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    {u : w.BFZVertex} {v : w.BFZMutable} (huv : u.fst ≠ v.val.fst) :
    (∑ m : Fin w.length, (if Sum.elim id id w[m] = v.val.fst then
        if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inr ()) = v.val then
          ((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          -((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else 0
      else if Sum.elim id id w[m] = u.fst then
        if w.bfzFactorEmb m (.inr ()) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          -((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          ((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else 0
      else 0)) =
      (∑ m : Fin w.length, if Sum.elim id id w[m] = v.val.fst then
        if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inr ()) = v.val then
          ((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          -((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else 0 else 0) +
      (∑ m : Fin w.length, if Sum.elim id id w[m] = u.fst then
        if w.bfzFactorEmb m (.inr ()) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          -((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else if w.bfzFactorEmb m (.inl u.fst) = u ∧ w.bfzFactorEmb m (.inl v.val.fst) = v.val then
          ((if w[m].isLeft then 1 else -1 : ℚ) / 2) * A v.val.fst u.fst
        else 0 else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hmv : Sum.elim id id w[m] = v.val.fst
  · have hne : Sum.elim id id w[m] ≠ u.fst := hmv.symm ▸ huv.symm
    rw [ite_eq_left hmv, ite_eq_left hmv, ite_eq_right hne, add_zero]
  · rw [ite_eq_right hmv, ite_eq_right hmv, zero_add]

private theorem fullMatrix_bfzFrozenQuiver_diff_color (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    {u : w.BFZVertex} {v : w.BFZMutable} (huv : u.fst ≠ v.val.fst) :
    (w.bfzFrozenQuiver A s hs hA).fullMatrix u v.val =
      ((bfzCrossNum w u v / 2 : ℤ) : ℚ) * A v.val.fst u.fst := by
  have hdvd := two_dvd_bfzCrossNum w huv
  rw [Int.cast_div hdvd (by norm_num), fullMatrix_bfzFrozenQuiver, Matrix.sum_apply]
  simp_rw [fullMatrix_bfzFrozenQuiver_summand_diff_color w A huv]
  rw [fullMatrix_bfzFrozenQuiver_diff_color_split w A huv,
    fullMatrix_bfzFrozenQuiver_sum_color_v w A huv,
    fullMatrix_bfzFrozenQuiver_sum_color_u w A huv]
  unfold bfzCrossNum
  push_cast
  ring

/-- Every non-extremal vertex of `bfzFrozenQuiver` has integral full-matrix row and column. -/
theorem isIntegralAt_bfzFrozenQuiver (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) (v : w.BFZMutable) :
    (w.bfzFrozenQuiver A s hs hA).IsIntegralAt v.val := by
  rw [WeightedIceQuiver.isIntegralAt_iff]
  intro u
  have hs_ne (i : I) : (s i : ℚ) ≠ 0 := by exact_mod_cast (hs i).ne'
  have hcol_int : ∃ n : ℤ, (n : ℚ) = (w.bfzFrozenQuiver A s hs hA).fullMatrix u v.val := by
    by_cases hc : u.fst = v.val.fst
    · rw [fullMatrix_bfzFrozenQuiver_same_color w A s hs hA hc]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
      · exact ⟨-1, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    · rw [fullMatrix_bfzFrozenQuiver_diff_color w A s hs hA hc]
      exact ⟨(bfzCrossNum w u v / 2) * A v.val.fst u.fst, by push_cast; rfl⟩
  refine ⟨?_, hcol_int⟩
  have hskew := (w.bfzFrozenQuiver A s hs hA).weight_mul_fullMatrix v.val u
  simp only [weight_bfzFrozenQuiver] at hskew
  by_cases hc : u.fst = v.val.fst
  · obtain ⟨n, hn⟩ := hcol_int
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    apply mul_left_cancel₀ (hs_ne v.val.fst)
    rw [hskew, hc, mul_neg]
  · rw [fullMatrix_bfzFrozenQuiver_diff_color w A s hs hA hc] at hskew
    refine ⟨-(bfzCrossNum w u v / 2) * A u.fst v.val.fst, ?_⟩
    apply mul_left_cancel₀ (hs_ne v.val.fst)
    rw [hskew]
    have hq : (s u.fst : ℚ) * A v.val.fst u.fst = (s v.val.fst : ℚ) * A u.fst v.val.fst := by
      exact_mod_cast hA u.fst v.val.fst
    symm
    calc -((s u.fst : ℚ) * (((bfzCrossNum w u v / 2 : ℤ) : ℚ) * A v.val.fst u.fst))
        = -(((bfzCrossNum w u v / 2 : ℤ) : ℚ) * ((s u.fst : ℚ) * A v.val.fst u.fst)) := by ring
      _ = -(((bfzCrossNum w u v / 2 : ℤ) : ℚ) * ((s v.val.fst : ℚ) * A u.fst v.val.fst)) := by
            rw [hq]
      _ = (s v.val.fst : ℚ) * ((-(bfzCrossNum w u v / 2) * A u.fst v.val.fst : ℤ) : ℚ) := by
            push_cast; ring

/-- The weighted ice quiver `Q(w)` of a double word `w`, obtained by amalgamating the
elementary quivers `J_∘(i)` and `J_∘(ī)` and defrosting the non-extremal vertices. -/
noncomputable def bfzQuiver (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    WeightedIceQuiver w.bfzMutableEmb :=
  (w.bfzFrozenQuiver A s hs hA).defrost Function.Embedding.ofIsEmpty w.bfzMutableEmb
    (fun k ↦ k.elim)
    (fun k _ ↦ (w.bfzMutableEmb_apply k).symm ▸ w.isIntegralAt_bfzFrozenQuiver A s hs hA k)

@[simp]
theorem weight_bfzQuiver (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) (v : w.BFZVertex) :
    (w.bfzQuiver A s hs hA).weight v = s v.fst := by
  rw [bfzQuiver, WeightedIceQuiver.weight_defrost, weight_bfzFrozenQuiver]

@[simp]
theorem bfzQuiver_symmetrizer (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) (k : w.BFZMutable) :
    (w.bfzQuiver A s hs hA).symmetrizer k = s k.val.fst := by
  rw [← (w.bfzQuiver A s hs hA).weight_row, weight_bfzQuiver, bfzMutableEmb_apply]

theorem fullMatrix_bfzQuiver (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    (w.bfzQuiver A s hs hA).fullMatrix = (w.bfzFrozenQuiver A s hs hA).fullMatrix := by
  rw [bfzQuiver, WeightedIceQuiver.fullMatrix_defrost]

@[simp]
theorem bfzQuiver_nil_fullMatrix (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    (([] : List (I ⊕ I)).bfzQuiver A s hs hA).fullMatrix = 0 := by
  simp [fullMatrix_bfzQuiver, fullMatrix_bfzFrozenQuiver]

/-- Closed-form matrix entry of `Q(w)` between vertices of the same colour. -/
theorem bfzQuiver_matrix_same_color (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    {u : w.BFZVertex} {v : w.BFZMutable} (hc : u.fst = v.val.fst) :
    (w.bfzQuiver A s hs hA).matrix u v =
      if h1 : (v.val.snd : ℕ) = (u.snd : ℕ) + 1 then
        if w[w.bfzColorPos v.val.fst ⟨u.snd, by have := v.property.2; omega⟩].isLeft
          then 1 else -1
      else if h2 : (u.snd : ℕ) = (v.val.snd : ℕ) + 1 then
        -(if w[w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩].isLeft then 1 else -1)
      else 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [← WeightedIceQuiver.fullMatrix_apply_col, bfzMutableEmb_apply, fullMatrix_bfzQuiver,
    fullMatrix_bfzFrozenQuiver_same_color w A s hs hA hc]
  split_ifs <;> simp

/-- Closed-form equation for twice an entry of `Q(w)` between vertices of distinct colours. -/
theorem two_mul_bfzQuiver_matrix_diff_color (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    {u : w.BFZVertex} {v : w.BFZMutable} (huv : u.fst ≠ v.val.fst) :
    2 * (w.bfzQuiver A s hs hA).matrix u v =
      let L := w.bfzIntervalLo u
      let H := w.bfzIntervalHi u
      let mLo := w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1, by have := v.property.2; omega⟩
      let mHi := w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩
      ((if L ≤ (mLo : ℕ) ∧ (mLo : ℕ) < H then (if w[mLo].isLeft then 1 else -1) else 0) +
        (if L ≤ (mHi : ℕ) ∧ (mHi : ℕ) < H then -(if w[mHi].isLeft then 1 else -1) else 0) +
        (if h : 0 < (u.snd : ℕ) then
          if (mLo : ℕ) + 1 < L ∧ L ≤ (mHi : ℕ) then
            -(if w[w.bfzColorPos u.fst ⟨(u.snd : ℕ) - 1, by omega⟩].isLeft then 1 else -1)
          else 0 else 0) +
        (if h : (u.snd : ℕ) < w.bfzColorCount u.fst then
          if (mLo : ℕ) < H ∧ H < (mHi : ℕ) then
            (if w[w.bfzColorPos u.fst ⟨u.snd, h⟩].isLeft then 1 else -1)
          else 0 else 0)) * A v.val.fst u.fst := by
  have hq : ((w.bfzQuiver A s hs hA).matrix u v : ℚ) =
      ((bfzCrossNum w u v / 2 : ℤ) : ℚ) * A v.val.fst u.fst := by
    rw [← WeightedIceQuiver.fullMatrix_apply_col, bfzMutableEmb_apply, fullMatrix_bfzQuiver,
      fullMatrix_bfzFrozenQuiver_diff_color w A s hs hA huv]
  have hz : (w.bfzQuiver A s hs hA).matrix u v = (bfzCrossNum w u v / 2) * A v.val.fst u.fst :=
    Int.cast_injective (α := ℚ) (by simpa using hq)
  rw [hz, ← mul_assoc, Int.mul_ediv_cancel' (two_dvd_bfzCrossNum w huv)]
  rfl

/-- Closed-form matrix entry of `Q(w)` between vertices of distinct colours. -/
theorem bfzQuiver_matrix_diff_color (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    {u : w.BFZVertex} {v : w.BFZMutable} (huv : u.fst ≠ v.val.fst) :
    (w.bfzQuiver A s hs hA).matrix u v =
      (let L := w.bfzIntervalLo u
      let H := w.bfzIntervalHi u
      let mLo := w.bfzColorPos v.val.fst ⟨(v.val.snd : ℕ) - 1, by have := v.property.2; omega⟩
      let mHi := w.bfzColorPos v.val.fst ⟨v.val.snd, v.property.2⟩
      ((if L ≤ (mLo : ℕ) ∧ (mLo : ℕ) < H then (if w[mLo].isLeft then 1 else -1) else 0) +
        (if L ≤ (mHi : ℕ) ∧ (mHi : ℕ) < H then -(if w[mHi].isLeft then 1 else -1) else 0) +
        (if h : 0 < (u.snd : ℕ) then
          if (mLo : ℕ) + 1 < L ∧ L ≤ (mHi : ℕ) then
            -(if w[w.bfzColorPos u.fst ⟨(u.snd : ℕ) - 1, by omega⟩].isLeft then 1 else -1)
          else 0 else 0) +
        (if h : (u.snd : ℕ) < w.bfzColorCount u.fst then
          if (mLo : ℕ) < H ∧ H < (mHi : ℕ) then
            (if w[w.bfzColorPos u.fst ⟨u.snd, h⟩].isLeft then 1 else -1)
          else 0 else 0)) / 2) * A v.val.fst u.fst := by
  have h := two_mul_bfzQuiver_matrix_diff_color w A s hs hA huv
  have hdvd := two_dvd_bfzCrossNum w huv
  change 2 * (w.bfzQuiver A s hs hA).matrix u v = bfzCrossNum w u v * A v.val.fst u.fst at h
  rw [← Int.mul_ediv_cancel' hdvd, mul_assoc] at h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

end ClosedFormAndDefrost

section Reindex

variable {I I' : Type*} [DecidableEq I] [DecidableEq I']

@[simp]
theorem bfzColorCount_map_sumMap (e : I ≃ I') (w : List (I ⊕ I)) (j : I') :
    (w.map (Sum.map e e)).bfzColorCount j = w.bfzColorCount (e.symm j) := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rcases l with a | a <;>
      simp [bfzColorCount_cons, ih, ← e.eq_symm_apply] <;> rfl

/-- Relabelling vertex sets of `Q(w)` along a colour bijection `e : I ≃ I'`. -/
@[expose] def bfzVertexCongr (e : I ≃ I') (w : List (I ⊕ I)) :
    w.BFZVertex ≃ (w.map (Sum.map e e)).BFZVertex where
  toFun v := ⟨e v.fst, Fin.cast (by simp) v.snd⟩
  invFun v := ⟨e.symm v.fst, Fin.cast (by simp) v.snd⟩
  left_inv v := bfzVertex_ext (e.symm_apply_apply _) rfl
  right_inv v := bfzVertex_ext (e.apply_symm_apply _) rfl

@[simp]
theorem bfzVertexCongr_apply (e : I ≃ I') (w : List (I ⊕ I)) (v : w.BFZVertex) :
    (bfzVertexCongr e w v).fst = e v.fst ∧ ((bfzVertexCongr e w v).snd : ℕ) = v.snd :=
  ⟨rfl, rfl⟩

@[simp]
theorem bfzVertexCongr_symm_apply (e : I ≃ I') (w : List (I ⊕ I))
    (v : (w.map (Sum.map e e)).BFZVertex) :
    ((bfzVertexCongr e w).symm v).fst = e.symm v.fst ∧
      (((bfzVertexCongr e w).symm v).snd : ℕ) = v.snd :=
  ⟨rfl, rfl⟩

/-- Relabelling mutable vertices of `Q(w)` along a colour bijection `e : I ≃ I'`. -/
@[expose] def bfzMutableCongr (e : I ≃ I') (w : List (I ⊕ I)) :
    w.BFZMutable ≃ (w.map (Sum.map e e)).BFZMutable where
  toFun k := ⟨bfzVertexCongr e w k.val, by
    simpa [IsBFZMutable] using k.property⟩
  invFun k := ⟨(bfzVertexCongr e w).symm k.val, by
    simpa [IsBFZMutable] using k.property⟩
  left_inv k := Subtype.ext ((bfzVertexCongr e w).left_inv k.val)
  right_inv k := Subtype.ext ((bfzVertexCongr e w).right_inv k.val)

@[simp]
theorem bfzMutableCongr_val (e : I ≃ I') (w : List (I ⊕ I)) (k : w.BFZMutable) :
    (bfzMutableCongr e w k).val = bfzVertexCongr e w k.val :=
  rfl

private theorem bfzElementaryMatrix_map_letter (A : Matrix I I ℤ) (e : I ≃ I') (l : I ⊕ I) :
    (bfzElementaryMatrix (A.submatrix e.symm e.symm) (Sum.map e e l)).submatrix
        (Sum.map e id) (Sum.map e id) = bfzElementaryMatrix A l := by
  ext u v
  rcases l with i | i <;> rcases u with a | ⟨⟩ <;> rcases v with b | ⟨⟩ <;>
    simp [bfzElementaryMatrix, e.apply_eq_iff_eq]

private theorem extendByZero_equiv_apply {α α' β β' : Type*} (M : Matrix α α ℚ)
    (N : Matrix α' α' ℚ) (f : α ↪ β) (g : α' ↪ β') (e₀ : α ≃ α') (e₁ : β ≃ β')
    (hcomp : ∀ x, g (e₀ x) = e₁ (f x)) (hM : ∀ x y, N (e₀ x) (e₀ y) = M x y)
    (u v : β') :
    M.extendByZero f f (e₁.symm u) (e₁.symm v) = N.extendByZero g g u v := by
  by_cases hu : ∃ x, g (e₀ x) = u
  · obtain ⟨x, rfl⟩ := hu
    by_cases hv : ∃ y, g (e₀ y) = v
    · obtain ⟨y, rfl⟩ := hv
      conv_lhs => rw [hcomp x, hcomp y, e₁.symm_apply_apply, e₁.symm_apply_apply]
      rw [Matrix.extendByZero_apply, Matrix.extendByZero_apply, hM x y]
    · have hv1 : e₁.symm v ∉ Set.range f := fun ⟨y, hy⟩ ↦
        hv ⟨y, by rw [hcomp y, hy, e₁.apply_symm_apply]⟩
      have hv2 : v ∉ Set.range g := fun ⟨y, hy⟩ ↦ hv ⟨e₀.symm y, by simpa using hy⟩
      rw [Matrix.extendByZero_apply_of_notMem_range_right _ _ _ _ hv1,
        Matrix.extendByZero_apply_of_notMem_range_right _ _ _ _ hv2]
  · have hu1 : e₁.symm u ∉ Set.range f := fun ⟨x, hx⟩ ↦
      hu ⟨x, by rw [hcomp x, hx, e₁.apply_symm_apply]⟩
    have hu2 : u ∉ Set.range g := fun ⟨x, hx⟩ ↦ hu ⟨e₀.symm x, by simpa using hx⟩
    rw [Matrix.extendByZero_apply_of_notMem_range_left _ _ _ hu1,
      Matrix.extendByZero_apply_of_notMem_range_left _ _ _ hu2]

/-- Reindexing `Q(w)` along a colour bijection `e : I ≃ I'` identifies it with the BFZ quiver of
the mapped word `w.map (Sum.map e e)`. -/
theorem bfzQuiver_reindex (e : I ≃ I') (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    WeightedIceQuiver.reindex (bfzVertexCongr e w) (bfzMutableCongr e w)
        (fun k ↦ by simp [bfzMutableEmb_apply]) (w.bfzQuiver A s hs hA) =
      (w.map (Sum.map e e)).bfzQuiver (A.submatrix e.symm e.symm) (s ∘ e.symm)
        (fun j ↦ hs (e.symm j)) (fun i j ↦ hA (e.symm i) (e.symm j)) := by
  apply WeightedIceQuiver.ext_weight_fullMatrix
  · ext v
    simp [Function.comp_def]
  · have hM1 := fullMatrix_bfzQuiver w A s hs hA
    have hM2 := fullMatrix_bfzQuiver (w.map (Sum.map e e)) (A.submatrix e.symm e.symm)
      (s ∘ e.symm) (fun j ↦ hs (e.symm j)) (fun i j ↦ hA (e.symm i) (e.symm j))
    have hF2 := fullMatrix_bfzFrozenQuiver (w.map (Sum.map e e)) (A.submatrix e.symm e.symm)
      (s ∘ e.symm) (fun j ↦ hs (e.symm j)) (fun i j ↦ hA (e.symm i) (e.symm j))
    rw [WeightedIceQuiver.fullMatrix_reindex, hM1, hM2, fullMatrix_bfzFrozenQuiver, hF2]
    ext u v
    simp only [Matrix.submatrix_apply, Matrix.sum_apply]
    refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun m ↦ ?_
    let eU : (I ⊕ Unit) ≃ (I' ⊕ Unit) := Equiv.sumCongr e (Equiv.refl Unit)
    refine extendByZero_equiv_apply _ _ _ _ eU (bfzVertexCongr e w) (fun x ↦ ?_) (fun x y ↦ ?_) u v
    · rcases x with j | ⟨⟨⟩⟩
      · have he : eU (.inl j) = .inl (e j) := rfl
        rw [he]
        apply bfzVertex_ext <;> simp [← List.map_take]
      · have he : eU (.inr ()) = .inr () := rfl
        rw [he]
        have hw : Sum.elim id id (w.map (Sum.map e e))[(m : ℕ)] =
            e (Sum.elim id id w[(m : ℕ)]) := by
          simp only [List.getElem_map]
          rcases w[(m : ℕ)] with a | a <;> rfl
        apply bfzVertex_ext
        · simpa [Fin.getElem_fin] using hw
        · simp [← List.map_take, -List.getElem_map, hw]
    · have h1 := congrFun (congrFun (bfzElementaryMatrix_map_letter A e w[m]) x) y
      simpa [eU, List.getElem_map, Fin.getElem_fin] using h1

end Reindex

end List
