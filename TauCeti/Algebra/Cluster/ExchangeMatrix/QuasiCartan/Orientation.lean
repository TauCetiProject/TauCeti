/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.QuasiCartan.Mutation

import TauCeti.Algebra.BigOperators.Fin.CyclicArc
import TauCeti.Algebra.BigOperators.Perm
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Int.Sign
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preservation of chordless-cycle orientation under mutation

This module completes Barot–Geiss–Zelevinsky's orientation-preservation lemma for chordless cycles
disjoint from the mutated vertex `k`, combining it with
`Matrix.IsSkewSymmetrizer.oriented_of_isChordlessCycle_matrixMutation_of_mem_range` to obtain the
full theorem `Matrix.IsSkewSymmetrizer.allChordlessCyclesOriented_matrixMutation`.

## Main results

* `Matrix.IsSkewSymmetrizer.allChordlessCyclesOriented_matrixMutation`: if `B` has a positive
  definite quasi-Cartan companion `A` and every chordless cycle of `h.diagram` is coherently
  oriented, then every chordless cycle of `(h.matrixMutation k).diagram` is coherently oriented.

## References

* M. Barot, C. Geiss, and A. Zelevinsky, *Cluster algebras of finite type and positive
  symmetrizable matrices*, J. London Math. Soc. (2) 73 (2006), 545–564, §3.
-/

public section

open Matrix TauCeti

namespace Matrix.IsSkewSymmetrizer

section OrientationPreservation

open Fin.NatCast

variable {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ} {A : Matrix K K ℤ}

private theorem oriented_of_k_notMem_range_same_sign (h : B.IsSkewSymmetrizer s)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K) {m : ℕ} [NeZero m]
    {v : Fin m → K} (hk : k ∉ Set.range v) (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (hsame : (∀ a : Fin m, 0 ≤ B (v a) k) ∨ (∀ a : Fin m, B (v a) k ≤ 0)) :
    (∀ a : Fin m, (h.matrixMutation k).diagram.edge (v a) (v (a + 1))) ∨
      (∀ a : Fin m, (h.matrixMutation k).diagram.edge (v (a + 1)) (v a)) := by
  set h' := h.matrixMutation k
  rw [ExchangeDiagram.allChordlessCyclesOriented_def] at hori
  have hentry (a b : Fin m) : h'.diagram.entry (v a) (v b) = h.diagram.entry (v a) (v b) := by
    rw [h.diagram_matrixMutation k]
    refine h.diagram.mutation_entry_eq_of_no_two_step_path_in_either_direction
      (fun heq ↦ hk ⟨a, heq⟩) (fun heq ↦ hk ⟨b, heq⟩) ?_ ?_
    · rcases hsame with hpos | hneg
      · right; rw [h.diagram_entry_eq_sqrt_div_mul]
        have hkb : B k (v b) ≤ 0 := not_lt.mp fun hlt ↦
          not_lt.mpr (hpos b) ((h.apply_pos_iff (i := k) (j := v b)).mp hlt)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by exact_mod_cast hkb)
      · left; rw [h.diagram_entry_eq_sqrt_div_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by exact_mod_cast hneg a)
    · rcases hsame with hpos | hneg
      · left; rw [h.diagram_entry_eq_sqrt_div_mul]
        exact mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hpos a)
      · right; rw [h.diagram_entry_eq_sqrt_div_mul]
        have hkb : 0 ≤ B k (v b) := by
          rcases lt_or_eq_of_le (hneg b) with hlt | heq
          · exact ((h.apply_pos_iff (i := k) (j := v b)).mpr hlt).le
          · exact (h.apply_eq_zero_iff.mp heq).ge
        exact mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hkb)
  have hvB : h.diagram.IsChordlessCycle v := by
    refine ⟨hv.three_le, hv.injective, fun a b ↦ ?_⟩
    rw [← hv.adj_iff a b, ExchangeDiagram.graph_adj, ExchangeDiagram.graph_adj, hentry]
  rcases hori hvB with hfwd | hbwd
  · exact Or.inl fun a ↦ by
      rw [ExchangeDiagram.edge_def, hentry]; exact (h.diagram.edge_def _ _).mp (hfwd a)
  · exact Or.inr fun a ↦ by
      rw [ExchangeDiagram.edge_def, hentry]; exact (h.diagram.edge_def _ _).mp (hbwd a)

private theorem mutated_entry_eq_of_not_both_in_S {B : Matrix K K ℤ} (A : Matrix K K ℤ)
    {s : K → ℤ} (h : B.IsSkewSymmetrizer s) (k : K)
    {x y : K} (hxk : x ≠ k) (hyk : y ≠ k) (hnot : B x k = 0 ∨ B y k = 0) :
    TauCeti.matrixMutation (Function.Embedding.refl K) B k x y = B x y ∧
      quasiCartanMutation B A k x y = A x y := by
  have hkb : B x k = 0 ∨ B k y = 0 :=
    hnot.elim Or.inl (fun h2 ↦ Or.inr (h.apply_eq_zero_iff.mp h2))
  refine ⟨?_, ?_⟩
  · rw [matrixMutation_apply_of_ne (row := Function.Embedding.refl K) hxk hyk]
    rcases hkb with h1 | h1 <;> simp [h1]
  · rw [quasiCartanMutation_apply_of_ne B A hxk hyk]
    rcases hkb with h1 | h1 <;> simp [h1]

omit [DecidableEq K] in
private theorem arc_succ_not_both_in_S {m t : ℕ} [NeZero m] {v : Fin m → K} {k : K}
    (f : Fin t ↪o Fin m) (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hL : 2 ≤ f.cyclicArcLength r) (j : Fin (f.cyclicArcLength r)) :
    B (v (f r + (Nat.cast j.val : Fin m))) k = 0 ∨
      B (v (f r + (Nat.cast (j.val + 1) : Fin m))) k = 0 := by
  have hj := j.isLt
  by_cases hj0 : j.val = 0
  · right
    rw [← not_ne_iff, hfS, hj0, zero_add]
    exact f.add_notMem_range_of_lt_cyclicArcLength r le_rfl (by omega)
  · left
    rw [← not_ne_iff, hfS]
    exact f.add_notMem_range_of_lt_cyclicArcLength r (by omega) hj

private theorem arc_hadj_succ (h : B.IsSkewSymmetrizer s) (k : K) {m : ℕ} [NeZero m]
    {v : Fin m → K} (hk : k ∉ Set.range v) (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    {t : ℕ} (f : Fin t ↪o Fin m) (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hL : 2 ≤ f.cyclicArcLength r) (j : Fin (f.cyclicArcLength r)) :
    (TauCeti.matrixMutation (Function.Embedding.refl K) B k
        (v (f r + (Nat.cast j.val : Fin m))) (v (f r + (Nat.cast (j.val + 1) : Fin m))) =
      B (v (f r + (Nat.cast j.val : Fin m))) (v (f r + (Nat.cast (j.val + 1) : Fin m)))) ∧
      h.diagram.graph.Adj (v (f r + (Nat.cast j.val : Fin m)))
        (v (f r + (Nat.cast (j.val + 1) : Fin m))) := by
  set h' := h.matrixMutation k
  have heq : TauCeti.matrixMutation (Function.Embedding.refl K) B k
      (v (f r + (Nat.cast j.val : Fin m))) (v (f r + (Nat.cast (j.val + 1) : Fin m))) =
      B (v (f r + (Nat.cast j.val : Fin m))) (v (f r + (Nat.cast (j.val + 1) : Fin m))) := by
    exact (mutated_entry_eq_of_not_both_in_S B h k
      (fun heq ↦ hk ⟨_, heq⟩) (fun heq ↦ hk ⟨_, heq⟩) (arc_succ_not_both_in_S f hfS r hL j)).1
  refine ⟨heq, ?_⟩
  rw [h.diagram_graph_adj_iff, ← heq, ← h'.diagram_graph_adj_iff]
  have hadj' := hv.adj_succ (f r + (Nat.cast j.val : Fin m))
  rwa [add_assoc, ← Nat.cast_add_one] at hadj'

omit [DecidableEq K] in
private theorem arc_not_both_in_S {B : Matrix K K ℤ} {m t : ℕ} [NeZero m]
    {v : Fin m → K} {k : K} (f : Fin t ↪o Fin m)
    (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) {a' b' : Fin (f.cyclicArcLength r + 1)} (hne : a' ≠ b')
    (h1 : b' ≠ a' + 1) (h2 : a' ≠ b' + 1) :
    B (v (f r + (Nat.cast a'.val : Fin m))) k = 0 ∨
      B (v (f r + (Nat.cast b'.val : Fin m))) k = 0 := by
  classical
  by_cases ha0 : a'.val = 0 <;> by_cases hb0 : b'.val = 0
  · exact False.elim (hne (Fin.ext (ha0.trans hb0.symm)))
  · by_cases hbl : b' = Fin.last (f.cyclicArcLength r)
    · exact False.elim (h2 (by rw [hbl, Fin.last_add_one]; exact Fin.ext ha0))
    · have hb_lt : b'.val < f.cyclicArcLength r := Fin.val_lt_last hbl
      right; rw [← not_ne_iff, hfS]
      exact f.add_notMem_range_of_lt_cyclicArcLength r (by omega) hb_lt
  · by_cases hal : a' = Fin.last (f.cyclicArcLength r)
    · exact False.elim (h1 (by rw [hal, Fin.last_add_one]; exact Fin.ext hb0))
    · have ha_lt : a'.val < f.cyclicArcLength r := Fin.val_lt_last hal
      left; rw [← not_ne_iff, hfS]
      exact f.add_notMem_range_of_lt_cyclicArcLength r (by omega) ha_lt
  · by_cases hal : a' = Fin.last (f.cyclicArcLength r)
    · have hbl : b' ≠ Fin.last (f.cyclicArcLength r) := fun hbl ↦ hne (hal.trans hbl.symm)
      have hb_lt : b'.val < f.cyclicArcLength r := Fin.val_lt_last hbl
      right; rw [← not_ne_iff, hfS]
      exact f.add_notMem_range_of_lt_cyclicArcLength r (by omega) hb_lt
    · have ha_lt : a'.val < f.cyclicArcLength r := Fin.val_lt_last hal
      left; rw [← not_ne_iff, hfS]
      exact f.add_notMem_range_of_lt_cyclicArcLength r (by omega) ha_lt

private theorem arc_not_adj_of_not_consecutive_sub (h : B.IsSkewSymmetrizer s) (k : K)
    {m t : ℕ} [NeZero m] [NeZero t] {v : Fin m → K} (hk : k ∉ Set.range v)
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v) (ht : 2 ≤ t)
    (f : Fin t ↪o Fin m) (hf0 : f 0 = 0) (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) {a' b' : Fin (f.cyclicArcLength r + 1)} (h1 : b' ≠ a' + 1) (h2 : a' ≠ b' + 1) :
    ¬h.diagram.graph.Adj (v (f r + (Nat.cast a'.val : Fin m)))
      (v (f r + (Nat.cast b'.val : Fin m))) := by
  set h' := h.matrixMutation k
  rcases eq_or_ne a' b' with rfl | hab'
  · exact fun hadj ↦ h.diagram.graph.ne_of_adj hadj rfl
  have hB_eq := (mutated_entry_eq_of_not_both_in_S B h k
    (fun heq ↦ hk ⟨_, heq⟩) (fun heq ↦ hk ⟨_, heq⟩)
    (arc_not_both_in_S f hfS r hab' h1 h2)).1
  have hnot' : ¬h'.diagram.graph.Adj (v (f r + (Nat.cast a'.val : Fin m)))
      (v (f r + (Nat.cast b'.val : Fin m))) := by
    rw [hv.adj_iff]
    rintro (he | he)
    · exact h1 (f.eq_add_one_of_natCast_eq_add_one ht hf0 r
        (add_left_cancel (by simpa only [add_assoc] using he)))
    · exact h2 (f.eq_add_one_of_natCast_eq_add_one ht hf0 r
        (add_left_cancel (by simpa only [add_assoc] using he)))
  rw [h'.diagram_graph_adj_iff] at hnot'
  rw [h.diagram_graph_adj_iff]
  rintro ⟨hne, hBne⟩
  exact hnot' ⟨hne, by rwa [hB_eq]⟩

private theorem subcaseB_not_adj (h : B.IsSkewSymmetrizer s) (k : K)
    {m t : ℕ} [NeZero m] [NeZero t] {v : Fin m → K} (hk : k ∉ Set.range v)
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v) (ht : 2 ≤ t)
    (f : Fin t ↪o Fin m) (hf0 : f 0 = 0) (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hB0 : B (v (f r)) (v (f (r + 1))) = 0) :
    let L := f.cyclicArcLength r
    let w : Fin (L + 2) → K := fun j ↦ if j.val ≤ L then v (f r + (Nat.cast j.val : Fin m)) else k
    ∀ a b : Fin (L + 2), h.diagram.graph.Adj (w a) (w b) → b = a + 1 ∨ a = b + 1 := by
  intro L w a b hadj
  have hw_last : w (Fin.last (L + 1)) = k := by simp [w]
  have hw_cast (j : Fin (L + 1)) : w j.castSucc = v (f r + (Nat.cast j.val : Fin m)) := by
    simp [w, Nat.lt_succ_iff.mp j.isLt]
  by_contra! hne
  rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
  · rw [hw_cast, hw_cast] at hadj
    by_cases hconL : (a' = 0 ∧ b' = Fin.last L) ∨ (b' = 0 ∧ a' = Fin.last L)
    · rw [h.diagram_graph_adj_iff] at hadj
      rcases hconL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_last] at hadj
        dsimp only [L] at hadj; rw [f.add_cyclicArcLength hf0 r] at hadj
        exact hadj.2 hB0
      · rw [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_last] at hadj
        dsimp only [L] at hadj; rw [f.add_cyclicArcLength hf0 r] at hadj
        exact hadj.2 ((h.apply_eq_zero_iff (i := v (f r)) (j := v (f (r + 1)))).mp hB0)
    · have h1 : b' ≠ a' + 1 := fun he ↦ by
        by_cases ha' : a' = Fin.last L
        · rw [ha', Fin.last_add_one] at he; exact hconL (Or.inr ⟨he, ha'⟩)
        · apply hne.1; rw [← Fin.castSucc_add_one_of_ne_last ha', he]
      have h2 : a' ≠ b' + 1 := fun he ↦ by
        by_cases hb' : b' = Fin.last L
        · rw [hb', Fin.last_add_one] at he; exact hconL (Or.inl ⟨he, hb'⟩)
        · apply hne.2; rw [← Fin.castSucc_add_one_of_ne_last hb', he]
      exact arc_not_adj_of_not_consecutive_sub h k hk hv ht f hf0 hfS r h1 h2 hadj
  · rw [hw_cast, hw_last, h.diagram_graph_adj_iff] at hadj
    have ha0 : a'.val ≠ 0 := fun ha0' ↦ by
      have hz : a' = 0 := Fin.ext ha0'
      exact hne.2 (by rw [hz, Fin.castSucc_zero, Fin.last_add_one])
    have hal : a' ≠ Fin.last L := fun hal' ↦ hne.1 (by rw [hal', Fin.castSucc_last_add_one])
    have ha_lt : a'.val < L := Fin.val_lt_last hal
    exact f.add_notMem_range_of_lt_cyclicArcLength r (by omega) ha_lt ((hfS _).mp hadj.2)
  · rw [hw_last, hw_cast, h.diagram_graph_adj_iff] at hadj
    have hb0 : b'.val ≠ 0 := fun hb0' ↦ by
      have hz : b' = 0 := Fin.ext hb0'
      exact hne.1 (by rw [hz, Fin.castSucc_zero, Fin.last_add_one])
    have hbl : b' ≠ Fin.last L := fun hbl' ↦ hne.2 (by rw [hbl', Fin.castSucc_last_add_one])
    have hb_lt : b'.val < L := Fin.val_lt_last hbl
    exact f.add_notMem_range_of_lt_cyclicArcLength r (by omega) hb_lt
      ((hfS _).mp ((h.apply_eq_zero_iff (i := v (f r + (Nat.cast b'.val : Fin m)))
        (j := k)).not.mpr hadj.2))
  · exact h.diagram.graph.ne_of_adj hadj rfl

private theorem subcaseB_isChordlessCycle (h : B.IsSkewSymmetrizer s) (k : K)
    {m t : ℕ} [NeZero m] [NeZero t] {v : Fin m → K} (hk : k ∉ Set.range v)
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v) (ht : 2 ≤ t)
    (f : Fin t ↪o Fin m) (hf0 : f 0 = 0) (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hL : 2 ≤ f.cyclicArcLength r) (hB0 : B (v (f r)) (v (f (r + 1))) = 0) :
    let L := f.cyclicArcLength r
    let w : Fin (L + 2) → K :=
      fun j ↦ if j.val ≤ L then v (f r + (Nat.cast j.val : Fin m)) else k
    h.diagram.IsChordlessCycle w := by
  intro L w
  have hw_last : w (Fin.last (L + 1)) = k := by simp [w]
  have hw_cast (j : Fin (L + 1)) : w j.castSucc = v (f r + (Nat.cast j.val : Fin m)) := by
    simp [w, Nat.lt_succ_iff.mp j.isLt]
  have hw_inj : Function.Injective w := fun j₁ j₂ heq ↦ by
    rcases Fin.eq_castSucc_or_eq_last j₁ with ⟨j₁', rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j₂ with ⟨j₂', rfl⟩ | rfl
    · rw [hw_cast, hw_cast] at heq
      exact congrArg Fin.castSucc
        (f.injective_add_natCast_le_cyclicArcLength ht hf0 r (hv.injective heq))
    · rw [hw_cast, hw_last] at heq; exact False.elim (hk ⟨_, heq⟩)
    · rw [hw_last, hw_cast] at heq; exact False.elim (hk ⟨_, heq.symm⟩)
    · rfl
  have hk_adj (x : Fin m) (hx : x ∈ Set.range f) : h.diagram.graph.Adj (v x) k := by
    rw [h.diagram_graph_adj_iff]
    exact ⟨fun heq ↦ hk ⟨x, heq⟩, (hfS x).mpr hx⟩
  refine ⟨by omega, hw_inj, fun a b ↦ ⟨subcaseB_not_adj h k hk hv ht f hf0 hfS r hB0 a b, ?_⟩⟩
  have hadj_step (x y : Fin (L + 2)) (hy : y = x + 1) : h.diagram.graph.Adj (w x) (w y) := by
    subst hy
    rcases Fin.eq_castSucc_or_eq_last x with ⟨x', rfl⟩ | rfl
    · by_cases hx' : x' = Fin.last L
      · rw [hx', Fin.castSucc_last_add_one, hw_cast, hw_last, Fin.val_last]
        dsimp only [L]
        rw [f.add_cyclicArcLength hf0 r]
        exact hk_adj _ ⟨r + 1, rfl⟩
      · have hx_lt : x'.val < L := Fin.val_lt_last hx'
        rw [← Fin.castSucc_add_one_of_ne_last hx', hw_cast, hw_cast]
        rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hx')]
        exact (arc_hadj_succ h k hk hv f hfS r hL ⟨x'.val, hx_lt⟩).2
    · rw [Fin.last_add_one, hw_last, ← Fin.castSucc_zero, hw_cast, Fin.val_zero, Nat.cast_zero,
        add_zero]
      exact (hk_adj _ ⟨r, rfl⟩).symm
  rintro (rfl | rfl)
  · exact hadj_step a (a + 1) rfl
  · exact (hadj_step b (b + 1) rfl).symm

private theorem subcaseB_bridge_edge (h : B.IsSkewSymmetrizer s) {k : K}
    {m t : ℕ} [NeZero m] [NeZero t] {v : Fin m → K}
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (ht : 2 ≤ t) (f : Fin t ↪o Fin m) (hf0 : f 0 = 0)
    (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hL : 2 ≤ f.cyclicArcLength r) (hB0 : B (v (f r)) (v (f (r + 1))) = 0)
    (h1 : B (v (f r)) k < 0) (h2 : 0 < B (v (f (r + 1))) k) :
    (h.matrixMutation k).diagram.edge (v (f (r + 1))) (v (f r)) ∧
      f r = f (r + 1) + 1 ∧ f.cyclicArcLength r = m - 1 := by
  set B' := TauCeti.matrixMutation (Function.Embedding.refl K) B k
  set h' := h.matrixMutation k
  have hfr_ne : v (f r) ≠ k := fun heq ↦
    (hfS (f r)).mpr ⟨r, rfl⟩ (by rw [heq]; exact h.apply_self k)
  have hfr1_ne : v (f (r + 1)) ≠ k := fun heq ↦
    (hfS (f (r + 1))).mpr ⟨r + 1, rfl⟩ (by rw [heq]; exact h.apply_self k)
  have hmut1 : B' (v (f r)) (v (f (r + 1))) =
      (B (v (f r)) k)⁺ * (B k (v (f (r + 1))))⁺ -
        (B (v (f r)) k)⁻ * (B k (v (f (r + 1))))⁻ := by
    dsimp only [B']
    rw [matrixMutation_apply_of_ne (row := Function.Embedding.refl K) hfr_ne hfr1_ne,
      Function.Embedding.refl_apply, hB0, zero_add]
  have h2' : B k (v (f (r + 1))) < 0 := (h.apply_pos_iff (i := v (f (r + 1))) (j := k)).mp h2
  have hB'neg : B' (v (f r)) (v (f (r + 1))) < 0 := by
    rw [hmut1, posPart_eq_zero.mpr h1.le, zero_mul, zero_sub,
      negPart_eq_neg.mpr h1.le, negPart_eq_neg.mpr h2'.le]
    exact neg_lt_zero.mpr (mul_pos (neg_pos.mpr h1) (neg_pos.mpr h2'))
  have hedge : h'.diagram.edge (v (f (r + 1))) (v (f r)) := by
    rw [h'.diagram_edge_iff]
    exact (h'.apply_pos_iff (i := v (f (r + 1))) (j := v (f r))).mpr hB'neg
  have hadj' : h'.diagram.graph.Adj (v (f r)) (v (f (r + 1))) := by
    rw [h'.diagram_graph_adj_iff]
    exact ⟨hv.injective.ne (f.injective.ne (TauCeti.add_one_ne_self ht r).symm), hB'neg.ne⟩
  have hfr_eq : f r = f (r + 1) + 1 := by
    rcases (hv.adj_iff (f r) (f (r + 1))).mp hadj' with hlt | heq
    · exfalso
      rw [← f.add_cyclicArcLength hf0 r] at hlt
      have hlt' := f.cyclicArcLength_lt ht hf0 r
      have hval : f.cyclicArcLength r = 1 := by
        simpa [Fin.ext_iff, Nat.mod_eq_of_lt hlt', Nat.mod_eq_of_lt (by omega : 1 < m)]
          using add_left_cancel hlt
      omega
    · exact heq
  have hLm : f.cyclicArcLength r = m - 1 := by
    have h1' : (Nat.cast (f.cyclicArcLength r) : Fin m) + 1 = 0 := by
      have hsum := f.add_cyclicArcLength hf0 r
      rw [hfr_eq, add_assoc] at hsum
      rw [add_comm]
      exact add_left_cancel (hsum.trans (add_zero _).symm)
    rw [Fin.add_one_eq_zero_iff, Fin.val_natCast,
      Nat.mod_eq_of_lt (f.cyclicArcLength_lt ht hf0 r)] at h1'
    omega
  exact ⟨hedge, hfr_eq, hLm⟩

private theorem oriented_of_k_notMem_range_subcaseB_arc_edge (h : B.IsSkewSymmetrizer s)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K) {m t : ℕ} [NeZero m] [NeZero t]
    {v : Fin m → K} (hk : k ∉ Set.range v) (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (ht : 2 ≤ t) (f : Fin t ↪o Fin m) (hf0 : f 0 = 0)
    (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hL : 2 ≤ f.cyclicArcLength r) (hB0 : B (v (f r)) (v (f (r + 1))) = 0)
    (h1 : B (v (f r)) k < 0) :
    ∀ j : Fin (f.cyclicArcLength r),
      (h.matrixMutation k).diagram.edge (v (f r + (Nat.cast j.val : Fin m)))
        (v (f r + (Nat.cast (j.val + 1) : Fin m))) := by
  intro j
  rcases (ExchangeDiagram.allChordlessCyclesOriented_def h.diagram).mp hori
    (subcaseB_isChordlessCycle h k hk hv ht f hf0 hfS r hL hB0) with hfwd | hbwd
  · have hstep := hfwd (Fin.castAdd 1 (Fin.castSucc j))
    have hj_lt : j.val < f.cyclicArcLength r := j.isLt
    have hval : ((Fin.castAdd 1 (Fin.castSucc j) : Fin (f.cyclicArcLength r + 2)) + 1).val =
        j.val + 1 := by
      rw [Fin.val_add_one_of_lt' (by simp only [Fin.val_castAdd, Fin.val_castSucc]; omega)]
      simp only [Fin.val_castAdd, Fin.val_castSucc]
    simp only [Fin.val_castAdd, Fin.val_castSucc, hj_lt.le, hval, Nat.succ_le_of_lt hj_lt,
      ite_true] at hstep
    have heq := (arc_hadj_succ h k hk hv f hfS r hL j).1
    rw [(h.matrixMutation k).diagram_edge_iff, heq, ← h.diagram_edge_iff]
    exact hstep
  · exfalso
    have h0l := hbwd (Fin.last (f.cyclicArcLength r + 1))
    have hnotle : ¬(f.cyclicArcLength r + 1 ≤ f.cyclicArcLength r) := by omega
    rw [Fin.last_add_one, Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_last] at h0l
    simp only [Nat.zero_le, hnotle, ite_true, ite_false, h.diagram_edge_iff] at h0l
    linarith

private theorem oriented_of_k_notMem_range_subcaseB_pos (h : B.IsSkewSymmetrizer s)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K) {m t : ℕ} [NeZero m] [NeZero t]
    {v : Fin m → K} (hk : k ∉ Set.range v) (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (ht : 2 ≤ t) (f : Fin t ↪o Fin m) (hf0 : f 0 = 0)
    (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hL : 2 ≤ f.cyclicArcLength r) (hB0 : B (v (f r)) (v (f (r + 1))) = 0)
    (h1 : B (v (f r)) k < 0) (h2 : 0 < B (v (f (r + 1))) k) :
    ∀ a : Fin m, (h.matrixMutation k).diagram.edge (v a) (v (a + 1)) := by
  have hm_edge := oriented_of_k_notMem_range_subcaseB_arc_edge h hori k hk hv ht f hf0 hfS r hL
    hB0 h1
  obtain ⟨hedge, hfr_eq, hLm⟩ := subcaseB_bridge_edge h hv ht f hf0 hfS r hL hB0 h1 h2
  intro a
  by_cases ha : a = f (r + 1)
  · subst ha; rwa [← hfr_eq]
  · let d := (a - f r).val
    have hd_lt : d < f.cyclicArcLength r := by
      rw [hLm]
      have hm1 : 1 < m := by have := f.cyclicArcLength_lt ht hf0 r; omega
      have hne_last : (a - f r).val ≠ m - 1 := fun h' ↦ ha (by
        have hsum2 : a - f r + 1 = 0 := (Fin.add_one_eq_zero_iff (a - f r)).mpr (by omega)
        have hsum3 : a + 1 = f r := by
          rw [sub_add_eq_add_sub, sub_eq_zero] at hsum2
          exact hsum2
        rw [hfr_eq] at hsum3
        exact add_right_cancel hsum3)
      have := (a - f r).isLt
      omega
    have hstep := hm_edge ⟨d, hd_lt⟩
    simpa only [d, Fin.cast_val_eq_self, add_sub_cancel, Nat.cast_add, Nat.cast_one, ← add_assoc]
      using hstep

private theorem oriented_of_k_notMem_range_subcaseB (h : B.IsSkewSymmetrizer s)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K) {m t : ℕ} [NeZero m] [NeZero t]
    {v : Fin m → K} (hk : k ∉ Set.range v) (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (ht : 2 ≤ t) (f : Fin t ↪o Fin m) (hf0 : f 0 = 0)
    (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hL : 2 ≤ f.cyclicArcLength r) (hB0 : B (v (f r)) (v (f (r + 1))) = 0) :
    (∀ a : Fin m, (h.matrixMutation k).diagram.edge (v a) (v (a + 1))) ∨
      (∀ a : Fin m, (h.matrixMutation k).diagram.edge (v (a + 1)) (v a)) := by
  let L := f.cyclicArcLength r
  have hnotle : ¬(f.cyclicArcLength r + 1 ≤ f.cyclicArcLength r) := by omega
  obtain hfwd | hbwd := (ExchangeDiagram.allChordlessCyclesOriented_def h.diagram).mp hori
    (subcaseB_isChordlessCycle h k hk hv ht f hf0 hfS r hL hB0)
  · have hl0 := hfwd (Fin.last (L + 1)); have hcl := hfwd (Fin.castSucc (Fin.last L))
    rw [Fin.last_add_one, Fin.val_last, Fin.val_zero, Nat.cast_zero, add_zero] at hl0
    rw [Fin.castSucc_last_add_one, Fin.val_castSucc, Fin.val_last, Fin.val_last] at hcl
    dsimp only [L] at hl0 hcl
    simp only [Nat.zero_le, le_rfl, hnotle, ite_true, ite_false] at hl0 hcl
    rw [f.add_cyclicArcLength hf0 r] at hcl; rw [h.diagram_edge_iff] at hl0 hcl
    exact Or.inl (oriented_of_k_notMem_range_subcaseB_pos h hori k hk hv ht f hf0 hfS r hL hB0
      ((h.apply_pos_iff (i := k) (j := v (f r))).mp hl0) hcl)
  · have h0l := hbwd (Fin.last (L + 1)); have hlc := hbwd (Fin.castSucc (Fin.last L))
    rw [Fin.last_add_one, Fin.val_last, Fin.val_zero, Nat.cast_zero, add_zero] at h0l
    rw [Fin.castSucc_last_add_one, Fin.val_castSucc, Fin.val_last, Fin.val_last] at hlc
    dsimp only [L] at h0l hlc
    simp only [Nat.zero_le, le_rfl, hnotle, ite_true, ite_false] at h0l hlc
    rw [f.add_cyclicArcLength hf0 r] at hlc; rw [h.diagram_edge_iff] at h0l hlc
    have h_neg := (h.isChordlessCycle_diagram_neg_matrixMutation_iff k).mpr hv
    have hori_neg := h.allChordlessCyclesOriented_neg_diagram_iff.mpr hori
    have hfS_neg (a : Fin m) : (-B) (v a) k ≠ 0 ↔ a ∈ Set.range f := by simpa using hfS a
    have hres := oriented_of_k_notMem_range_subcaseB_pos h.neg hori_neg k hk h_neg ht f hf0 hfS_neg
      r hL (by simp [hB0]) (by simp [h0l])
      (by simpa using (h.apply_pos_iff (i := k) (j := v (f (r + 1)))).mp hlc)
    right; intro a
    simpa only [h.edge_diagram_neg_matrixMutation_iff] using hres a

private theorem subcaseA_one_opp (h : B.IsSkewSymmetrizer s)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K) {m t : ℕ} [NeZero m] [NeZero t]
    {v : Fin m → K} (hk : k ∉ Set.range v) (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (ht : 2 ≤ t) (f : Fin t ↪o Fin m) (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hfr1 : f (r + 1) = f r + 1) :
    (0 < B (v (f r)) k ∧ B (v (f (r + 1))) k < 0) ∨
      (B (v (f r)) k < 0 ∧ 0 < B (v (f (r + 1))) k) := by
  set B' := TauCeti.matrixMutation (Function.Embedding.refl K) B k
  set h' := h.matrixMutation k
  have hne : v (f r) ≠ v (f (r + 1)) :=
    hv.injective.ne (f.injective.ne (TauCeti.add_one_ne_self ht r).symm)
  have hfr_ne : v (f r) ≠ k := fun heq ↦ hk ⟨_, heq⟩
  have hfr1_ne : v (f (r + 1)) ≠ k := fun heq ↦ hk ⟨_, heq⟩
  have hBfr : B (v (f r)) k ≠ 0 := (hfS _).mpr ⟨r, rfl⟩
  have hBfr1 : B (v (f (r + 1))) k ≠ 0 := (hfS _).mpr ⟨r + 1, rfl⟩
  have hadj' : h'.diagram.graph.Adj (v (f r)) (v (f (r + 1))) := by
    rw [hfr1]; exact hv.adj_succ (f r)
  have hB'12 : B' (v (f r)) (v (f (r + 1))) ≠ 0 := (h'.diagram_graph_adj_iff.mp hadj').2
  by_contra! hnot
  have hsame : (0 < B (v (f r)) k ∧ 0 < B (v (f (r + 1))) k) ∨
      (B (v (f r)) k < 0 ∧ B (v (f (r + 1))) k < 0) := by
    rcases lt_or_gt_of_ne hBfr with h1 | h1 <;> rcases lt_or_gt_of_ne hBfr1 with h2 | h2
    · exact Or.inr ⟨h1, h2⟩
    · linarith [hnot.2 h1]
    · linarith [hnot.1 h1]
    · exact Or.inl ⟨h1, h2⟩
  have hBeq : B' (v (f r)) (v (f (r + 1))) = B (v (f r)) (v (f (r + 1))) := by
    dsimp only [B']
    rw [matrixMutation_apply_of_ne (row := Function.Embedding.refl K) hfr_ne hfr1_ne]
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h2' : B k (v (f (r + 1))) < 0 := (h.apply_pos_iff (i := v (f (r + 1))) (j := k)).mp h2
      simp [posPart_eq_zero.mpr h2'.le, negPart_eq_zero.mpr h1.le]
    · have h2' : 0 < B k (v (f (r + 1))) := (h.apply_pos_iff (i := k) (j := v (f (r + 1)))).mpr h2
      simp [posPart_eq_zero.mpr h1.le, negPart_eq_zero.mpr h2'.le]
  have hcyc := h.isChordlessCycle_three_of_ne_zero hne hfr_ne hfr1_ne (by rwa [← hBeq]) hBfr1
    ((h.apply_eq_zero_iff (i := v (f r)) (j := k)).not.mp hBfr)
  rw [ExchangeDiagram.allChordlessCyclesOriented_def] at hori
  rcases hori hcyc with hfwd | hbwd
  · have e1 : 0 < B (v (f (r + 1))) k := by simpa [Fin.reduceAdd, h.diagram_edge_iff] using hfwd 1
    have e2 : 0 < B k (v (f r)) := by simpa [Fin.reduceAdd, h.diagram_edge_iff] using hfwd 2
    rcases hsame with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith [(h.apply_pos_iff (i := k) (j := v (f r))).mp e2]
    · linarith
  · have e1 : 0 < B k (v (f (r + 1))) := by simpa [Fin.reduceAdd, h.diagram_edge_iff] using hbwd 1
    have e2 : 0 < B (v (f r)) k := by simpa [Fin.reduceAdd, h.diagram_edge_iff] using hbwd 2
    rcases hsame with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith [(h.apply_pos_iff (i := k) (j := v (f (r + 1)))).mp e1]
    · linarith

private theorem oriented_of_k_notMem_range_subcaseA_one (h : B.IsSkewSymmetrizer s)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K)
    (hA' : (TauCeti.matrixMutation (Function.Embedding.refl K) B k).IsQuasiCartanCompanion s
      (quasiCartanMutation B A k))
    (hpd' : (Matrix.of fun i j ↦ (s i : ℚ) * ((quasiCartanMutation B A k i j : ℤ) : ℚ)).PosDef)
    {m t : ℕ} [NeZero m] [NeZero t] {v : Fin m → K} (hk : k ∉ Set.range v)
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (ht : 2 ≤ t) (f : Fin t ↪o Fin m) (hf0 : f 0 = 0)
    (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hL : f.cyclicArcLength r = 1) :
    ∏ s_1 : Fin (f.cyclicArcLength r),
      (-Int.sign (quasiCartanMutation B A k (v (f r + (Nat.cast s_1.val : Fin m)))
        (v (f r + (Nat.cast s_1.val : Fin m) + 1)))) =
      Int.sign (A (v (f r)) k) * Int.sign (A k (v (f (r + 1)))) := by
  set B' := TauCeti.matrixMutation (Function.Embedding.refl K) B k
  set h' := h.matrixMutation k
  have hfr1 : f (r + 1) = f r + 1 := by rw [← f.add_cyclicArcLength hf0 r, hL, Nat.cast_one]
  have hprod1 : ∏ s_1 : Fin (f.cyclicArcLength r),
      (-Int.sign (quasiCartanMutation B A k (v (f r + (Nat.cast s_1.val : Fin m)))
        (v (f r + (Nat.cast s_1.val : Fin m) + 1)))) =
      -Int.sign (quasiCartanMutation B A k (v (f r)) (v (f (r + 1)))) := by
    rw [hL, Fin.prod_univ_one]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, hfr1]
  rw [hprod1]
  have hne : v (f r) ≠ v (f (r + 1)) :=
    hv.injective.ne (f.injective.ne (TauCeti.add_one_ne_self ht r).symm)
  have hfr_ne : v (f r) ≠ k := fun heq ↦ hk ⟨_, heq⟩
  have hfr1_ne : v (f (r + 1)) ≠ k := fun heq ↦ hk ⟨_, heq⟩
  have hB'fr : B' (v (f r)) k ≠ 0 := by simpa [B'] using (hfS _).mpr ⟨r, rfl⟩
  have hB'fr1 : B' (v (f (r + 1))) k ≠ 0 := by simpa [B'] using (hfS _).mpr ⟨r + 1, rfl⟩
  have hadj' : h'.diagram.graph.Adj (v (f r)) (v (f (r + 1))) := by
    rw [hfr1]; exact hv.adj_succ (f r)
  have hB'12 : B' (v (f r)) (v (f (r + 1))) ≠ 0 := (h'.diagram_graph_adj_iff.mp hadj').2
  have hopp := subcaseA_one_opp h hori k hk hv ht f hfS r hfr1
  have htri' := hA'.sign_eq_sign_mul_sign_of_posDef h' hpd' hne hfr_ne hfr1_ne
    hB'12 hB'fr1 ((h'.apply_eq_zero_iff (i := v (f r)) (j := k)).not.mp hB'fr)
  rw [htri', quasiCartanMutation_apply_col B A hfr_ne, quasiCartanMutation_apply_row B A hfr1_ne]
  rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hk1 : ¬(0 < B k (v (f r))) := by
      linarith [(h.apply_pos_iff (i := v (f r)) (j := k)).mp h1]
    have hk2 : 0 < B k (v (f (r + 1))) := (h.apply_pos_iff (i := k) (j := v (f (r + 1)))).mpr h2
    simp [hk1, hk2]
  · have hk1 : 0 < B k (v (f r)) := (h.apply_pos_iff (i := k) (j := v (f r))).mpr h1
    have hk2 : ¬(0 < B k (v (f (r + 1)))) := by
      linarith [(h.apply_pos_iff (i := v (f (r + 1))) (j := k)).mp h2]
    simp [hk1, hk2]

private theorem subcaseA_ge_two_cyc (h : B.IsSkewSymmetrizer s) (k : K)
    {m t : ℕ} [NeZero m] [NeZero t] {v : Fin m → K} (hk : k ∉ Set.range v)
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v) (ht : 2 ≤ t)
    (f : Fin t ↪o Fin m) (hf0 : f 0 = 0)
    (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hL : 2 ≤ f.cyclicArcLength r) (hBne : B (v (f r)) (v (f (r + 1))) ≠ 0) :
    h.diagram.IsChordlessCycle
      (fun j : Fin (f.cyclicArcLength r + 1) ↦ v (f r + (Nat.cast j.val : Fin m))) := by
  let L := f.cyclicArcLength r
  let w : Fin (L + 1) → K := fun j ↦ v (f r + (Nat.cast j.val : Fin m))
  have hw_inj : Function.Injective w := fun j₁ j₂ heq ↦
    f.injective_add_natCast_le_cyclicArcLength ht hf0 r (hv.injective heq)
  refine ⟨by omega, hw_inj, fun a b ↦ ⟨fun hadj ↦ ?_, fun hcon ↦ ?_⟩⟩
  · by_contra! hne
    exact arc_not_adj_of_not_consecutive_sub h k hk hv ht f hf0 hfS r hne.1 hne.2 hadj
  · have hstep (x y : Fin (L + 1)) (hy : y = x + 1) : h.diagram.graph.Adj (w x) (w y) := by
      subst hy
      by_cases hx : x = Fin.last L
      · rw [hx, Fin.last_add_one]
        dsimp only [w, L]
        rw [Fin.val_last, f.add_cyclicArcLength hf0 r, Fin.val_zero, Nat.cast_zero, add_zero,
          h.diagram_graph_adj_iff]
        exact ⟨hv.injective.ne (f.injective.ne (TauCeti.add_one_ne_self ht r)),
          (h.apply_eq_zero_iff (i := v (f r)) (j := v (f (r + 1)))).not.mp hBne⟩
      · have hx_lt : x.val < L := Fin.val_lt_last hx
        simp only [w, Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hx)]
        exact (arc_hadj_succ h k hk hv f hfS r hL ⟨x.val, hx_lt⟩).2
    rcases hcon with rfl | rfl
    · exact hstep a (a + 1) rfl
    · exact (hstep b (b + 1) rfl).symm

private theorem oriented_of_k_notMem_range_subcaseA_ge_two (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef) (k : K)
    {m t : ℕ} [NeZero m] [NeZero t] {v : Fin m → K} (hk : k ∉ Set.range v)
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (ht : 2 ≤ t) (f : Fin t ↪o Fin m) (hf0 : f 0 = 0)
    (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hL : 2 ≤ f.cyclicArcLength r) (hBne : B (v (f r)) (v (f (r + 1))) ≠ 0) :
    ∏ s_1 : Fin (f.cyclicArcLength r),
      (-Int.sign (quasiCartanMutation B A k (v (f r + (Nat.cast s_1.val : Fin m)))
        (v (f r + (Nat.cast s_1.val : Fin m) + 1)))) =
      Int.sign (A (v (f r)) k) * Int.sign (A k (v (f (r + 1)))) := by
  let L := f.cyclicArcLength r
  let w : Fin (L + 1) → K := fun j ↦ v (f r + (Nat.cast j.val : Fin m))
  have hprod_w := hA.prod_neg_sign_eq_neg_one_of_posDef h hpd
    (subcaseA_ge_two_cyc h k hk hv ht f hf0 hfS r hL hBne)
  have hsplit : ∏ j : Fin (L + 1), (-Int.sign (A (w j) (w (j + 1)))) =
      (∏ j : Fin L, (-Int.sign (A (w j.castSucc) (w j.succ)))) *
        (-Int.sign (A (v (f (r + 1))) (v (f r)))) := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fin.coeSucc_eq_succ]
    · dsimp only [w, L]; rw [Fin.last_add_one, Fin.val_last, f.add_cyclicArcLength hf0 r]; simp
  rw [hsplit] at hprod_w
  have hA'eq : ∏ j : Fin L,
      (-Int.sign (quasiCartanMutation B A k (v (f r + (Nat.cast j.val : Fin m)))
        (v (f r + (Nat.cast j.val : Fin m) + 1)))) =
      ∏ j : Fin L, (-Int.sign (A (w j.castSucc) (w j.succ))) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hmutA := (mutated_entry_eq_of_not_both_in_S A h k (fun heq ↦ hk ⟨_, heq⟩)
      (fun heq ↦ hk ⟨_, heq⟩) (arc_succ_not_both_in_S f hfS r hL j)).2
    simp only [w, Fin.val_castSucc, Fin.val_succ]
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at hmutA ⊢; rw [hmutA]
  rw [hA'eq]
  have hne : v (f r) ≠ v (f (r + 1)) :=
    hv.injective.ne (f.injective.ne (TauCeti.add_one_ne_self ht r).symm)
  have htri := hA.sign_eq_sign_mul_sign_of_posDef h hpd hne (fun heq ↦ hk ⟨_, heq⟩)
    (fun heq ↦ hk ⟨_, heq⟩) hBne ((hfS _).mpr ⟨r + 1, rfl⟩)
    ((h.apply_eq_zero_iff (i := v (f r)) (j := k)).not.mp ((hfS _).mpr ⟨r, rfl⟩))
  have hAne : A (v (f (r + 1))) (v (f r)) ≠ 0 :=
    (hA.apply_eq_zero_iff hne.symm).not.mpr (h.apply_eq_zero_iff.not.mp hBne)
  calc ∏ j : Fin L, (-Int.sign (A (w j.castSucc) (w j.succ)))
      = (∏ j : Fin L, (-Int.sign (A (w j.castSucc) (w j.succ)))) *
          ((-Int.sign (A (v (f (r + 1))) (v (f r)))) *
            (-Int.sign (A (v (f (r + 1))) (v (f r))))) := by
        rw [neg_mul_neg, Int.sign_mul_self_of_ne_zero hAne, mul_one]
    _ = Int.sign (A (v (f r)) (v (f (r + 1)))) := by
        rw [← mul_assoc, hprod_w, hA.sign_symm h]; ring
    _ = Int.sign (A (v (f r)) k) * Int.sign (A k (v (f (r + 1)))) := htri

private theorem oriented_of_k_notMem_range_subcaseA_false [Finite K] (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K)
    {m t : ℕ} [NeZero m] [NeZero t] {v : Fin m → K} (hk : k ∉ Set.range v)
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (ht : 2 ≤ t) (f : Fin t ↪o Fin m) (hf0 : f 0 = 0)
    (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (hBcase : ∀ r : Fin t, 2 ≤ f.cyclicArcLength r → B (v (f r)) (v (f (r + 1))) ≠ 0) : False := by
  have htri : ∀ {u : Fin 3 → K}, h.diagram.IsChordlessCycle u →
      (∀ a : Fin 3, h.diagram.edge (u a) (u (a + 1))) ∨
        (∀ a : Fin 3, h.diagram.edge (u (a + 1)) (u a)) :=
    (ExchangeDiagram.allChordlessCyclesOriented_def _).mp hori
  have hA' := hA.matrixMutation h hpd htri k
  have hpd' := hA.posDef_quasiCartanMutation h hpd k
  have hcyc := hA'.prod_neg_sign_eq_neg_one_of_posDef (h.matrixMutation k) hpd' hv
  have harc (r : Fin t) :
      ∏ s_1 : Fin (f.cyclicArcLength r),
        (-Int.sign (quasiCartanMutation B A k (v (f r + (Nat.cast s_1.val : Fin m)))
          (v (f r + (Nat.cast s_1.val : Fin m) + 1)))) =
        Int.sign (A (v (f r)) k) * Int.sign (A k (v (f (r + 1)))) := by
    rcases (by have := f.one_le_cyclicArcLength r; omega :
        f.cyclicArcLength r = 1 ∨ 2 ≤ f.cyclicArcLength r) with h1 | h2
    · exact oriented_of_k_notMem_range_subcaseA_one h hori k hA' hpd' hk hv ht f hf0 hfS r h1
    · exact oriented_of_k_notMem_range_subcaseA_ge_two h hA hpd k hk hv ht f hf0 hfS r h2
        (hBcase r h2)
  have hprod_eq : ∏ a : Fin m, (-Int.sign (quasiCartanMutation B A k (v a) (v (a + 1)))) = 1 := by
    rw [f.prod_univ_eq_prod_cyclicArc hf0]
    simp_rw [harc, hA.sign_symm h k]
    refine Equiv.Perm.prod_mul_eq_one_of_mul_self_eq_one (Equiv.addRight (1 : Fin t))
      (fun r ↦ Int.sign (A k (v (f r)))) fun r ↦ ?_
    have hAne : A k (v (f r)) ≠ 0 :=
      (hA.apply_eq_zero_iff_symm h).not.mpr
        (((hA.apply_eq_zero_iff (fun heq ↦ hk ⟨_, heq⟩)).not).mpr ((hfS _).mpr ⟨r, rfl⟩))
    exact Int.sign_mul_self_of_ne_zero hAne
  linarith

private theorem oriented_of_k_notMem_range_rotated [Finite K] (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K)
    {m : ℕ} [NeZero m] {v : Fin m → K} (hk : k ∉ Set.range v)
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (h0pos : 0 < B (v 0) k) (hex_neg : ∃ b : Fin m, B (v b) k < 0) :
    (∀ a : Fin m, (h.matrixMutation k).diagram.edge (v a) (v (a + 1))) ∨
      (∀ a : Fin m, (h.matrixMutation k).diagram.edge (v (a + 1)) (v a)) := by
  let S : Finset (Fin m) := Finset.univ.filter (fun a ↦ B (v a) k ≠ 0)
  have h0S : (0 : Fin m) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0pos.ne'⟩
  have ht2 : 2 ≤ S.card := by
    obtain ⟨b, hb⟩ := hex_neg
    have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb.ne⟩
    have hb0 : b ≠ 0 := fun heq ↦ by rw [heq] at hb; linarith
    exact Finset.one_lt_card.mpr ⟨b, hbS, 0, h0S, hb0⟩
  have : NeZero S.card := ⟨by omega⟩
  let f : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
  have hf0 : f 0 = 0 := by
    rw [← Fin.mk_zero' S.card, Finset.orderEmbOfFin_zero rfl (by omega)]
    exact le_antisymm (Finset.min'_le S 0 h0S) (Fin.zero_le _)
  have hfS (a : Fin m) : B (v a) k ≠ 0 ↔ a ∈ Set.range f := by
    rw [Finset.range_orderEmbOfFin]; simp [S]
  by_cases hBcase : ∃ r : Fin S.card, 2 ≤ f.cyclicArcLength r ∧ B (v (f r)) (v (f (r + 1))) = 0
  · obtain ⟨r, hLr, hB0⟩ := hBcase
    exact oriented_of_k_notMem_range_subcaseB h hori k hk hv ht2 f hf0 hfS r hLr hB0
  · push Not at hBcase
    exact False.elim (oriented_of_k_notMem_range_subcaseA_false h hA hpd hori k hk hv ht2 f hf0
      hfS hBcase)

private theorem oriented_of_k_notMem_range [Finite K] (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K)
    {m : ℕ} [NeZero m] {v : Fin m → K} (hk : k ∉ Set.range v)
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v) :
    (∀ a : Fin m, (h.matrixMutation k).diagram.edge (v a) (v (a + 1))) ∨
      (∀ a : Fin m, (h.matrixMutation k).diagram.edge (v (a + 1)) (v a)) := by
  by_cases hsame : (∀ a : Fin m, 0 ≤ B (v a) k) ∨ (∀ a : Fin m, B (v a) k ≤ 0)
  · exact oriented_of_k_notMem_range_same_sign h hori k hk hv hsame
  · rw [not_or, not_forall, not_forall] at hsame
    obtain ⟨⟨b₀, hb₀⟩, ⟨a₀, ha₀⟩⟩ := hsame
    have h0pos : 0 < B (v (a₀ + 0)) k := by simpa using not_le.mp ha₀
    have hex_neg : ∃ b : Fin m, B (v (a₀ + b)) k < 0 := ⟨b₀ - a₀, by simpa using not_le.mp hb₀⟩
    have hk' : k ∉ Set.range (v ∘ Equiv.addLeft a₀) := fun ⟨a, ha⟩ ↦ hk ⟨a₀ + a, ha⟩
    exact ((h.matrixMutation k).diagram.oriented_rotate_iff v a₀).mp
      (oriented_of_k_notMem_range_rotated h hA hpd hori k hk' (hv.rotate a₀) h0pos hex_neg)

/-- If `B` has a positive definite quasi-Cartan companion `A` and every chordless cycle in
`h.diagram` is oriented, then every chordless cycle in `(h.matrixMutation k).diagram` is also
oriented. -/
theorem allChordlessCyclesOriented_matrixMutation [Finite K] (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K) :
    (h.matrixMutation k).diagram.AllChordlessCyclesOriented := by
  rw [ExchangeDiagram.allChordlessCyclesOriented_def]
  intro m _ v hv
  by_cases hk : k ∈ Set.range v
  · exact h.oriented_of_isChordlessCycle_matrixMutation_of_mem_range hA hpd hori k hk hv
  · exact oriented_of_k_notMem_range h hA hpd hori k hk hv

end OrientationPreservation

end Matrix.IsSkewSymmetrizer
