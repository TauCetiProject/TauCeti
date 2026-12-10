/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.QuasiCartan.Mutation

import TauCeti.Data.Fin.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preservation of chordless-cycle orientation under mutation

This module completes Barot–Geiss–Zelevinsky's orientation-preservation lemma for chordless cycles
disjoint from the mutated vertex `k`, combining it with
`Matrix.IsSkewSymmetrizer.isChordlessCycle_oriented_matrixMutation_of_mem_range` to obtain the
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

section OrientationHelpers

variable {K : Type*} {B : Matrix K K ℤ} {s : K → ℤ} {A : Matrix K K ℤ}

private theorem diagram_graph_adj_iff (h : B.IsSkewSymmetrizer s) {x y : K} :
    h.diagram.graph.Adj x y ↔ x ≠ y ∧ B x y ≠ 0 := by
  classical
  rw [h.diagram_graph, diagramGraph_adj]
  refine and_congr_right fun hne ↦ ?_
  simp [hne, hne.symm, h.apply_eq_zero_iff (i := x) (j := y)]

private theorem sign_sq_of_ne_zero {x : ℤ} (hx : x ≠ 0) :
    Int.sign x * Int.sign x = 1 := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · simp [Int.sign_eq_neg_one_of_neg hneg]
  · simp [Int.sign_eq_one_of_pos hpos]

private theorem isChordlessCycle_three_of_ne_zero (h : B.IsSkewSymmetrizer s)
    {i j k : K} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hBij : B i j ≠ 0) (hBjk : B j k ≠ 0) (hBki : B k i ≠ 0) :
    h.diagram.IsChordlessCycle ![i, j, k] := by
  let v : Fin 3 → K := ![i, j, k]
  have hv_inj : Function.Injective v := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [v]
  have hadj (a b : Fin 3) (hab : a ≠ b) : h.diagram.graph.Adj (v a) (v b) := by
    rw [h.diagram_graph_adj_iff]
    refine ⟨hv_inj.ne hab, ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [v, h.apply_eq_zero_iff]
  refine ⟨le_rfl, hv_inj, fun a b ↦ ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩⟩
  · have hab : a ≠ b := fun he ↦ h.diagram.graph.ne_of_adj h' (congrArg v he)
    fin_cases a <;> fin_cases b <;> simp_all
  · rcases h' with rfl | rfl
    · exact hadj _ _ (by revert a; decide)
    · exact hadj _ _ (by revert b; decide)

end OrientationHelpers

section OrientationPreservation

open Fin.NatCast

variable {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ} {A : Matrix K K ℤ}

private theorem diagram_neg_matrixMutation (h : B.IsSkewSymmetrizer s) (k : K) :
    (h.neg.matrixMutation k).diagram = -(h.matrixMutation k).diagram := by
  rw [h.neg.diagram_matrixMutation, h.diagram_matrixMutation, h.diagram_neg,
    ExchangeDiagram.mutation_neg]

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

private def arcEnd (m t : ℕ) (f : Fin t → Fin m) (r : ℕ) : ℕ :=
  if hr : r < t then (f ⟨r, hr⟩).val else m

private def arcLen (m t : ℕ) (f : Fin t → Fin m) (r : Fin t) : ℕ :=
  arcEnd m t f (r.val + 1) - (f r).val

private theorem arcLen_pos {m t : ℕ} (f : Fin t ↪o Fin m) (r : Fin t) :
    1 ≤ arcLen m t f r := by
  dsimp only [arcLen, arcEnd]
  split_ifs with h1
  · have hlt : f r < f ⟨r.val + 1, h1⟩ := f.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self _))
    omega
  · have := (f r).isLt
    omega

private theorem arcLen_lt {m t : ℕ} [NeZero m] [NeZero t] (ht : 2 ≤ t)
    (f : Fin t ↪o Fin m) (hf0 : f 0 = 0) (r : Fin t) : arcLen m t f r < m := by
  dsimp only [arcLen, arcEnd]
  split_ifs with h1
  · have := (f ⟨r.val + 1, h1⟩).isLt
    omega
  · have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0, Fin.val_zero] at h1; omega
    have hlt : f 0 < f r := f.strictMono (Fin.pos_iff_ne_zero.mpr hr0)
    rw [hf0] at hlt
    have : 0 < (f r).val := hlt
    omega

private theorem f_add_arcLen {m t : ℕ} [NeZero m] [NeZero t]
    (f : Fin t ↪o Fin m) (hf0 : f 0 = 0) (r : Fin t) :
    f r + (Nat.cast (arcLen m t f r) : Fin m) = f (r + 1) := by
  dsimp only [arcLen, arcEnd]
  split_ifs with hr1
  · have hr_eq : (r + 1 : Fin t) = ⟨r.val + 1, hr1⟩ := by
      ext; rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hr1]
    have hle : (f r).val ≤ (f ⟨r.val + 1, hr1⟩).val :=
      f.le_iff_le.mpr (Fin.le_def.mpr (Nat.le_succ _))
    rw [hr_eq]
    ext
    rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod, Nat.add_sub_cancel' hle,
      Nat.mod_eq_of_lt (f ⟨r.val + 1, hr1⟩).isLt]
  · rw [(Fin.add_one_eq_zero_iff r).mpr (by have := r.isLt; omega), hf0]
    ext
    rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod, Nat.add_sub_cancel' (f r).isLt.le,
      Nat.mod_self, Fin.val_zero]

private theorem f_add_val_lt {m t : ℕ} [NeZero m] (f : Fin t ↪o Fin m) (r : Fin t) {s : ℕ}
    (hs : s < arcLen m t f r) :
    ((f r + (Nat.cast s : Fin m) : Fin m) : ℕ) = (f r).val + s := by
  have hbound : (f r).val + s < m := by
    dsimp only [arcLen, arcEnd] at hs
    split_ifs at hs with h1
    · have := (f ⟨r.val + 1, h1⟩).isLt; omega
    · omega
  rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod, Nat.mod_eq_of_lt hbound]

private theorem f_add_notMem_range {m t : ℕ} [NeZero m] (f : Fin t ↪o Fin m) (r : Fin t) {s : ℕ}
    (hs1 : 1 ≤ s) (hs2 : s < arcLen m t f r) :
    f r + (Nat.cast s : Fin m) ∉ Set.range f := by
  rintro ⟨r', hr'⟩
  have hval := f_add_val_lt f r hs2
  rw [← hr'] at hval
  have hlt : f r < f r' := Fin.lt_def.mpr (by rw [hval]; omega)
  have hrlt : r < r' := f.lt_iff_lt.mp hlt
  dsimp only [arcLen, arcEnd] at hs2
  split_ifs at hs2 with h1
  · have hle : (⟨r.val + 1, h1⟩ : Fin t) ≤ r' := Fin.le_def.mpr hrlt
    have hfle : (f ⟨r.val + 1, h1⟩).val ≤ (f r').val := f.le_iff_le.mpr hle
    omega
  · have := r'.isLt; have := Fin.lt_def.mp hrlt; omega

private theorem prod_arc_interval {m t : ℕ} [NeZero m] (f : Fin t ↪o Fin m)
    (g : Fin m → ℤ) {q : ℕ} (hq : q < t) :
    ∏ a ∈ Finset.univ.filter (fun a : Fin m ↦
        arcEnd m t f q ≤ a.val ∧ a.val < arcEnd m t f (q + 1)), g a =
      ∏ s : Fin (arcLen m t f ⟨q, hq⟩), g (f ⟨q, hq⟩ + (Nat.cast s.val : Fin m)) := by
  let r₀ : Fin t := ⟨q, hq⟩
  have hr0 : (f r₀).val = arcEnd m t f q := by simp [arcEnd, hq, r₀]
  refine (Finset.prod_bij (fun s _ ↦ f r₀ + (Nat.cast s.val : Fin m))
    (fun s _ ↦ by
      have hv := f_add_val_lt f r₀ s.isLt
      have hs : s.val < arcEnd m t f (q + 1) - (f r₀).val := s.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv]
      omega)
    (fun s₁ _ s₂ _ heq ↦ by
      have h1 := f_add_val_lt f r₀ s₁.isLt; have h2 := f_add_val_lt f r₀ s₂.isLt
      rw [heq] at h1; ext; omega)
    (fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hs : a.val - (f r₀).val < arcLen m t f r₀ := by
        rw [arcLen, show r₀.val + 1 = q + 1 from rfl]; omega
      refine ⟨⟨a.val - (f r₀).val, hs⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only; rw [f_add_val_lt f r₀ hs]; omega)
    (fun _ _ ↦ rfl)).symm

private theorem prod_univ_eq_prod_arc_aux {m t : ℕ} [NeZero m] [NeZero t] (f : Fin t ↪o Fin m)
    (hf0 : f 0 = 0) (g : Fin m → ℤ) :
    ∀ q ≤ t, ∏ a ∈ Finset.univ.filter (fun a : Fin m ↦ a.val < arcEnd m t f q), g a =
      ∏ r ∈ Finset.univ.filter (fun r : Fin t ↦ r.val < q),
        ∏ s : Fin (arcLen m t f r), g (f r + (Nat.cast s.val : Fin m)) := by
  intro q hqt
  have := NeZero.pos t
  induction q with
  | zero =>
    have h0 : arcEnd m t f 0 = 0 := by
      dsimp only [arcEnd]; split_ifs with hlt
      · rw [show (⟨0, hlt⟩ : Fin t) = 0 from rfl, hf0, Fin.val_zero]
      · omega
    simp [h0]
  | succ q ih =>
    have hqt' : q < t := hqt
    let r₀ : Fin t := ⟨q, hqt'⟩
    have hle : arcEnd m t f q ≤ arcEnd m t f (q + 1) := by
      dsimp only [arcEnd]
      simp only [hqt', dite_true]
      split_ifs with h1
      · exact f.le_iff_le.mpr (Fin.le_def.mpr (Nat.le_succ _))
      · exact (f r₀).isLt.le
    have hsplit : Finset.univ.filter (fun a : Fin m ↦ a.val < arcEnd m t f (q + 1)) =
        Finset.univ.filter (fun a : Fin m ↦ a.val < arcEnd m t f q) ∪
          Finset.univ.filter (fun a : Fin m ↦
            arcEnd m t f q ≤ a.val ∧ a.val < arcEnd m t f (q + 1)) := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdisj : Disjoint (Finset.univ.filter (fun a : Fin m ↦ a.val < arcEnd m t f q))
        (Finset.univ.filter (fun a : Fin m ↦
          arcEnd m t f q ≤ a.val ∧ a.val < arcEnd m t f (q + 1))) := by
      rw [Finset.disjoint_filter]; intro a _ h1 h2; omega
    have hrfil : Finset.univ.filter (fun r : Fin t ↦ r.val < q + 1) =
        insert r₀ (Finset.univ.filter (fun r : Fin t ↦ r.val < q)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, r₀]; omega
    rw [hsplit, Finset.prod_union hdisj, ih hqt'.le, prod_arc_interval f g hqt', hrfil,
      Finset.prod_insert (by simp [r₀]), mul_comm]

private theorem prod_univ_eq_prod_arc {m t : ℕ} [NeZero m] [NeZero t] (f : Fin t ↪o Fin m)
    (hf0 : f 0 = 0) (g : Fin m → ℤ) :
    ∏ a : Fin m, g a =
      ∏ r : Fin t, ∏ s : Fin (arcLen m t f r), g (f r + (Nat.cast s.val : Fin m)) := by
  have h := prod_univ_eq_prod_arc_aux f hf0 g t le_rfl
  rwa [show Finset.univ.filter (fun a : Fin m ↦ a.val < arcEnd m t f t) = Finset.univ by
      ext a; simp [arcEnd],
    show Finset.univ.filter (fun r : Fin t ↦ r.val < t) = Finset.univ by ext r; simp] at h

private theorem prod_sign_adj_eq_one {t : ℕ} [NeZero t] (σ : Fin t → ℤ)
    (hσ : ∀ r, σ r = 1 ∨ σ r = -1) :
    ∏ r : Fin t, (σ r * σ (r + 1)) = 1 := by
  rw [Finset.prod_mul_distrib, Fintype.prod_equiv (Equiv.addRight (1 : Fin t))
    (fun r ↦ σ (r + 1)) σ (fun _ ↦ rfl), ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun r _ ↦ by rcases hσ r with h1 | h1 <;> simp [h1]

private theorem arc_subcycle_ne_last {m t : ℕ} [NeZero m] [NeZero t] (ht : 2 ≤ t)
    (f : Fin t ↪o Fin m) (hf0 : f 0 = 0) (r : Fin t) {j : Fin (arcLen m t f r + 1)}
    (hj : j ≠ Fin.last (arcLen m t f r)) :
    f r + (Nat.cast (arcLen m t f r) : Fin m) ≠ f r + (Nat.cast j.val : Fin m) := by
  intro heq
  have hj' : j.val < arcLen m t f r := by have := j.isLt; simp [Fin.ext_iff] at hj; omega
  by_cases hj0 : j.val = 0
  · rw [f_add_arcLen f hf0 r, hj0, Nat.cast_zero, add_zero] at heq
    exact TauCeti.add_one_ne_self ht r (f.injective heq)
  · exact f_add_notMem_range f r (by omega) hj' ⟨r + 1, by
      rw [← f_add_arcLen f hf0 r, heq]⟩

private theorem arc_subcycle_inj {m t : ℕ} [NeZero m] [NeZero t] (ht : 2 ≤ t)
    (f : Fin t ↪o Fin m) (hf0 : f 0 = 0) (r : Fin t) :
    Function.Injective (fun j : Fin (arcLen m t f r + 1) ↦ f r + (Nat.cast j.val : Fin m)) := by
  intro j₁ j₂ heq
  rcases eq_or_ne j₁ (Fin.last (arcLen m t f r)) with rfl | hj1 <;>
    rcases eq_or_ne j₂ (Fin.last (arcLen m t f r)) with rfl | hj2
  · rfl
  · exact False.elim (arc_subcycle_ne_last ht f hf0 r hj2 heq)
  · exact False.elim (arc_subcycle_ne_last ht f hf0 r hj1 heq.symm)
  · have hj1' : j₁.val < arcLen m t f r := by have := j₁.isLt; simp [Fin.ext_iff] at hj1; omega
    have hj2' : j₂.val < arcLen m t f r := by have := j₂.isLt; simp [Fin.ext_iff] at hj2; omega
    have h1 := f_add_val_lt f r hj1'; have h2 := f_add_val_lt f r hj2'
    dsimp only at heq; rw [heq] at h1; ext; omega

private theorem arc_not_adj_of_not_consecutive {m t : ℕ} [NeZero m] [NeZero t] (ht : 2 ≤ t)
    (f : Fin t ↪o Fin m) (hf0 : f 0 = 0) (r : Fin t) {j₁ j₂ : Fin (arcLen m t f r + 1)}
    (h1 : j₂ ≠ j₁ + 1) (h2 : j₁ ≠ j₂ + 1) :
    (Nat.cast j₂.val : Fin m) ≠ (Nat.cast j₁.val : Fin m) + 1 ∧
      (Nat.cast j₁.val : Fin m) ≠ (Nat.cast j₂.val : Fin m) + 1 := by
  have hm := arcLen_lt ht f hf0 r
  have hstep (x y : Fin (arcLen m t f r + 1)) (hxy : y ≠ x + 1) :
      (Nat.cast y.val : Fin m) ≠ (Nat.cast x.val : Fin m) + 1 := by
    intro heq
    have hx := Nat.lt_succ_iff.mp x.isLt
    have hy := Nat.lt_succ_iff.mp y.isLt
    have hval : y.val = (x.val + 1) % m := by
      have h' := congrArg Fin.val heq
      rwa [Fin.val_natCast, Fin.val_add, Fin.val_natCast, Fin.val_one', ← Nat.add_mod,
        Nat.mod_eq_of_lt (by omega : y.val < m)] at h'
    by_cases hxlast : x = Fin.last (arcLen m t f r)
    · rw [hxlast, Fin.val_last] at hval
      rcases (by omega : arcLen m t f r + 1 < m ∨ arcLen m t f r + 1 = m) with hlt | heq_m
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hzero : (arcLen m t f r + 1) % m = 0 :=
          (congrArg ((arcLen m t f r + 1) % ·) (Eq.symm heq_m)).trans (Nat.mod_self _)
        rw [hzero] at hval
        apply hxy; ext; rw [hxlast, Fin.last_add_one, Fin.val_zero]; exact hval
    · have hx_lt : x.val < arcLen m t f r := by
        have : x.val ≠ arcLen m t f r := fun h' ↦ hxlast (Fin.ext h')
        omega
      rw [Nat.mod_eq_of_lt (by omega : x.val + 1 < m)] at hval
      apply hxy; ext
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < arcLen m t f r + 1),
        Nat.mod_eq_of_lt (by omega)]
      exact hval
  exact ⟨hstep j₁ j₂ h1, hstep j₂ j₁ h2⟩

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

private theorem arc_hadj_succ (h : B.IsSkewSymmetrizer s) (k : K) {m : ℕ} [NeZero m]
    {v : Fin m → K} (hk : k ∉ Set.range v) (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    {t : ℕ} (f : Fin t ↪o Fin m) (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hL : 2 ≤ arcLen m t f r) (j : Fin (arcLen m t f r)) :
    (TauCeti.matrixMutation (Function.Embedding.refl K) B k
        (v (f r + (Nat.cast j.val : Fin m))) (v (f r + (Nat.cast (j.val + 1) : Fin m))) =
      B (v (f r + (Nat.cast j.val : Fin m))) (v (f r + (Nat.cast (j.val + 1) : Fin m)))) ∧
      h.diagram.graph.Adj (v (f r + (Nat.cast j.val : Fin m)))
        (v (f r + (Nat.cast (j.val + 1) : Fin m))) := by
  set h' := h.matrixMutation k
  have heq : TauCeti.matrixMutation (Function.Embedding.refl K) B k
      (v (f r + (Nat.cast j.val : Fin m))) (v (f r + (Nat.cast (j.val + 1) : Fin m))) =
      B (v (f r + (Nat.cast j.val : Fin m))) (v (f r + (Nat.cast (j.val + 1) : Fin m))) := by
    refine (mutated_entry_eq_of_not_both_in_S B h k
      (fun heq ↦ hk ⟨_, heq⟩) (fun heq ↦ hk ⟨_, heq⟩) ?_).1
    by_cases hj0 : j.val = 0
    · right; rw [← not_ne_iff, hfS, hj0, zero_add]; exact f_add_notMem_range f r le_rfl (by omega)
    · left; rw [← not_ne_iff, hfS]; exact f_add_notMem_range f r (by omega) (by omega)
  refine ⟨heq, ?_⟩
  rw [h.diagram_graph_adj_iff, ← heq, ← h'.diagram_graph_adj_iff]
  have hadj' := hv.adj_succ (f r + (Nat.cast j.val : Fin m))
  rwa [add_assoc, ← Nat.cast_add_one] at hadj'

omit [DecidableEq K] in
private theorem arc_not_both_in_S {B : Matrix K K ℤ} {m t : ℕ} [NeZero m]
    {v : Fin m → K} {k : K} (f : Fin t ↪o Fin m)
    (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) {a' b' : Fin (arcLen m t f r + 1)} (hne : a' ≠ b')
    (h1 : b' ≠ a' + 1) (h2 : a' ≠ b' + 1) :
    B (v (f r + (Nat.cast a'.val : Fin m))) k = 0 ∨
      B (v (f r + (Nat.cast b'.val : Fin m))) k = 0 := by
  classical
  by_cases ha0 : a'.val = 0 <;> by_cases hb0 : b'.val = 0
  · exact False.elim (hne (Fin.ext (ha0.trans hb0.symm)))
  · by_cases hbl : b' = Fin.last (arcLen m t f r)
    · exact False.elim (h2 (by rw [hbl, Fin.last_add_one]; exact Fin.ext ha0))
    · have hb_lt : b'.val < arcLen m t f r := by have := b'.isLt; simp [Fin.ext_iff] at hbl; omega
      right; rw [← not_ne_iff, hfS]; exact f_add_notMem_range f r (by omega) hb_lt
  · by_cases hal : a' = Fin.last (arcLen m t f r)
    · exact False.elim (h1 (by rw [hal, Fin.last_add_one]; exact Fin.ext hb0))
    · have ha_lt : a'.val < arcLen m t f r := by have := a'.isLt; simp [Fin.ext_iff] at hal; omega
      left; rw [← not_ne_iff, hfS]; exact f_add_notMem_range f r (by omega) ha_lt
  · by_cases hal : a' = Fin.last (arcLen m t f r)
    · have hbl : b' ≠ Fin.last (arcLen m t f r) := fun hbl ↦ hne (hal.trans hbl.symm)
      have hb_lt : b'.val < arcLen m t f r := by have := b'.isLt; simp [Fin.ext_iff] at hbl; omega
      right; rw [← not_ne_iff, hfS]; exact f_add_notMem_range f r (by omega) hb_lt
    · have ha_lt : a'.val < arcLen m t f r := by have := a'.isLt; simp [Fin.ext_iff] at hal; omega
      left; rw [← not_ne_iff, hfS]; exact f_add_notMem_range f r (by omega) ha_lt

private theorem arc_not_adj_of_not_consecutive_sub (h : B.IsSkewSymmetrizer s) (k : K)
    {m t : ℕ} [NeZero m] [NeZero t] {v : Fin m → K} (hk : k ∉ Set.range v)
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v) (ht : 2 ≤ t)
    (f : Fin t ↪o Fin m) (hf0 : f 0 = 0) (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) {a' b' : Fin (arcLen m t f r + 1)} (h1 : b' ≠ a' + 1) (h2 : a' ≠ b' + 1) :
    ¬h.diagram.graph.Adj (v (f r + (Nat.cast a'.val : Fin m)))
      (v (f r + (Nat.cast b'.val : Fin m))) := by
  set h' := h.matrixMutation k
  rcases eq_or_ne a' b' with rfl | hab'
  · exact fun hadj ↦ h.diagram.graph.ne_of_adj hadj rfl
  have hB_eq := (mutated_entry_eq_of_not_both_in_S B h k
    (fun heq ↦ hk ⟨_, heq⟩) (fun heq ↦ hk ⟨_, heq⟩)
    (arc_not_both_in_S f hfS r hab' h1 h2)).1
  have hnc := arc_not_adj_of_not_consecutive ht f hf0 r h1 h2
  have hnot' : ¬h'.diagram.graph.Adj (v (f r + (Nat.cast a'.val : Fin m)))
      (v (f r + (Nat.cast b'.val : Fin m))) := by
    rw [hv.adj_iff]
    rintro (he | he)
    · exact hnc.1 (add_left_cancel (by simpa only [add_assoc] using he))
    · exact hnc.2 (add_left_cancel (by simpa only [add_assoc] using he))
  rw [h'.diagram_graph_adj_iff] at hnot'
  rw [h.diagram_graph_adj_iff]
  rintro ⟨hne, hBne⟩
  exact hnot' ⟨hne, by rwa [hB_eq]⟩

private theorem subcaseB_not_adj (h : B.IsSkewSymmetrizer s) (k : K)
    {m t : ℕ} [NeZero m] [NeZero t] {v : Fin m → K} (hk : k ∉ Set.range v)
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v) (ht : 2 ≤ t)
    (f : Fin t ↪o Fin m) (hf0 : f 0 = 0) (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hB0 : B (v (f r)) (v (f (r + 1))) = 0) :
    let L := arcLen m t f r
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
        dsimp only [L] at hadj; rw [f_add_arcLen f hf0 r] at hadj
        exact hadj.2 hB0
      · rw [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_last] at hadj
        dsimp only [L] at hadj; rw [f_add_arcLen f hf0 r] at hadj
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
    have ha0 : a'.val ≠ 0 := fun ha0' ↦ hne.2 (by
      rw [show a' = 0 from Fin.ext ha0', Fin.castSucc_zero, Fin.last_add_one])
    have hal : a' ≠ Fin.last L := fun hal' ↦ hne.1 (by rw [hal', Fin.castSucc_last_add_one])
    have ha_lt : a'.val < L := by have := a'.isLt; simp [Fin.ext_iff] at hal; omega
    exact f_add_notMem_range f r (by omega) ha_lt ((hfS _).mp hadj.2)
  · rw [hw_last, hw_cast, h.diagram_graph_adj_iff] at hadj
    have hb0 : b'.val ≠ 0 := fun hb0' ↦ hne.1 (by
      rw [show b' = 0 from Fin.ext hb0', Fin.castSucc_zero, Fin.last_add_one])
    have hbl : b' ≠ Fin.last L := fun hbl' ↦ hne.2 (by rw [hbl', Fin.castSucc_last_add_one])
    have hb_lt : b'.val < L := by have := b'.isLt; simp [Fin.ext_iff] at hbl; omega
    exact f_add_notMem_range f r (by omega) hb_lt
      ((hfS _).mp ((h.apply_eq_zero_iff (i := v (f r + (Nat.cast b'.val : Fin m)))
        (j := k)).not.mpr hadj.2))
  · exact h.diagram.graph.ne_of_adj hadj rfl

private theorem subcaseB_isChordlessCycle (h : B.IsSkewSymmetrizer s) (k : K)
    {m t : ℕ} [NeZero m] [NeZero t] {v : Fin m → K} (hk : k ∉ Set.range v)
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v) (ht : 2 ≤ t)
    (f : Fin t ↪o Fin m) (hf0 : f 0 = 0) (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hL : 2 ≤ arcLen m t f r) (hB0 : B (v (f r)) (v (f (r + 1))) = 0) :
    let L := arcLen m t f r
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
      exact congrArg Fin.castSucc (arc_subcycle_inj ht f hf0 r (hv.injective heq))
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
        rw [f_add_arcLen f hf0 r]
        exact hk_adj _ ⟨r + 1, rfl⟩
      · have hx_lt : x'.val < L := by have := x'.isLt; simp [Fin.ext_iff] at hx'; omega
        rw [← Fin.castSucc_add_one_of_ne_last hx', hw_cast, hw_cast]
        have hval : (x' + 1 : Fin (L + 1)).val = x'.val + 1 := by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L + 1),
            Nat.mod_eq_of_lt (by omega)]
        rw [hval]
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
    (r : Fin t) (hL : 2 ≤ arcLen m t f r) (hB0 : B (v (f r)) (v (f (r + 1))) = 0)
    (h1 : B (v (f r)) k < 0) (h2 : 0 < B (v (f (r + 1))) k) :
    (h.matrixMutation k).diagram.edge (v (f (r + 1))) (v (f r)) ∧
      f r = f (r + 1) + 1 ∧ arcLen m t f r = m - 1 := by
  set B' := TauCeti.matrixMutation (Function.Embedding.refl K) B k
  set h' := h.matrixMutation k
  have hfr_ne : v (f r) ≠ k := fun heq ↦
    (hfS (f r)).mpr ⟨r, rfl⟩ (by rw [heq]; exact h.apply_self k)
  have hfr1_ne : v (f (r + 1)) ≠ k := fun heq ↦
    (hfS (f (r + 1))).mpr ⟨r + 1, rfl⟩ (by rw [heq]; exact h.apply_self k)
  have hmut1 : B' (v (f r)) (v (f (r + 1))) =
      (B (v (f r)) k)⁺ * (B k (v (f (r + 1))))⁺ -
        (B (v (f r)) k)⁻ * (B k (v (f (r + 1))))⁻ := by
    rw [show B' = TauCeti.matrixMutation (Function.Embedding.refl K) B k from rfl,
      matrixMutation_apply_of_ne (row := Function.Embedding.refl K) hfr_ne hfr1_ne,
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
      rw [← f_add_arcLen f hf0 r] at hlt
      have hval := congrArg Fin.val (add_left_cancel hlt)
      have hlt' := arcLen_lt ht f hf0 r
      have hm1 : 1 < m := by omega
      rw [Fin.val_natCast, Fin.val_one', Nat.mod_eq_of_lt hlt', Nat.mod_eq_of_lt hm1] at hval
      omega
    · exact heq
  have hLm : arcLen m t f r = m - 1 := by
    have h1' : (Nat.cast (arcLen m t f r + 1) : Fin m) = 0 := by
      have hsum := f_add_arcLen f hf0 r
      rw [hfr_eq, add_assoc] at hsum
      have hsum' : (1 + (Nat.cast (arcLen m t f r) : Fin m)) = 0 :=
        add_left_cancel (hsum.trans (add_zero _).symm)
      rw [Nat.cast_add, Nat.cast_one, add_comm]
      exact hsum'
    have hval := congrArg Fin.val h1'
    rw [Fin.val_natCast, Fin.val_zero] at hval
    have hlt' := arcLen_lt ht f hf0 r
    rcases Nat.lt_or_eq_of_le (by omega : arcLen m t f r + 1 ≤ m) with hlt'' | heqm
    · rw [Nat.mod_eq_of_lt hlt''] at hval; omega
    · omega
  exact ⟨hedge, hfr_eq, hLm⟩

private theorem oriented_of_k_notMem_range_subcaseB_arc_edge (h : B.IsSkewSymmetrizer s)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K) {m t : ℕ} [NeZero m] [NeZero t]
    {v : Fin m → K} (hk : k ∉ Set.range v) (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (ht : 2 ≤ t) (f : Fin t ↪o Fin m) (hf0 : f 0 = 0)
    (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hL : 2 ≤ arcLen m t f r) (hB0 : B (v (f r)) (v (f (r + 1))) = 0)
    (h1 : B (v (f r)) k < 0) :
    ∀ j : Fin (arcLen m t f r),
      (h.matrixMutation k).diagram.edge (v (f r + (Nat.cast j.val : Fin m)))
        (v (f r + (Nat.cast (j.val + 1) : Fin m))) := by
  intro j
  rcases (ExchangeDiagram.allChordlessCyclesOriented_def h.diagram).mp hori
    (subcaseB_isChordlessCycle h k hk hv ht f hf0 hfS r hL hB0) with hfwd | hbwd
  · have hstep := hfwd (Fin.castAdd 1 (Fin.castSucc j))
    have hj_lt : j.val < arcLen m t f r := j.isLt
    have hval : ((Fin.castAdd 1 (Fin.castSucc j) : Fin (arcLen m t f r + 2)) + 1).val =
        j.val + 1 := by
      rw [Fin.val_add, Fin.val_castAdd, Fin.val_castSucc, Fin.val_one',
        Nat.mod_eq_of_lt (by omega : 1 < arcLen m t f r + 2),
        Nat.mod_eq_of_lt (by omega : j.val + 1 < arcLen m t f r + 2)]
    simp only [Fin.val_castAdd, Fin.val_castSucc, hj_lt.le, hval, Nat.succ_le_of_lt hj_lt,
      ite_true] at hstep
    have heq := (arc_hadj_succ h k hk hv f hfS r hL j).1
    rw [(h.matrixMutation k).diagram_edge_iff, heq, ← h.diagram_edge_iff]
    exact hstep
  · exfalso
    have h0l := hbwd (Fin.last (arcLen m t f r + 1))
    have hnotle : ¬(arcLen m t f r + 1 ≤ arcLen m t f r) := by omega
    rw [Fin.last_add_one, Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_last] at h0l
    simp only [Nat.zero_le, hnotle, ite_true, ite_false, h.diagram_edge_iff] at h0l
    linarith

private theorem oriented_of_k_notMem_range_subcaseB_pos (h : B.IsSkewSymmetrizer s)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K) {m t : ℕ} [NeZero m] [NeZero t]
    {v : Fin m → K} (hk : k ∉ Set.range v) (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (ht : 2 ≤ t) (f : Fin t ↪o Fin m) (hf0 : f 0 = 0)
    (hfS : ∀ a : Fin m, B (v a) k ≠ 0 ↔ a ∈ Set.range f)
    (r : Fin t) (hL : 2 ≤ arcLen m t f r) (hB0 : B (v (f r)) (v (f (r + 1))) = 0)
    (h1 : B (v (f r)) k < 0) (h2 : 0 < B (v (f (r + 1))) k) :
    ∀ a : Fin m, (h.matrixMutation k).diagram.edge (v a) (v (a + 1)) := by
  have hm_edge := oriented_of_k_notMem_range_subcaseB_arc_edge h hori k hk hv ht f hf0 hfS r hL
    hB0 h1
  obtain ⟨hedge, hfr_eq, hLm⟩ := subcaseB_bridge_edge h hv ht f hf0 hfS r hL hB0 h1 h2
  intro a
  by_cases ha : a = f (r + 1)
  · subst ha; rwa [← hfr_eq]
  · let d := (a - f r).val
    have hd_lt : d < arcLen m t f r := by
      rw [hLm]
      have hm1 : 1 < m := by have := arcLen_lt ht f hf0 r; omega
      have hne_last : (a - f r).val ≠ m - 1 := fun h' ↦ ha (by
        have hsum1 : (a - f r + 1 : Fin m).val = 0 := by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hm1, h', Nat.sub_add_cancel (by omega),
            Nat.mod_self]
        have hsum2 : a - f r + 1 = 0 := Fin.ext (by simp [hsum1])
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
    (r : Fin t) (hL : 2 ≤ arcLen m t f r) (hB0 : B (v (f r)) (v (f (r + 1))) = 0) :
    (∀ a : Fin m, (h.matrixMutation k).diagram.edge (v a) (v (a + 1))) ∨
      (∀ a : Fin m, (h.matrixMutation k).diagram.edge (v (a + 1)) (v a)) := by
  let L := arcLen m t f r
  have hnotle : ¬(arcLen m t f r + 1 ≤ arcLen m t f r) := by omega
  obtain hfwd | hbwd := (ExchangeDiagram.allChordlessCyclesOriented_def h.diagram).mp hori
    (subcaseB_isChordlessCycle h k hk hv ht f hf0 hfS r hL hB0)
  · have hl0 := hfwd (Fin.last (L + 1)); have hcl := hfwd (Fin.castSucc (Fin.last L))
    rw [Fin.last_add_one, Fin.val_last, Fin.val_zero, Nat.cast_zero, add_zero] at hl0
    rw [Fin.castSucc_last_add_one, Fin.val_castSucc, Fin.val_last, Fin.val_last] at hcl
    dsimp only [L] at hl0 hcl
    simp only [Nat.zero_le, le_rfl, hnotle, ite_true, ite_false] at hl0 hcl
    rw [f_add_arcLen f hf0 r] at hcl; rw [h.diagram_edge_iff] at hl0 hcl
    exact Or.inl (oriented_of_k_notMem_range_subcaseB_pos h hori k hk hv ht f hf0 hfS r hL hB0
      ((h.apply_pos_iff (i := k) (j := v (f r))).mp hl0) hcl)
  · have h0l := hbwd (Fin.last (L + 1)); have hlc := hbwd (Fin.castSucc (Fin.last L))
    rw [Fin.last_add_one, Fin.val_last, Fin.val_zero, Nat.cast_zero, add_zero] at h0l
    rw [Fin.castSucc_last_add_one, Fin.val_castSucc, Fin.val_last, Fin.val_last] at hlc
    dsimp only [L] at h0l hlc
    simp only [Nat.zero_le, le_rfl, hnotle, ite_true, ite_false] at h0l hlc
    rw [f_add_arcLen f hf0 r] at hlc; rw [h.diagram_edge_iff] at h0l hlc
    have h_neg : (h.neg.matrixMutation k).diagram.IsChordlessCycle v := by
      rw [diagram_neg_matrixMutation h k, ExchangeDiagram.isChordlessCycle_neg_iff]; exact hv
    have hori_neg : h.neg.diagram.AllChordlessCyclesOriented := by
      rw [h.diagram_neg, ExchangeDiagram.allChordlessCyclesOriented_neg_iff]; exact hori
    have hfS_neg (a : Fin m) : (-B) (v a) k ≠ 0 ↔ a ∈ Set.range f := by simpa using hfS a
    have hres := oriented_of_k_notMem_range_subcaseB_pos h.neg hori_neg k hk h_neg ht f hf0 hfS_neg
      r hL (by simp [hB0]) (by simp [h0l])
      (by simpa using (h.apply_pos_iff (i := k) (j := v (f (r + 1)))).mp hlc)
    right; intro a
    simpa only [diagram_neg_matrixMutation h k, ExchangeDiagram.neg_edge] using hres a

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
    rw [show B' = TauCeti.matrixMutation (Function.Embedding.refl K) B k from rfl,
      matrixMutation_apply_of_ne (row := Function.Embedding.refl K) hfr_ne hfr1_ne]
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h2' : B k (v (f (r + 1))) < 0 := (h.apply_pos_iff (i := v (f (r + 1))) (j := k)).mp h2
      simp [posPart_eq_zero.mpr h2'.le, negPart_eq_zero.mpr h1.le]
    · have h2' : 0 < B k (v (f (r + 1))) := (h.apply_pos_iff (i := k) (j := v (f (r + 1)))).mpr h2
      simp [posPart_eq_zero.mpr h1.le, negPart_eq_zero.mpr h2'.le]
  have hcyc := isChordlessCycle_three_of_ne_zero h hne hfr_ne hfr1_ne (by rwa [← hBeq]) hBfr1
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
    (r : Fin t) (hL : arcLen m t f r = 1) :
    ∏ s_1 : Fin (arcLen m t f r),
      (-Int.sign (quasiCartanMutation B A k (v (f r + (Nat.cast s_1.val : Fin m)))
        (v (f r + (Nat.cast s_1.val : Fin m) + 1)))) =
      Int.sign (A (v (f r)) k) * Int.sign (A k (v (f (r + 1)))) := by
  set B' := TauCeti.matrixMutation (Function.Embedding.refl K) B k
  set h' := h.matrixMutation k
  have hfr1 : f (r + 1) = f r + 1 := by rw [← f_add_arcLen f hf0 r, hL, Nat.cast_one]
  have hprod1 : ∏ s_1 : Fin (arcLen m t f r),
      (-Int.sign (quasiCartanMutation B A k (v (f r + (Nat.cast s_1.val : Fin m)))
        (v (f r + (Nat.cast s_1.val : Fin m) + 1)))) =
      -Int.sign (quasiCartanMutation B A k (v (f r)) (v (f (r + 1)))) := by
    have : arcLen m t f r = 1 := hL
    rw [this, Fin.prod_univ_one]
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
  have htri' := hA'.sign_triangle_of_posDef h' hpd' hne hfr_ne hfr1_ne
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
    (r : Fin t) (hL : 2 ≤ arcLen m t f r) (hBne : B (v (f r)) (v (f (r + 1))) ≠ 0) :
    h.diagram.IsChordlessCycle
      (fun j : Fin (arcLen m t f r + 1) ↦ v (f r + (Nat.cast j.val : Fin m))) := by
  let L := arcLen m t f r
  let w : Fin (L + 1) → K := fun j ↦ v (f r + (Nat.cast j.val : Fin m))
  have hw_inj : Function.Injective w := fun j₁ j₂ heq ↦
    arc_subcycle_inj ht f hf0 r (hv.injective heq)
  refine ⟨by omega, hw_inj, fun a b ↦ ⟨fun hadj ↦ ?_, fun hcon ↦ ?_⟩⟩
  · by_contra! hne
    exact arc_not_adj_of_not_consecutive_sub h k hk hv ht f hf0 hfS r hne.1 hne.2 hadj
  · have hstep (x y : Fin (L + 1)) (hy : y = x + 1) : h.diagram.graph.Adj (w x) (w y) := by
      subst hy
      by_cases hx : x = Fin.last L
      · rw [hx, Fin.last_add_one]
        dsimp only [w, L]
        rw [Fin.val_last, f_add_arcLen f hf0 r, Fin.val_zero, Nat.cast_zero, add_zero,
          h.diagram_graph_adj_iff]
        exact ⟨hv.injective.ne (f.injective.ne (TauCeti.add_one_ne_self ht r)),
          (h.apply_eq_zero_iff (i := v (f r)) (j := v (f (r + 1)))).not.mp hBne⟩
      · have hx_lt : x.val < L := by have := x.isLt; simp [Fin.ext_iff] at hx; omega
        have hval : (x + 1 : Fin (L + 1)).val = x.val + 1 := by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L + 1),
            Nat.mod_eq_of_lt (by omega)]
        simp only [w, hval]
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
    (r : Fin t) (hL : 2 ≤ arcLen m t f r) (hBne : B (v (f r)) (v (f (r + 1))) ≠ 0) :
    ∏ s_1 : Fin (arcLen m t f r),
      (-Int.sign (quasiCartanMutation B A k (v (f r + (Nat.cast s_1.val : Fin m)))
        (v (f r + (Nat.cast s_1.val : Fin m) + 1)))) =
      Int.sign (A (v (f r)) k) * Int.sign (A k (v (f (r + 1)))) := by
  let L := arcLen m t f r
  let w : Fin (L + 1) → K := fun j ↦ v (f r + (Nat.cast j.val : Fin m))
  have hprod_w := hA.prod_neg_sign_chordlessCycle_of_posDef h hpd
    (subcaseA_ge_two_cyc h k hk hv ht f hf0 hfS r hL hBne)
  have hsplit : ∏ j : Fin (L + 1), (-Int.sign (A (w j) (w (j + 1)))) =
      (∏ j : Fin L, (-Int.sign (A (w j.castSucc) (w j.succ)))) *
        (-Int.sign (A (v (f (r + 1))) (v (f r)))) := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show j.castSucc + 1 = j.succ from Fin.ext (by
        rw [Fin.val_add, Fin.val_castSucc, Fin.val_succ, Fin.val_one', Nat.add_mod_mod,
          Nat.mod_eq_of_lt (by omega)])]
    · dsimp only [w, L]; rw [Fin.last_add_one, Fin.val_last, f_add_arcLen f hf0 r]; simp
  rw [hsplit] at hprod_w
  have hA'eq : ∏ j : Fin L,
      (-Int.sign (quasiCartanMutation B A k (v (f r + (Nat.cast j.val : Fin m)))
        (v (f r + (Nat.cast j.val : Fin m) + 1)))) =
      ∏ j : Fin L, (-Int.sign (A (w j.castSucc) (w j.succ))) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hnot : B (v (f r + (Nat.cast j.val : Fin m))) k = 0 ∨
        B (v (f r + (Nat.cast (j.val + 1) : Fin m))) k = 0 := by
      have := j.isLt
      by_cases hj0 : j.val = 0
      · right; rw [← not_ne_iff, hfS, hj0, zero_add]
        exact f_add_notMem_range f r le_rfl (by omega)
      · left; rw [← not_ne_iff, hfS]; exact f_add_notMem_range f r (by omega) (by omega)
    have hmutA := (mutated_entry_eq_of_not_both_in_S A h k (fun heq ↦ hk ⟨_, heq⟩)
      (fun heq ↦ hk ⟨_, heq⟩) hnot).2
    simp only [w, Fin.val_castSucc, Fin.val_succ]
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at hmutA ⊢; rw [hmutA]
  rw [hA'eq]
  have hne : v (f r) ≠ v (f (r + 1)) :=
    hv.injective.ne (f.injective.ne (TauCeti.add_one_ne_self ht r).symm)
  have htri := hA.sign_triangle_of_posDef h hpd hne (fun heq ↦ hk ⟨_, heq⟩)
    (fun heq ↦ hk ⟨_, heq⟩) hBne ((hfS _).mpr ⟨r + 1, rfl⟩)
    ((h.apply_eq_zero_iff (i := v (f r)) (j := k)).not.mp ((hfS _).mpr ⟨r, rfl⟩))
  have hsq := sign_sq_of_ne_zero (((hA.apply_eq_zero_iff hne.symm).not).mpr
    ((h.apply_eq_zero_iff (i := v (f r)) (j := v (f (r + 1)))).not.mp hBne))
  calc ∏ j : Fin L, (-Int.sign (A (w j.castSucc) (w j.succ)))
      = (∏ j : Fin L, (-Int.sign (A (w j.castSucc) (w j.succ)))) *
          ((-Int.sign (A (v (f (r + 1))) (v (f r)))) *
            (-Int.sign (A (v (f (r + 1))) (v (f r))))) := by
        rw [neg_mul_neg, hsq, mul_one]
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
    (hBcase : ∀ r : Fin t, 2 ≤ arcLen m t f r → B (v (f r)) (v (f (r + 1))) ≠ 0) : False := by
  have htri : ∀ {u : Fin 3 → K}, h.diagram.IsChordlessCycle u →
      (∀ a : Fin 3, h.diagram.edge (u a) (u (a + 1))) ∨
        (∀ a : Fin 3, h.diagram.edge (u (a + 1)) (u a)) :=
    (ExchangeDiagram.allChordlessCyclesOriented_def _).mp hori
  have hA' := hA.matrixMutation h hpd htri k
  have hpd' := hA.posDef_quasiCartanMutation h hpd k
  have hcyc := hA'.prod_neg_sign_chordlessCycle_of_posDef (h.matrixMutation k) hpd' hv
  have harc (r : Fin t) :
      ∏ s_1 : Fin (arcLen m t f r),
        (-Int.sign (quasiCartanMutation B A k (v (f r + (Nat.cast s_1.val : Fin m)))
          (v (f r + (Nat.cast s_1.val : Fin m) + 1)))) =
        Int.sign (A (v (f r)) k) * Int.sign (A k (v (f (r + 1)))) := by
    rcases (by have := arcLen_pos f r; omega :
        arcLen m t f r = 1 ∨ 2 ≤ arcLen m t f r) with h1 | h2
    · exact oriented_of_k_notMem_range_subcaseA_one h hori k hA' hpd' hk hv ht f hf0 hfS r h1
    · exact oriented_of_k_notMem_range_subcaseA_ge_two h hA hpd k hk hv ht f hf0 hfS r h2
        (hBcase r h2)
  have hprod_eq : ∏ a : Fin m, (-Int.sign (quasiCartanMutation B A k (v a) (v (a + 1)))) = 1 := by
    rw [prod_univ_eq_prod_arc f hf0]
    simp_rw [harc, hA.sign_symm h k]
    refine prod_sign_adj_eq_one (fun r ↦ Int.sign (A k (v (f r)))) fun r ↦ ?_
    have hAne : A k (v (f r)) ≠ 0 :=
      (hA.apply_eq_zero_iff_symm h).not.mpr
        (((hA.apply_eq_zero_iff (fun heq ↦ hk ⟨_, heq⟩)).not).mpr ((hfS _).mpr ⟨r, rfl⟩))
    rcases lt_or_gt_of_ne hAne with hn | hp
    · right; exact Int.sign_eq_neg_one_of_neg hn
    · left; exact Int.sign_eq_one_of_pos hp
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
    rw [show (0 : Fin S.card) = ⟨0, by omega⟩ from rfl, Finset.orderEmbOfFin_zero rfl (by omega)]
    exact le_antisymm (Finset.min'_le S 0 h0S) (Fin.zero_le _)
  have hfS (a : Fin m) : B (v a) k ≠ 0 ↔ a ∈ Set.range f := by
    rw [Finset.range_orderEmbOfFin]; simp [S]
  by_cases hBcase : ∃ r : Fin S.card, 2 ≤ arcLen m S.card f r ∧ B (v (f r)) (v (f (r + 1))) = 0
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
    rcases oriented_of_k_notMem_range_rotated h hA hpd hori k hk' (hv.rotate a₀) h0pos hex_neg with
      hfwd | hbwd
    · exact Or.inl fun a ↦ by
        have h1 := hfwd (a - a₀)
        simp only [Function.comp_apply, Equiv.coe_addLeft] at h1
        rwa [add_sub_cancel, ← add_assoc, add_sub_cancel] at h1
    · exact Or.inr fun a ↦ by
        have h1 := hbwd (a - a₀)
        simp only [Function.comp_apply, Equiv.coe_addLeft] at h1
        rwa [← add_assoc, add_sub_cancel] at h1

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
  · exact h.isChordlessCycle_oriented_matrixMutation_of_mem_range hA hpd hori k hk hv
  · exact oriented_of_k_notMem_range h hA hpd hori k hk hv

end OrientationPreservation

end Matrix.IsSkewSymmetrizer
