/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Basic

import TauCeti.Algebra.Cluster.ExchangeMatrix.RankTwo.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chordless cycles and orientations of acyclic exchange diagrams

This module develops two structural results for weighted exchange diagrams and skew-symmetrizable
integer matrices from §§7 and 9 of Fomin–Zelevinsky II:

* **Lemma 7.4** (`TauCeti.ExchangeDiagram.IsTwoFinite.isChordlessCycle_oriented`): in a 2-finite
  exchange diagram whose edges have weight at least `1`, every chordless cycle is coherently
  oriented.
* **Proposition 9.2**
  (`TauCeti.ExchangeDiagram.exists_isSourceOrSinkWord_mutationWord_eq_of_isAcyclic`): on a finite
  acyclic exchange diagram, any two orientations with the same edge weights are connected by a
  sequence of source/sink mutations.

As a consequence, any two skew-symmetrizable integer matrices sharing an acyclic (or finite-type)
Cartan companion are mutation equivalent, and each is mutation equivalent to a bipartite exchange
matrix with the same Cartan companion.

## Main definitions

* `TauCeti.ExchangeDiagram.IsChordlessCycle`: an embedded cycle without chords in `Γ.graph`.
* `Matrix.IsSkewSymmetrizer.toSymmetrizableDatum`: the Cartan companion packaged as a
  `SymmetrizableDatum`.

## Main results

* `TauCeti.ExchangeDiagram.IsTwoFinite.isChordlessCycle_oriented`: chordless cycles in 2-finite
  diagrams with edge weights at least `1` are coherently oriented.
* `Matrix.IsSkewSymmetrizer.isChordlessCycle_oriented_of_isTwoFinite`: integer-matrix version.
* `TauCeti.ExchangeDiagram.exists_isSourceOrSinkWord_mutationWord_eq_of_isAcyclic`: all
  orientations of a finite acyclic diagram are source/sink-mutation equivalent.
* `Matrix.IsSkewSymmetrizer.exists_matrixMutationWord_eq_of_isAcyclic` and
  `Matrix.IsSkewSymmetrizer.exists_matrixMutationWord_eq_of_isFiniteType`: matrix equivalence.
* `Matrix.IsSkewSymmetrizer.exists_matrixMutationWord_isBipartite_of_isAcyclic` and
  `Matrix.IsSkewSymmetrizer.exists_matrixMutationWord_isBipartite_of_isFiniteType`: every matrix
  with an acyclic or finite-type Cartan companion is mutation equivalent to a bipartite matrix.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §§7 and 9.
-/

public section

open Matrix

namespace TauCeti.ExchangeDiagram

/-! ### Chordless cycles in 2-finite diagrams (FZ II, Lemma 7.4) -/

section ChordlessCycles

variable {K L : Type*}

/-- An embedded cycle `v : Fin m → K` (`3 ≤ m`) without chords in `Γ.graph`. -/
def IsChordlessCycle (Γ : ExchangeDiagram K) {m : ℕ} [NeZero m] (v : Fin m → K) : Prop :=
  3 ≤ m ∧ Function.Injective v ∧ ∀ a b : Fin m, Γ.graph.Adj (v a) (v b) ↔ b = a + 1 ∨ a = b + 1

namespace IsChordlessCycle

theorem rotate {Γ : ExchangeDiagram K} {m : ℕ} [NeZero m] {v : Fin m → K}
    (hv : Γ.IsChordlessCycle v) (r : Fin m) :
    Γ.IsChordlessCycle (v ∘ Equiv.addLeft r) := by
  refine ⟨hv.1, hv.2.1.comp (Equiv.addLeft r).injective, fun a b ↦ ?_⟩
  simp only [Function.comp_apply, Equiv.coe_addLeft, hv.2.2]
  constructor
  · rintro (h | h)
    · left; rw [add_assoc] at h; exact add_left_cancel h
    · right; rw [add_assoc] at h; exact add_left_cancel h
  · rintro (rfl | rfl)
    · left; exact (add_assoc _ _ _).symm
    · right; exact (add_assoc _ _ _).symm

private theorem fin_val_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (1 : Fin m).val = 1 :=
  (rfl : (1 : Fin m).val = 1 % m).trans (Nat.mod_eq_of_lt hm)

private theorem fin_val_two {m : ℕ} [NeZero m] (hm : 3 ≤ m) : (2 : Fin m).val = 2 :=
  (rfl : (2 : Fin m).val = 2 % m).trans (Nat.mod_eq_of_lt hm)

private theorem fin_val_three {m : ℕ} [NeZero m] (hm : 4 ≤ m) : (3 : Fin m).val = 3 :=
  (rfl : (3 : Fin m).val = 3 % m).trans (Nat.mod_eq_of_lt hm)

private theorem add_one_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (r : Fin m) :
    (r + 1) + 1 = r + 2 := by
  rw [add_assoc]; congr 1
  exact Fin.ext (by
    rw [Fin.val_add, fin_val_one (by omega), fin_val_two hm, Nat.mod_eq_of_lt (by omega)])

private theorem add_one_add_two {m : ℕ} [NeZero m] (hm : 4 ≤ m) (r : Fin m) :
    (r + 1) + 2 = r + 3 := by
  rw [add_assoc]; congr 1
  exact Fin.ext (by
    rw [Fin.val_add, fin_val_one (by omega), fin_val_two (by omega),
      fin_val_three hm, Nat.mod_eq_of_lt (by omega)])

private theorem add_two_add_one {m : ℕ} [NeZero m] (hm : 4 ≤ m) (r : Fin m) :
    (r + 2) + 1 = r + 3 := by
  rw [add_assoc]; congr 1
  exact Fin.ext (by
    rw [Fin.val_add, fin_val_two (by omega), fin_val_one (by omega),
      fin_val_three hm, Nat.mod_eq_of_lt (by omega)])

private theorem last_add_one_fin {m : ℕ} : (Fin.last m : Fin (m + 1)) + 1 = 0 := by
  apply Fin.ext
  simp

private theorem fin_succ_add_eq {m : ℕ} [NeZero m] (hm : 3 ≤ m) {a : Fin m} (ha : a + 1 ≠ 0) :
    ((a + 1).succ : Fin (m + 1)) = a.succ + 1 := by
  apply Fin.ext
  have halt : a.val + 1 < m := by
    by_contra hge
    have heq : a.val + 1 = m := by omega
    exact ha (Fin.ext (by
      rw [Fin.val_add, fin_val_one (by omega : 2 ≤ m), heq, Fin.val_zero, Nat.mod_self]))
  rw [Fin.val_succ, Fin.val_add, Fin.val_add, fin_val_one (by omega : 2 ≤ m),
    fin_val_one (by omega : 2 ≤ m + 1), Fin.val_succ, Nat.mod_eq_of_lt halt,
    Nat.mod_eq_of_lt (by omega : a.val + 1 + 1 < m + 1)]

private theorem fin_succ_of_add_eq_zero {m : ℕ} [NeZero m] (hm : 3 ≤ m) {a : Fin m}
    (ha : a + 1 = 0) :
    (a.succ : Fin (m + 1)) = Fin.last m ∧ ((a + 1).succ : Fin (m + 1)) = 1 := by
  have hav : a.val + 1 = m := by
    have h := congrArg Fin.val ha
    rw [Fin.val_add, fin_val_one (by omega : 2 ≤ m), Fin.val_zero] at h
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt a.isLt) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · exact heq
  refine ⟨Fin.ext (by simp [hav]), ?_⟩
  rw [ha, Fin.ext_iff, Fin.val_succ, Fin.val_zero, fin_val_one (by omega : 2 ≤ m + 1)]

private theorem adj_succ {Γ : ExchangeDiagram K} {m : ℕ} [NeZero m] {v : Fin m → K}
    (hv : Γ.IsChordlessCycle v) (a : Fin m) : Γ.graph.Adj (v a) (v (a + 1)) :=
  (hv.2.2 a (a + 1)).mpr (Or.inl rfl)

private theorem edge_or_edge_succ {Γ : ExchangeDiagram K} {m : ℕ} [NeZero m] {v : Fin m → K}
    (hv : Γ.IsChordlessCycle v) (a : Fin m) :
    Γ.edge (v a) (v (a + 1)) ∨ Γ.edge (v (a + 1)) (v a) :=
  (Γ.graph_adj_iff_edge_or_edge _ _).mp (hv.adj_succ a)

private theorem entry_eq_zero_of_ne {Γ : ExchangeDiagram K} {m : ℕ} [NeZero m] {v : Fin m → K}
    (hv : Γ.IsChordlessCycle v) {a b : Fin m} (h1 : b ≠ a + 1) (h2 : a ≠ b + 1) :
    Γ.entry (v a) (v b) = 0 := by
  have hnot : ¬Γ.graph.Adj (v a) (v b) := by
    rw [hv.2.2]
    rintro (h | h) <;> contradiction
  exact not_ne_iff.mp ((Γ.graph_adj _ _).not.mp hnot)

private theorem entry_zero_to_zero {Γ : ExchangeDiagram K} {m : ℕ}
    {v : Fin (m + 1) → K} (hv : Γ.IsChordlessCycle v) {c : Fin m}
    (hc1 : (c.succ : Fin (m + 1)) ≠ 1) (hcl : (c.succ : Fin (m + 1)) ≠ Fin.last m) :
    Γ.entry (v c.succ) (v 0) = 0 :=
  hv.entry_eq_zero_of_ne (fun h ↦ hcl (add_right_cancel (by rw [last_add_one_fin]; exact h.symm)))
    (fun h ↦ hc1 (by simpa using h))

variable [DecidableEq K]

private theorem contract_cycle_entry_succ {Γ : ExchangeDiagram K} {m : ℕ} [NeZero m]
    {v : Fin (m + 1) → K} (hv : Γ.IsChordlessCycle v) (hm : 3 ≤ m) (h01 : Γ.edge (v 0) (v 1))
    (hl0 : Γ.edge (v (Fin.last m)) (v 0)) {a b : Fin m} (hb : b = a + 1) :
    (a + 1 ≠ 0 →
      (Γ.mutation (v 0)).entry (v a.succ) (v b.succ) = Γ.entry (v a.succ) (v b.succ)) ∧
    (a + 1 = 0 → (Γ.mutation (v 0)).entry (v a.succ) (v b.succ) =
      Γ.entry (v (Fin.last m)) (v 0) * Γ.entry (v 0) (v 1)) := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · rcases eq_or_ne (a.succ : Fin (m + 1)) 1 with ha1 | ha1
    · have hbval : (b.succ : Fin (m + 1)) = 2 := by
        rw [hb, fin_succ_add_eq hm ha, ha1, Fin.ext_iff, Fin.val_add,
          fin_val_one (by omega : 2 ≤ m + 1), fin_val_two (by omega : 3 ≤ m + 1)]
        exact Nat.mod_eq_of_lt (by omega)
      have hb1 : (b.succ : Fin (m + 1)) ≠ 1 := fun h ↦ by
        have hval := congrArg Fin.val (h.symm.trans hbval)
        rw [fin_val_one (by omega : 2 ≤ m + 1), fin_val_two (by omega : 3 ≤ m + 1)] at hval
        omega
      have hbl : (b.succ : Fin (m + 1)) ≠ Fin.last m := fun h ↦ by
        have hval := congrArg Fin.val (h.symm.trans hbval)
        rw [Fin.val_last, fin_val_two (by omega : 3 ≤ m + 1)] at hval
        omega
      exact Γ.mutation_entry_of_eq_zero (hv.2.1.ne (Fin.succ_ne_zero a))
        (hv.2.1.ne (Fin.succ_ne_zero b))
        (Or.inr ((Γ.entry_eq_zero_iff _ _).mp (hv.entry_zero_to_zero hb1 hbl)))
    · have hal : (a.succ : Fin (m + 1)) ≠ Fin.last m := fun h ↦ ha (Fin.ext (by
        have hv1 := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_last] at hv1
        rw [Fin.val_add, fin_val_one (by omega : 2 ≤ m), Fin.val_zero, hv1, Nat.mod_self]))
      exact Γ.mutation_entry_of_eq_zero (hv.2.1.ne (Fin.succ_ne_zero a))
        (hv.2.1.ne (Fin.succ_ne_zero b)) (Or.inl (hv.entry_zero_to_zero ha1 hal))
  · obtain ⟨hal, hb1⟩ := fin_succ_of_add_eq_zero hm ha
    rw [hb, hal, hb1]
    have h0' := hv.entry_eq_zero_of_ne (a := Fin.last m) (b := 1)
      (fun h ↦ by
        have hv1 := congrArg Fin.val h
        rw [last_add_one_fin, fin_val_one (by omega : 2 ≤ m + 1), Fin.val_zero] at hv1
        omega)
      (fun h ↦ by
        have hv1 := congrArg Fin.val h
        rw [Fin.val_last, Fin.val_add, fin_val_one (by omega : 2 ≤ m + 1),
          Nat.mod_eq_of_lt (by omega : 1 + 1 < m + 1)] at hv1
        omega)
    rw [Γ.mutation_entry_of_edge_edge hl0 h01, h0', zero_add]

private theorem contract_cycle_entry_ne {Γ : ExchangeDiagram K} {m : ℕ} [NeZero m]
    {v : Fin (m + 1) → K} (hv : Γ.IsChordlessCycle v) (hm : 3 ≤ m) {a b : Fin m}
    (hb : b ≠ a + 1) (ha : a ≠ b + 1) :
    (Γ.mutation (v 0)).entry (v a.succ) (v b.succ) = 0 := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  have not_succ_eq (x y : Fin m) (hxy : y ≠ x + 1) : (y.succ : Fin (m + 1)) ≠ x.succ + 1 := by
    intro h
    by_cases hx0 : x + 1 = 0
    · obtain ⟨hxl, _⟩ := fin_succ_of_add_eq_zero hm hx0
      rw [hxl, last_add_one_fin] at h
      exact Fin.succ_ne_zero y h
    · rw [← fin_succ_add_eq hm hx0] at h
      exact hxy (Fin.succ_injective _ h)
  have hzero : Γ.entry (v a.succ) (v b.succ) = 0 :=
    hv.entry_eq_zero_of_ne (not_succ_eq a b hb) (not_succ_eq b a ha)
  have hne_a := hv.2.1.ne (Fin.succ_ne_zero a)
  have hne_b := hv.2.1.ne (Fin.succ_ne_zero b)
  by_cases ha1 : (a.succ : Fin (m + 1)) = 1
  · have ha0 : a.val = 0 := by
      have hv1 := congrArg Fin.val ha1
      rw [Fin.val_succ, fin_val_one (by omega : 2 ≤ m + 1)] at hv1
      omega
    have hb1 : (b.succ : Fin (m + 1)) ≠ 1 := fun h ↦ hab (Fin.succ_injective _ (ha1.trans h.symm))
    have hbl : (b.succ : Fin (m + 1)) ≠ Fin.last m := fun h ↦ by
      apply ha; apply Fin.ext
      have hbv := congrArg Fin.val h
      rw [Fin.val_succ, Fin.val_last] at hbv
      rw [ha0, Fin.val_add, fin_val_one (by omega : 2 ≤ m), hbv, Nat.mod_self]
    rw [Γ.mutation_entry_of_eq_zero hne_a hne_b
      (Or.inr ((Γ.entry_eq_zero_iff _ _).mp (hv.entry_zero_to_zero hb1 hbl))), hzero]
  · by_cases hal : (a.succ : Fin (m + 1)) = Fin.last m
    · have ha0 : a + 1 = 0 := Fin.ext (by
        have hv1 := congrArg Fin.val hal
        simp only [Fin.val_succ, Fin.val_last] at hv1
        rw [Fin.val_add, fin_val_one (by omega : 2 ≤ m), Fin.val_zero, hv1, Nat.mod_self])
      have hb1 : (b.succ : Fin (m + 1)) ≠ 1 := fun h ↦ hb (by
        rw [ha0]; apply Fin.ext
        have hv1 := congrArg Fin.val h
        rw [Fin.val_succ, fin_val_one (by omega : 2 ≤ m + 1)] at hv1
        rw [Fin.val_zero]
        omega)
      have hbl : (b.succ : Fin (m + 1)) ≠ Fin.last m :=
        fun h ↦ hab (Fin.succ_injective _ (hal.trans h.symm))
      rw [Γ.mutation_entry_of_eq_zero hne_a hne_b
        (Or.inr ((Γ.entry_eq_zero_iff _ _).mp (hv.entry_zero_to_zero hb1 hbl))), hzero]
    · rw [Γ.mutation_entry_of_eq_zero hne_a hne_b (Or.inl (hv.entry_zero_to_zero ha1 hal)), hzero]

private theorem flip_sink_on_cycle_entry {Γ : ExchangeDiagram K} {m : ℕ}
    {v : Fin (m + 4) → K} (hv : Γ.IsChordlessCycle v) {r : Fin (m + 4)}
    (hr1 : Γ.edge (v r) (v (r + 1))) (hr2 : Γ.edge (v (r + 2)) (v (r + 1)))
    (a b : Fin (m + 4)) :
    (Γ.mutation (v (r + 1))).entry (v a) (v b) =
      if a = r + 1 ∨ b = r + 1 then -Γ.entry (v a) (v b) else Γ.entry (v a) (v b) := by
  split_ifs with hab
  · rcases hab with rfl | rfl <;> simp
  · push Not at hab
    have hna := hv.2.1.ne hab.1
    have hnb := hv.2.1.ne hab.2
    have hr12 := add_one_add_one (by omega : 3 ≤ m + 4) r
    have hother (c : Fin (m + 4)) (hc0 : c ≠ r) (hc2 : c ≠ r + 2) :
        Γ.entry (v c) (v (r + 1)) = 0 :=
      hv.entry_eq_zero_of_ne (fun h ↦ hc0 (add_right_cancel h).symm)
        (fun h ↦ hc2 (by rw [← hr12]; exact h))
    rcases eq_or_ne a b with rfl | hne
    · simp
    · by_cases ha_nbr : a = r ∨ a = r + 2
      · by_cases hb_nbr : b = r ∨ b = r + 2
        · rcases ha_nbr with rfl | rfl <;> rcases hb_nbr with rfl | rfl
          · exact absurd rfl hne
          · exact Γ.mutation_entry_of_not_directed_path hna hnb
              (Or.inr (Γ.entry_neg_of_edge hr2).le) (Or.inl ((Γ.edge_def _ _).mp hr1).le)
          · exact Γ.mutation_entry_of_not_directed_path hna hnb
              (Or.inr (Γ.entry_neg_of_edge hr1).le) (Or.inl ((Γ.edge_def _ _).mp hr2).le)
          · exact absurd rfl hne
        · rw [not_or] at hb_nbr
          exact Γ.mutation_entry_of_eq_zero hna hnb
            (Or.inr ((Γ.entry_eq_zero_iff _ _).mp (hother b hb_nbr.1 hb_nbr.2)))
      · rw [not_or] at ha_nbr
        exact Γ.mutation_entry_of_eq_zero hna hnb (Or.inl (hother a ha_nbr.1 ha_nbr.2))

end IsChordlessCycle

variable [DecidableEq K]

private theorem isChordlessCycle_oriented_three {Γ : ExchangeDiagram K} (hΓ : Γ.IsTwoFinite)
    (h1 : ∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j) {v : Fin 3 → K}
    (hv : Γ.IsChordlessCycle v) :
    (∀ a : Fin 3, Γ.edge (v a) (v (a + 1))) ∨ (∀ a : Fin 3, Γ.edge (v (a + 1)) (v a)) := by
  have adj_w (a : Fin 3) : 1 ≤ Γ.weight (v a) (v (a + 1)) := h1 _ _ (hv.adj_succ a)
  rcases hv.edge_or_edge_succ 0 with h01 | h10 <;>
    rcases hv.edge_or_edge_succ 1 with h12 | h21 <;>
    rcases hv.edge_or_edge_succ 2 with h20 | h02
  · left; intro a; fin_cases a <;> assumption
  · exact False.elim (hΓ.not_nonoriented_triangle h01 h12 h02 (adj_w 0) (adj_w 1)
      (by simpa [weight_symm] using adj_w 2))
  · exact False.elim (hΓ.not_nonoriented_triangle h20 h01 h21 (adj_w 2) (adj_w 0)
      (by simpa [weight_symm] using adj_w 1))
  · exact False.elim (hΓ.not_nonoriented_triangle h02 h21 h01
      (by simpa [weight_symm] using adj_w 2) (by simpa [weight_symm] using adj_w 1) (adj_w 0))
  · exact False.elim (hΓ.not_nonoriented_triangle h12 h20 h10 (adj_w 1) (adj_w 2)
      (by simpa [weight_symm] using adj_w 0))
  · exact False.elim (hΓ.not_nonoriented_triangle h10 h02 h12
      (by simpa [weight_symm] using adj_w 0) (by simpa [weight_symm] using adj_w 2) (adj_w 1))
  · exact False.elim (hΓ.not_nonoriented_triangle h21 h10 h20
      (by simpa [weight_symm] using adj_w 1) (by simpa [weight_symm] using adj_w 0) (adj_w 2))
  · right; intro a; fin_cases a <;> assumption

omit [DecidableEq K] in
private theorem one_le_entry_of_edge {Γ : ExchangeDiagram K}
    (h1 : ∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j) {x y : K} (hxy : Γ.edge x y) :
    1 ≤ Γ.entry x y := by
  have hwl := h1 x y ((Γ.graph_adj_iff_edge_or_edge x y).mpr (Or.inl hxy))
  rw [weight_def] at hwl
  nlinarith [(Γ.edge_def x y).mp hxy]

private theorem contract_cycle_succ_ge_one {Γ : ExchangeDiagram K}
    (h1 : ∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j) {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {v : Fin (m + 1) → K} (hv : Γ.IsChordlessCycle v)
    (h01 : Γ.edge (v 0) (v 1)) (hl0 : Γ.edge (v (Fin.last m)) (v 0)) (a : Fin m) :
    1 ≤ ((Γ.mutation (v 0)).subdiagram (v ∘ Fin.succ)).weight a (a + 1) := by
  have hc := IsChordlessCycle.contract_cycle_entry_succ hv hm h01 hl0 (a := a) (b := a + 1) rfl
  by_cases ha : a + 1 = 0
  · have hw1 := one_le_entry_of_edge h1 hl0
    have hw2 := one_le_entry_of_edge h1 h01
    have hmul : 1 ≤ Γ.entry (v (Fin.last m)) (v 0) * Γ.entry (v 0) (v 1) := by nlinarith
    rw [subdiagram_weight, weight_def, Function.comp_apply, Function.comp_apply, hc.2 ha]
    nlinarith
  · rw [subdiagram_weight, weight_def, Function.comp_apply, Function.comp_apply, hc.1 ha,
      ← weight_def]
    have adj_orig : Γ.graph.Adj (v a.succ) (v (a + 1).succ) := by
      rw [IsChordlessCycle.fin_succ_add_eq hm ha]
      exact hv.adj_succ a.succ
    exact h1 _ _ adj_orig

private theorem contract_cycle_chordless {Γ : ExchangeDiagram K}
    (h1 : ∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j) {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {v : Fin (m + 1) → K} (hv : Γ.IsChordlessCycle v)
    (h01 : Γ.edge (v 0) (v 1)) (hl0 : Γ.edge (v (Fin.last m)) (v 0)) :
    let Γ' := (Γ.mutation (v 0)).subdiagram (v ∘ Fin.succ)
    (∀ a b : Fin m, Γ'.graph.Adj a b → 1 ≤ Γ'.weight a b) ∧ Γ'.IsChordlessCycle id := by
  intro Γ'
  have hs : ∀ a : Fin m, 1 ≤ Γ'.weight a (a + 1) :=
    contract_cycle_succ_ge_one h1 hm hv h01 hl0
  have hzero_adj {a b : Fin m} (h1ab : b ≠ a + 1) (h2ab : a ≠ b + 1) : ¬Γ'.graph.Adj a b := by
    rw [graph_adj, subdiagram_entry, Function.comp_apply, Function.comp_apply,
      IsChordlessCycle.contract_cycle_entry_ne hv hm h1ab h2ab]
    exact not_ne_iff.mpr rfl
  refine ⟨fun a b hab ↦ ?_, hm, Function.injective_id, fun a b ↦ ⟨fun hab ↦ ?_, ?_⟩⟩
  · by_cases h1ab : b = a + 1
    · subst h1ab; exact hs a
    · by_cases h2ab : a = b + 1
      · subst h2ab; rw [weight_symm]; exact hs b
      · exact False.elim (hzero_adj h1ab h2ab hab)
  · by_contra! hne
    exact hzero_adj hne.1 hne.2 hab
  · rintro (rfl | rfl)
    · exact (Γ'.graph_adj_iff_weight_pos a (a + 1)).mpr (by linarith [hs a])
    · exact (Γ'.graph_adj_iff_weight_pos (b + 1) b).mpr (by rw [weight_symm]; linarith [hs b])

private theorem oriented_of_through_aux {Γ : ExchangeDiagram K} {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (h1 : ∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j) {u : Fin (m + 1) → K}
    (hu : Γ.IsChordlessCycle u) (h01 : Γ.edge (u 0) (u 1)) (hl0 : Γ.edge (u (Fin.last m)) (u 0))
    (ih : (∀ a : Fin m, ((Γ.mutation (u 0)).subdiagram (u ∘ Fin.succ)).edge a (a + 1)) ∨
      (∀ a : Fin m, ((Γ.mutation (u 0)).subdiagram (u ∘ Fin.succ)).edge (a + 1) a)) :
    ∀ c : Fin (m + 1), Γ.edge (u c) (u (c + 1)) := by
  let Γ' := (Γ.mutation (u 0)).subdiagram (u ∘ Fin.succ)
  have hforw : ∀ a : Fin m, Γ'.edge a (a + 1) := by
    let a0 : Fin m := -1
    have ha0 : a0 + 1 = 0 := by simp [a0]
    have hw1 := one_le_entry_of_edge h1 hl0
    have hw2 := one_le_entry_of_edge h1 h01
    have hc0 := IsChordlessCycle.contract_cycle_entry_succ hu hm h01 hl0 (a := a0) (b := a0 + 1) rfl
    have he0 : 1 ≤ Γ'.entry a0 (a0 + 1) := by
      rw [subdiagram_entry, Function.comp_apply, Function.comp_apply, hc0.2 ha0]
      nlinarith
    rcases ih with hfwd | hbwd
    · exact hfwd
    · exact False.elim (by linarith [(Γ'.edge_def _ _).mp (hbwd a0), Γ'.skew a0 (a0 + 1)])
  intro c
  rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨a, rfl⟩
  · simpa using h01
  · by_cases ha : a + 1 = 0
    · obtain ⟨hal, _⟩ := IsChordlessCycle.fin_succ_of_add_eq_zero hm ha
      simpa [hal, IsChordlessCycle.last_add_one_fin] using hl0
    · have hca := IsChordlessCycle.contract_cycle_entry_succ hu hm h01 hl0 (a := a) (b := a + 1) rfl
      have heq : Γ.entry (u a.succ) (u (a + 1).succ) = Γ'.entry a (a + 1) := by
        rw [subdiagram_entry]
        exact (hca.1 ha).symm
      rw [← IsChordlessCycle.fin_succ_add_eq hm ha, edge_def, heq]
      exact (Γ'.edge_def _ _).mp (hforw a)

private theorem flip_sink_on_cycle_contra {K : Type} [DecidableEq K] {Γ : ExchangeDiagram K}
    {m : ℕ}
    (step : ∀ {D : ExchangeDiagram (Fin (m + 4))}, D.IsTwoFinite →
      (∀ i j, D.graph.Adj i j → 1 ≤ D.weight i j) → D.IsChordlessCycle id →
      (∃ r : Fin (m + 4), D.edge r (r + 1) ∧ D.edge (r + 1) (r + 2)) →
      ∀ a : Fin (m + 4), D.edge a (a + 1))
    (hΓ : Γ.IsTwoFinite) (h1 : ∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j)
    {v : Fin (m + 4) → K} (hv : Γ.IsChordlessCycle v) {r : Fin (m + 4)}
    (hr1 : Γ.edge (v r) (v (r + 1))) (hr2 : Γ.edge (v (r + 2)) (v (r + 1)))
    (hr3 : Γ.edge (v (r + 2)) (v (r + 3))) : False := by
  let D := (Γ.mutation (v (r + 1))).subdiagram v
  have hD_entry (a b : Fin (m + 4)) : D.entry a b =
      if a = r + 1 ∨ b = r + 1 then -Γ.entry (v a) (v b) else Γ.entry (v a) (v b) := by
    rw [subdiagram_entry]
    exact IsChordlessCycle.flip_sink_on_cycle_entry hv hr1 hr2 a b
  have hDw (a b : Fin (m + 4)) : D.weight a b = Γ.weight (v a) (v b) := by
    rw [weight_def, hD_entry]
    split_ifs <;> simp [weight_def]
  have hD1 : ∀ a b : Fin (m + 4), D.graph.Adj a b → 1 ≤ D.weight a b := fun a b hab ↦ by
    rw [D.graph_adj_iff_weight_pos, hDw, ← Γ.graph_adj_iff_weight_pos] at hab
    rw [hDw]; exact h1 (v a) (v b) hab
  have hDc : D.IsChordlessCycle id :=
    ⟨hv.1, Function.injective_id, fun a b ↦ by
      rw [D.graph_adj_iff_weight_pos, hDw, ← Γ.graph_adj_iff_weight_pos]
      exact hv.2.2 a b⟩
  have hr12 := IsChordlessCycle.add_one_add_one (by omega : 3 ≤ m + 4) r
  have hr23 := IsChordlessCycle.add_one_add_two (by omega : 4 ≤ m + 4) r
  have hD_thr : D.edge (r + 1) ((r + 1) + 1) ∧ D.edge ((r + 1) + 1) ((r + 1) + 2) := by
    refine ⟨?_, ?_⟩
    · rw [hr12, edge_def, hD_entry]
      split_ifs with h
      · exact neg_pos.mpr (Γ.entry_neg_of_edge hr2)
      · exact absurd (Or.inl rfl) h
    · rw [edge_def, hD_entry]
      split_ifs with h
      · rcases h with h | h
        · have hv1 := congrArg Fin.val (add_left_cancel (h.trans (add_zero _).symm))
          rw [IsChordlessCycle.fin_val_one (by omega : 2 ≤ m + 4), Fin.val_zero] at hv1; omega
        · have hv2 := congrArg Fin.val (add_left_cancel (h.trans (add_zero _).symm))
          rw [IsChordlessCycle.fin_val_two (by omega : 3 ≤ m + 4), Fin.val_zero] at hv2; omega
      · rw [hr12, hr23]; exact (Γ.edge_def _ _).mp hr3
  have hD_fwd := step ((hΓ.mutation (v (r + 1))).subdiagram hv.2.1) hD1 hDc ⟨r + 1, hD_thr⟩
  have hback : D.edge (r + 1) r := by
    rw [edge_def, hD_entry]
    split_ifs with h
    · exact neg_pos.mpr (Γ.entry_neg_of_edge hr1)
    · exact absurd (Or.inl rfl) h
  exact D.edge_asymm (hD_fwd r) hback

private theorem step_through_of_ih {n : ℕ}
    (ih : ∀ {Γ : ExchangeDiagram (Fin (n + 3))}, Γ.IsTwoFinite →
      (∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j) → Γ.IsChordlessCycle id →
      (∀ a : Fin (n + 3), Γ.edge a (a + 1)) ∨ (∀ a : Fin (n + 3), Γ.edge (a + 1) a))
    {L : Type} [DecidableEq L] {D : ExchangeDiagram L} (hD : D.IsTwoFinite)
    (hD1 : ∀ i j, D.graph.Adj i j → 1 ≤ D.weight i j) {u : Fin (n + 4) → L}
    (hu : D.IsChordlessCycle u) (hr : ∃ r : Fin (n + 4),
      D.edge (u r) (u (r + 1)) ∧ D.edge (u (r + 1)) (u (r + 2))) :
    ∀ a : Fin (n + 4), D.edge (u a) (u (a + 1)) := by
  have hm : 3 ≤ n + 3 := Nat.le_add_left 3 n
  obtain ⟨r, hru1, hru2⟩ := hr
  let u' := u ∘ Equiv.addLeft (r + 1)
  have hu' : D.IsChordlessCycle u' := hu.rotate (r + 1)
  have hl_idx : u' (Fin.last (n + 3)) = u r := congrArg u (by
    rw [Equiv.coe_addLeft]
    dsimp only
    rw [add_assoc, add_comm 1, IsChordlessCycle.last_add_one_fin, add_zero])
  have h0_idx : u' 0 = u (r + 1) := congrArg u (by simp)
  have h1_idx : u' 1 = u (r + 2) := congrArg u (by
    rw [Equiv.coe_addLeft]
    dsimp only
    exact IsChordlessCycle.add_one_add_one (by omega : 3 ≤ n + 4) r)
  have hl0 : D.edge (u' (Fin.last (n + 3))) (u' 0) := by rw [hl_idx, h0_idx]; exact hru1
  have h01 : D.edge (u' 0) (u' 1) := by rw [h0_idx, h1_idx]; exact hru2
  have hsub := contract_cycle_chordless hD1 hm hu' h01 hl0
  have ih_res := ih ((hD.mutation (u' 0)).subdiagram (hu'.2.1.comp (fun _ _ ↦ Fin.succ_inj.mp)))
    hsub.1 hsub.2
  intro a
  have ha0 : u' (a - (r + 1)) = u a := congrArg u (by simp [Equiv.addLeft])
  have ha1 : u' ((a - (r + 1)) + 1) = u (a + 1) := congrArg u (by
    simp only [Equiv.coe_addLeft, ← add_assoc, add_sub_cancel])
  rw [← ha0, ← ha1]
  exact oriented_of_through_aux hm hD1 hu' h01 hl0 ih_res (a - (r + 1))

private theorem isChordlessCycle_oriented_fin :
    ∀ n {K : Type} [DecidableEq K] {Γ : ExchangeDiagram K},
      Γ.IsTwoFinite → (∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j) →
      ∀ {v : Fin (n + 3) → K}, Γ.IsChordlessCycle v →
        (∀ a : Fin (n + 3), Γ.edge (v a) (v (a + 1))) ∨
          (∀ a : Fin (n + 3), Γ.edge (v (a + 1)) (v a))
  | 0, _, _, _, hΓ, h1, _, hv => isChordlessCycle_oriented_three hΓ h1 hv
  | n + 1, K, _, Γ, hΓ, h1, v, hv => by
    have step := @step_through_of_ih n
      (fun {Γ'} hD' h1' hc' ↦ isChordlessCycle_oriented_fin (K := Fin (n + 3)) n hD' h1' hc')
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨hnfwd, hnbwd⟩ := hnot
    by_cases hthr : ∃ r : Fin (n + 4), Γ.edge (v r) (v (r + 1)) ∧ Γ.edge (v (r + 1)) (v (r + 2))
    · exact hnfwd (step hΓ h1 hv hthr)
    by_cases hthrb : ∃ r : Fin (n + 4), Γ.edge (v (r + 2)) (v (r + 1)) ∧ Γ.edge (v (r + 1)) (v r)
    · obtain ⟨r, h1r, h2r⟩ := hthrb
      have hneg_cyc : (-Γ).IsChordlessCycle v := ⟨hv.1, hv.2.1, fun a b ↦ by
        rw [neg_graph]; exact hv.2.2 a b⟩
      have hres := step hΓ.neg (fun i j hij ↦ by simpa using h1 i j (by simpa using hij))
        hneg_cyc ⟨r, by simpa using h2r, by simpa using h1r⟩
      exact hnbwd (fun a ↦ by simpa using hres a)
    push Not at hthr hthrb
    obtain ⟨r, hr⟩ := not_forall.mp hnbwd
    have hr1 : Γ.edge (v r) (v (r + 1)) := (hv.edge_or_edge_succ r).resolve_right hr
    have hr12 := IsChordlessCycle.add_one_add_one (by omega : 3 ≤ n + 4) r
    have hr23 := IsChordlessCycle.add_two_add_one (by omega : 4 ≤ n + 4) r
    have hr12' := IsChordlessCycle.add_one_add_two (by omega : 4 ≤ n + 4) r
    have hr2 : Γ.edge (v (r + 2)) (v (r + 1)) := by
      rcases hv.edge_or_edge_succ (r + 1) with h | h
      · rw [hr12] at h; exact False.elim (hthr r hr1 h)
      · rw [hr12] at h; exact h
    have hr3 : Γ.edge (v (r + 2)) (v (r + 3)) := by
      rcases hv.edge_or_edge_succ (r + 2) with h | h
      · rw [hr23] at h; exact h
      · rw [hr23, ← hr12', ← hr12] at h
        exact False.elim (hthrb (r + 1) h (by rw [hr12]; exact hr2))
    exact flip_sink_on_cycle_contra
      (fun hD hD1 hc hr' ↦ step hD hD1 hc hr') hΓ h1 hv hr1 hr2 hr3

/-- **Lemma 7.4 of Fomin–Zelevinsky II**: in a 2-finite exchange diagram whose edges have weight
at least `1`, every chordless cycle is coherently oriented. -/
theorem IsTwoFinite.isChordlessCycle_oriented {Γ : ExchangeDiagram K} (hΓ : Γ.IsTwoFinite)
    (h1 : ∀ i j, Γ.graph.Adj i j → 1 ≤ Γ.weight i j) {m : ℕ} [NeZero m] {v : Fin m → K}
    (hv : Γ.IsChordlessCycle v) :
    (∀ a : Fin m, Γ.edge (v a) (v (a + 1))) ∨ (∀ a : Fin m, Γ.edge (v (a + 1)) (v a)) := by
  have hm : (m - 3) + 3 = m := Nat.sub_add_cancel hv.1
  have hsucc (a : Fin ((m - 3) + 3)) : Fin.cast hm (a + 1) = Fin.cast hm a + 1 := by
    apply Fin.ext
    simp only [Fin.val_cast, Fin.val_add, hm,
      IsChordlessCycle.fin_val_one (by omega : 2 ≤ (m - 3) + 3),
      IsChordlessCycle.fin_val_one (by omega : 2 ≤ m)]
  let Γ₀ := Γ.subdiagram (v ∘ Fin.cast hm)
  have hΓ₀ : Γ₀.IsTwoFinite := hΓ.subdiagram (hv.2.1.comp (Fin.cast_injective hm))
  have h1₀ : ∀ a b, Γ₀.graph.Adj a b → 1 ≤ Γ₀.weight a b := fun a b hab ↦ by
    rw [subdiagram_weight]
    exact h1 (v (Fin.cast hm a)) (v (Fin.cast hm b)) (by rw [subdiagram_graph] at hab; exact hab)
  have hve₀ : Γ₀.IsChordlessCycle id := by
    refine ⟨by omega, Function.injective_id, fun a b ↦ ?_⟩
    simp only [id_eq, Γ₀, subdiagram_graph, SimpleGraph.comap_adj, Function.comp_apply,
      hv.2.2, ← hsucc, (Fin.cast_injective hm).eq_iff]
  rcases isChordlessCycle_oriented_fin (m - 3) hΓ₀ h1₀ hve₀ with hfwd | hbwd
  · left; intro a
    have ha := (subdiagram_edge Γ (v ∘ Fin.cast hm) (Fin.cast hm.symm a)
      (Fin.cast hm.symm a + 1)).mp (hfwd (Fin.cast hm.symm a))
    simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq, hsucc] using ha
  · right; intro a
    have ha := (subdiagram_edge Γ (v ∘ Fin.cast hm) (Fin.cast hm.symm a + 1)
      (Fin.cast hm.symm a)).mp (hbwd (Fin.cast hm.symm a))
    simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq, hsucc] using ha

end ChordlessCycles

end TauCeti.ExchangeDiagram

namespace Matrix.IsSkewSymmetrizer

open TauCeti

section ChordlessCycles

variable {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ}

/-- Any chordless cycle in the diagram of a 2-finite skew-symmetrizable integer matrix is
coherently oriented. -/
theorem isChordlessCycle_oriented_of_isTwoFinite (h : B.IsSkewSymmetrizer s)
    (h2 : h.diagram.IsTwoFinite) {m : ℕ} [NeZero m] {v : Fin m → K}
    (hv : h.diagram.IsChordlessCycle v) :
    (∀ a : Fin m, 0 < B (v a) (v (a + 1))) ∨ (∀ a : Fin m, 0 < B (v (a + 1)) (v a)) := by
  simpa only [h.diagram_edge_iff] using
    h2.isChordlessCycle_oriented (fun _ _ ↦ h.diagram_weight_ge_one_of_adj) hv

end ChordlessCycles

end Matrix.IsSkewSymmetrizer

namespace TauCeti.ExchangeDiagram

/-! ### Mutation equivalence of orientations on acyclic diagrams (FZ II, Proposition 9.2) -/

section AcyclicOrientations

theorem subdiagram_graph_isAcyclic {K L : Type*} (Γ : ExchangeDiagram K) {f : L → K}
    (hf : Function.Injective f) (hΓ : Γ.graph.IsAcyclic) :
    (Γ.subdiagram f).graph.IsAcyclic := by
  rw [subdiagram_graph]
  exact hΓ.of_comap ⟨f, hf⟩

private theorem degree_le_one_of_graph_eq {K : Type*} [Fintype K] {G₁ G₂ : SimpleGraph K}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hG : G₁ = G₂) {v : K}
    (h : G₁.degree v ≤ 1) : G₂.degree v ≤ 1 := by
  subst hG
  convert h

private theorem isSourceOrSinkWord_neg {K : Type*} [DecidableEq K] (Γ : ExchangeDiagram K)
    (w : List K) : (-Γ).IsSourceOrSinkWord w ↔ Γ.IsSourceOrSinkWord w := by
  induction w generalizing Γ with
  | nil => simp
  | cons _ _ ih =>
    simp only [isSourceOrSinkWord_cons, isSource_neg_iff, isSink_neg_iff, or_comm, mutation_neg, ih]

private theorem lift_sourceStep_of_degree_le_one {K : Type*} [Fintype K] [DecidableEq K]
    {Γ : ExchangeDiagram K} [DecidableRel Γ.graph.Adj] {v : K}
    (hdeg : Γ.graph.degree v ≤ 1) {u : {x : K // x ≠ v}}
    (hsrc : (Γ.subdiagram Subtype.val).IsSource u) :
    ∃ p : List K, Γ.IsSourceOrSinkWord p ∧
      ((Γ.mutationWord p).subdiagram Subtype.val = (Γ.subdiagram Subtype.val).mutation u) ∧
      ∀ [DecidableRel (Γ.mutationWord p).graph.Adj], (Γ.mutationWord p).graph.degree v ≤ 1 := by
  classical
  have hv : Γ.IsSource v ∨ Γ.IsSink v := isSource_or_isSink_of_degree_le_one hdeg
  have finish {D : ExchangeDiagram K} (hD_u : D.IsSource (u : K))
      (hpre : ∃ p₀ : List K, Γ.IsSourceOrSinkWord p₀ ∧ D = Γ.mutationWord p₀ ∧
        D.subdiagram (Subtype.val : {x : K // x ≠ v} → K) = Γ.subdiagram Subtype.val) :
      ∃ p : List K, Γ.IsSourceOrSinkWord p ∧
        ((Γ.mutationWord p).subdiagram Subtype.val = (Γ.subdiagram Subtype.val).mutation u) ∧
        ∀ [DecidableRel (Γ.mutationWord p).graph.Adj], (Γ.mutationWord p).graph.degree v ≤ 1 := by
    obtain ⟨p₀, hp₀, rfl, hsub₀⟩ := hpre
    have hp : Γ.IsSourceOrSinkWord (p₀ ++ [(u : K)]) :=
      (Γ.isSourceOrSinkWord_append p₀ [(u : K)]).mpr
        ⟨hp₀, ((Γ.mutationWord p₀).isSourceOrSinkWord_cons (u : K) []).mpr
          ⟨Or.inl hD_u, isSourceOrSinkWord_nil _⟩⟩
    refine ⟨p₀ ++ [(u : K)], hp, ?_, fun {_} ↦ degree_le_one_of_graph_eq
      (Γ.mutationWord_graph_of_isSourceOrSinkWord hp).symm hdeg⟩
    rw [mutationWord_append, mutationWord_cons, mutationWord_nil,
      ← mutation_subdiagram _ Subtype.val_injective u, hsub₀]
  by_cases huv : 0 ≤ Γ.entry (u : K) v
  · refine finish ((isSource_def _ _).mpr fun j ↦ ?_)
      ⟨[], isSourceOrSinkWord_nil _, (mutationWord_nil Γ).symm, rfl⟩
    by_cases hj : j = v
    · subst hj; exact huv
    · have hs := (isSource_def _ _).mp hsrc ⟨j, hj⟩
      rw [subdiagram_entry] at hs
      exact hs
  · have hu_flip : (Γ.mutation v).IsSource (u : K) := (isSource_def _ _).mpr fun j ↦ by
      by_cases hj : j = v
      · subst hj; simp; linarith
      · rw [Γ.mutation_entry_of_isSource_or_isSink hv]
        split_ifs with h
        · rcases h with h | h <;> first | exact absurd h u.property | exact absurd h hj
        · have hs := (isSource_def _ _).mp hsrc ⟨j, hj⟩
          rw [subdiagram_entry] at hs
          exact hs
    exact finish hu_flip ⟨[v], (Γ.isSourceOrSinkWord_cons v []).mpr ⟨hv, isSourceOrSinkWord_nil _⟩,
      by rw [mutationWord_cons, mutationWord_nil],
      Γ.subdiagram_mutation_of_notMem_range hv (fun ⟨x, hx⟩ ↦ x.property hx)⟩

private theorem lift_sourceOrSinkStep_of_degree_le_one {K : Type*} [Fintype K] [DecidableEq K]
    {Γ : ExchangeDiagram K} [DecidableRel Γ.graph.Adj] {v : K}
    (hdeg : Γ.graph.degree v ≤ 1) {u : {x : K // x ≠ v}}
    (hu : (Γ.subdiagram Subtype.val).IsSource u ∨ (Γ.subdiagram Subtype.val).IsSink u) :
    ∃ p : List K, Γ.IsSourceOrSinkWord p ∧
      ((Γ.mutationWord p).subdiagram Subtype.val = (Γ.subdiagram Subtype.val).mutation u) ∧
      ∀ [DecidableRel (Γ.mutationWord p).graph.Adj], (Γ.mutationWord p).graph.degree v ≤ 1 := by
  rcases hu with hsrc | hsnk
  · exact lift_sourceStep_of_degree_le_one hdeg hsrc
  · classical
    have hdeg_neg : (-Γ).graph.degree v ≤ 1 := degree_le_one_of_graph_eq (neg_graph Γ).symm hdeg
    have hsrc_neg : ((-Γ).subdiagram Subtype.val).IsSource u := by
      rw [subdiagram_neg, isSource_neg_iff]; exact hsnk
    obtain ⟨p, hp, hsub, hdeg'⟩ := lift_sourceStep_of_degree_le_one hdeg_neg hsrc_neg
    refine ⟨p, (isSourceOrSinkWord_neg Γ p).mp hp, ?_, fun {_} ↦
      degree_le_one_of_graph_eq (by rw [mutationWord_neg, neg_graph]) hdeg'⟩
    rw [mutationWord_neg, subdiagram_neg, subdiagram_neg, mutation_neg] at hsub
    simpa only [neg_neg] using congrArg Neg.neg hsub

private theorem lift_sourceOrSinkWord_of_degree_le_one {K : Type*} [Fintype K] [DecidableEq K]
    {v : K} (w' : List {x : K // x ≠ v}) {Γ : ExchangeDiagram K} [DecidableRel Γ.graph.Adj]
    (hdeg : Γ.graph.degree v ≤ 1)
    (hw' : (Γ.subdiagram (Subtype.val : {x : K // x ≠ v} → K)).IsSourceOrSinkWord w') :
    ∃ w : List K, Γ.IsSourceOrSinkWord w ∧
      (Γ.mutationWord w).subdiagram Subtype.val =
        (Γ.subdiagram (Subtype.val : {x : K // x ≠ v} → K)).mutationWord w' := by
  induction w' generalizing Γ with
  | nil => exact ⟨[], isSourceOrSinkWord_nil _, by rw [mutationWord_nil, mutationWord_nil]⟩
  | cons u w' ih =>
    rw [isSourceOrSinkWord_cons] at hw'
    obtain ⟨hu, hw''⟩ := hw'
    obtain ⟨p, hp, hsub, hdeg'⟩ := lift_sourceOrSinkStep_of_degree_le_one hdeg hu
    let Γ₁ := Γ.mutationWord p
    have hw1 : (Γ₁.subdiagram (Subtype.val : {x : K // x ≠ v} → K)).IsSourceOrSinkWord w' := by
      rw [hsub]; exact hw''
    let _ : DecidableRel Γ₁.graph.Adj := Classical.decRel _
    obtain ⟨q, hq, hsubq⟩ := ih hdeg' hw1
    exact ⟨p ++ q, (isSourceOrSinkWord_append Γ p q).mpr ⟨hp, hq⟩,
      by rw [mutationWord_append, hsubq, hsub, mutationWord_cons]⟩

private theorem entry_eq_zero_of_degree_le_one_of_ne {K : Type*} [Fintype K]
    {Γ : ExchangeDiagram K} [DecidableRel Γ.graph.Adj] {v x₀ j : K}
    (hdeg : Γ.graph.degree v ≤ 1) (hx₀ : Γ.entry v x₀ ≠ 0) (hj : j ≠ x₀) :
    Γ.entry v j = 0 := by
  classical
  by_contra hjne
  have hmem1 : x₀ ∈ Γ.graph.neighborFinset v := by simpa [Γ.graph_adj] using hx₀
  have hmem2 : j ∈ Γ.graph.neighborFinset v := by simpa [Γ.graph_adj] using hjne
  have h2 : 2 ≤ (Γ.graph.neighborFinset v).card :=
    Finset.one_lt_card.mpr ⟨x₀, hmem1, j, hmem2, hj.symm⟩
  rw [← Γ.graph.card_neighborFinset_eq_degree] at hdeg
  omega

private theorem mutation_eq_of_subdiagram_of_degree_le_one {K : Type*} [Fintype K] [DecidableEq K]
    {Γ₃ Γ₂ : ExchangeDiagram K} [DecidableRel Γ₃.graph.Adj] {v : K}
    (hdeg3 : Γ₃.graph.degree v ≤ 1) (hv3 : Γ₃.IsSource v ∨ Γ₃.IsSink v)
    (hw3 : ∀ i j, Γ₃.weight i j = Γ₂.weight i j)
    (hsub3 : Γ₃.subdiagram (Subtype.val : {x : K // x ≠ v} → K) = Γ₂.subdiagram Subtype.val)
    (hne : ¬∀ j : K, Γ₃.entry v j = Γ₂.entry v j) :
    Γ₃.mutation v = Γ₂ := by
  obtain ⟨x₀, hx₀⟩ := not_forall.mp hne
  have hne0 : Γ₃.entry v x₀ ≠ 0 := fun h0 ↦ by
    rcases Γ₃.entry_eq_or_neg_of_weight_eq (hw3 v x₀) with h | h
    · exact hx₀ h
    · rw [h0] at h
      exact hx₀ (by linarith)
  have hflip : Γ₃.entry v x₀ = -Γ₂.entry v x₀ :=
    (Γ₃.entry_eq_or_neg_of_weight_eq (hw3 v x₀)).resolve_left hx₀
  ext i j
  rcases eq_or_ne i v with rfl | hi
  · rcases eq_or_ne j x₀ with rfl | hj
    · rw [mutation_entry_self_left, hflip]
      exact _root_.neg_neg (Γ₂.entry i j)
    · have hj0 := entry_eq_zero_of_degree_le_one_of_ne hdeg3 hne0 hj
      have hj0' : Γ₂.entry i j = 0 :=
        (Γ₂.weight_eq_zero_iff i j).mp ((hw3 i j).symm.trans (by simp [hj0]))
      simp [hj0, hj0']
  · rcases eq_or_ne j v with rfl | hj
    · rw [mutation_entry_self_right]
      rcases eq_or_ne i x₀ with rfl | hix
      · rw [Γ₃.skew, Γ₂.skew, hflip]; ring
      · have hi0 := entry_eq_zero_of_degree_le_one_of_ne hdeg3 hne0 hix
        have hi0' : Γ₂.entry j i = 0 :=
          (Γ₂.weight_eq_zero_iff j i).mp ((hw3 j i).symm.trans (by simp [hi0]))
        rw [Γ₃.skew, Γ₂.skew, hi0, hi0']; norm_num
    · rw [Γ₃.mutation_entry_of_isSource_or_isSink hv3 i j]
      split_ifs with h
      · rcases h with rfl | rfl <;> contradiction
      · rw [← subdiagram_entry Γ₃ (Subtype.val : {x : K // x ≠ v} → K) ⟨i, hi⟩ ⟨j, hj⟩,
          ← subdiagram_entry Γ₂ (Subtype.val : {x : K // x ≠ v} → K) ⟨i, hi⟩ ⟨j, hj⟩, hsub3]

private theorem exists_sourceOrSinkWord_of_card :
    ∀ n {K : Type*} [Fintype K] [DecidableEq K] {Γ₁ Γ₂ : ExchangeDiagram K},
      Fintype.card K = n → Γ₁.graph.IsAcyclic → (∀ i j, Γ₁.weight i j = Γ₂.weight i j) →
      ∃ w : List K, Γ₁.IsSourceOrSinkWord w ∧ Γ₁.mutationWord w = Γ₂
  | 0, K, _, _, Γ₁, Γ₂, hcard, _, _ => by
    have hempty : IsEmpty K := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨[], isSourceOrSinkWord_nil _, by ext i; exact False.elim (hempty.false i)⟩
  | n + 1, K, _, _, Γ₁, Γ₂, hcard, hacyc, hw => by
    classical
    have hne : Nonempty K := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv⟩ := SimpleGraph.IsAcyclic.exists_degree_le_one hacyc
    let K' := {x : K // x ≠ v}
    have hcard' : Fintype.card K' = n := by simp [K', hcard]
    obtain ⟨w', hw', hmut'⟩ := exists_sourceOrSinkWord_of_card n
      (Γ₂ := Γ₂.subdiagram (Subtype.val : K' → K)) hcard'
      (Γ₁.subdiagram_graph_isAcyclic Subtype.val_injective hacyc)
      (fun i j ↦ by rw [subdiagram_weight, subdiagram_weight]; exact hw i.val j.val)
    obtain ⟨w₀, hw₀, hsub₀⟩ := lift_sourceOrSinkWord_of_degree_le_one w' hv hw'
    let Γ₃ := Γ₁.mutationWord w₀
    have hsub3 : Γ₃.subdiagram Subtype.val = Γ₂.subdiagram (Subtype.val : K' → K) :=
      hsub₀.trans hmut'
    have hdeg3 : Γ₃.graph.degree v ≤ 1 :=
      degree_le_one_of_graph_eq (Γ₁.mutationWord_graph_of_isSourceOrSinkWord hw₀).symm hv
    have hv3 : Γ₃.IsSource v ∨ Γ₃.IsSink v := isSource_or_isSink_of_degree_le_one hdeg3
    have hw3 : ∀ i j, Γ₃.weight i j = Γ₂.weight i j := fun i j ↦
      (Γ₁.mutationWord_weight_of_isSourceOrSinkWord hw₀ i j).trans (hw i j)
    by_cases heq : ∀ j : K, Γ₃.entry v j = Γ₂.entry v j
    · refine ⟨w₀, hw₀, ?_⟩
      ext i j
      rcases eq_or_ne i v with rfl | hi
      · exact heq j
      · rcases eq_or_ne j v with rfl | hj
        · rw [Γ₃.skew, Γ₂.skew, heq i]
        · rw [← subdiagram_entry Γ₃ (Subtype.val : K' → K) ⟨i, hi⟩ ⟨j, hj⟩,
            ← subdiagram_entry Γ₂ (Subtype.val : K' → K) ⟨i, hi⟩ ⟨j, hj⟩, hsub3]
    · refine ⟨w₀ ++ [v], (Γ₁.isSourceOrSinkWord_append w₀ [v]).mpr
        ⟨hw₀, (Γ₃.isSourceOrSinkWord_cons v []).mpr ⟨hv3, isSourceOrSinkWord_nil _⟩⟩, ?_⟩
      rw [mutationWord_append, mutationWord_cons, mutationWord_nil]
      exact mutation_eq_of_subdiagram_of_degree_le_one hdeg3 hv3 hw3 hsub3 heq

/-- **Proposition 9.2 of Fomin–Zelevinsky II**: on a finite acyclic exchange diagram, any two
orientations with the same edge weights are connected by source/sink mutations. -/
theorem exists_isSourceOrSinkWord_mutationWord_eq_of_isAcyclic {K : Type*} [Finite K]
    [DecidableEq K] {Γ₁ Γ₂ : ExchangeDiagram K} (hacyc : Γ₁.graph.IsAcyclic)
    (hw : ∀ i j, Γ₁.weight i j = Γ₂.weight i j) :
    ∃ w : List K, Γ₁.IsSourceOrSinkWord w ∧ Γ₁.mutationWord w = Γ₂ := by
  let _ := Fintype.ofFinite K
  exact exists_sourceOrSinkWord_of_card (Fintype.card K) rfl hacyc hw

theorem exists_mutationWord_eq_of_isAcyclic {K : Type*} [Finite K] [DecidableEq K]
    {Γ₁ Γ₂ : ExchangeDiagram K} (hacyc : Γ₁.graph.IsAcyclic)
    (hw : ∀ i j, Γ₁.weight i j = Γ₂.weight i j) :
    ∃ w : List K, Γ₁.mutationWord w = Γ₂ :=
  let ⟨w, _, h⟩ := exists_isSourceOrSinkWord_mutationWord_eq_of_isAcyclic hacyc hw
  ⟨w, h⟩

end AcyclicOrientations

end TauCeti.ExchangeDiagram

namespace Matrix.IsSkewSymmetrizer

open TauCeti

section AcyclicCartan

variable {K : Type*} [DecidableEq K]

private theorem eq_of_diagram_eq_of_cartanCompanion_eq {B₁ B₂ : Matrix K K ℤ}
    {s₁ s₂ : K → ℤ} (h₁ : B₁.IsSkewSymmetrizer s₁) (h₂ : B₂.IsSkewSymmetrizer s₂)
    (hdiag : h₁.diagram = h₂.diagram) (hcomp : B₁.cartanCompanion = B₂.cartanCompanion) :
    B₁ = B₂ := by
  ext i j
  by_cases hij : i = j
  · subst hij; rw [h₁.apply_self, h₂.apply_self]
  · have habs : |B₁ i j| = |B₂ i j| := by
      have hc := congrFun (congrFun hcomp i) j
      simp only [cartanCompanion_apply_of_ne _ hij, neg_inj] at hc
      exact hc
    rcases lt_trichotomy (B₁ i j) 0 with hneg | hzero | hpos
    · have h2neg : B₂ i j < 0 := by
        rw [← h₂.apply_pos_iff (i := j) (j := i), ← h₂.diagram_edge_iff, ← hdiag,
          h₁.diagram_edge_iff]
        exact (h₁.apply_pos_iff (i := j) (j := i)).mpr hneg
      rw [abs_of_neg hneg, abs_of_neg h2neg] at habs; linarith
    · rw [hzero]; symm
      simpa [cartanCompanion_apply_of_ne _ hij, hzero] using congrFun (congrFun hcomp i) j
    · have h2pos : 0 < B₂ i j := by
        rw [← h₂.diagram_edge_iff, ← hdiag, h₁.diagram_edge_iff]; exact hpos
      rw [abs_of_pos hpos, abs_of_pos h2pos] at habs; exact habs

/-- Two skew-symmetrizable matrices sharing an acyclic Cartan companion are mutation
equivalent (via source/sink mutations). -/
theorem exists_matrixMutationWord_eq_of_isAcyclic [Finite K] {B₁ B₂ : Matrix K K ℤ}
    {s₁ s₂ : K → ℤ} (h₁ : B₁.IsSkewSymmetrizer s₁) (h₂ : B₂.IsSkewSymmetrizer s₂)
    (hcomp : B₁.cartanCompanion = B₂.cartanCompanion)
    (hacyc : (diagramGraph B₁.cartanCompanion).IsAcyclic) :
    ∃ w : List K, matrixMutationWord (Function.Embedding.refl K) B₁ w = B₂ := by
  have hw : ∀ i j, h₁.diagram.weight i j = h₂.diagram.weight i j := by
    intro i j
    rw [h₁.diagram_weight, h₂.diagram_weight]
    by_cases hij : i = j
    · subst hij; simp [h₁.apply_self, h₂.apply_self]
    · exact_mod_cast (B₁.cartanCompanion_apply_mul_apply_of_ne hij).symm.trans
        ((congrArg (fun M : Matrix K K ℤ ↦ M i j * M j i) hcomp).trans
          (B₂.cartanCompanion_apply_mul_apply_of_ne hij))
  have hacyc' : h₁.diagram.graph.IsAcyclic := by simpa [h₁.diagram_graph] using hacyc
  obtain ⟨w, hsrc, hmut⟩ :=
    ExchangeDiagram.exists_isSourceOrSinkWord_mutationWord_eq_of_isAcyclic hacyc' hw
  refine ⟨w, eq_of_diagram_eq_of_cartanCompanion_eq (h₁.matrixMutationWord w) h₂ ?_ ?_⟩
  · simpa only [h₁.diagram_matrixMutationWord] using hmut
  · rw [h₁.cartanCompanion_matrixMutationWord_of_isSourceOrSinkWord hsrc, hcomp]

/-- Two skew-symmetrizable matrices sharing a finite-type Cartan companion are mutation
equivalent. -/
theorem exists_matrixMutationWord_eq_of_isFiniteType [Finite K] {B₁ B₂ : Matrix K K ℤ}
    {s₁ s₂ : K → ℤ} (h₁ : B₁.IsSkewSymmetrizer s₁) (h₂ : B₂.IsSkewSymmetrizer s₂)
    (hcomp : B₁.cartanCompanion = B₂.cartanCompanion)
    (hft : IsFiniteType B₁.cartanCompanion) :
    ∃ w : List K, matrixMutationWord (Function.Embedding.refl K) B₁ w = B₂ :=
  exists_matrixMutationWord_eq_of_isAcyclic h₁ h₂ hcomp hft.isAcyclic_diagramGraph

/-- Package the Cartan companion of a skew-symmetrizable integer matrix as a
`SymmetrizableDatum`. -/
def toSymmetrizableDatum {B : Matrix K K ℤ} {s : K → ℤ} (h : B.IsSkewSymmetrizer s) :
    SymmetrizableDatum K where
  cartan := B.cartanCompanion
  diag := B.cartanCompanion_apply_self
  offDiag_nonpos := fun _ _ hij ↦ B.cartanCompanion_nonpos_of_ne hij
  zero_comm := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp only [cartanCompanion_apply_of_ne _ hij, cartanCompanion_apply_of_ne _ (Ne.symm hij),
        neg_eq_zero, abs_eq_zero, h.apply_eq_zero_iff]
  symmetrizer i := (s i).toNat
  symmetrizer_pos i := by
    have : 0 < s i := h.pos i
    omega
  symmetrizes i j := by
    have hp := h.pos i
    have hq := h.pos j
    rw [Int.toNat_of_nonneg hp.le, Int.toNat_of_nonneg hq.le]
    exact h.mul_cartanCompanion_apply i j

/-- Every skew-symmetrizable matrix whose Cartan companion has an acyclic diagram is mutation
equivalent to a bipartite matrix with the same Cartan companion. -/
theorem exists_matrixMutationWord_isBipartite_of_isAcyclic [Finite K] {B : Matrix K K ℤ}
    {s : K → ℤ} (h : B.IsSkewSymmetrizer s) (hacyc : (diagramGraph B.cartanCompanion).IsAcyclic) :
    ∃ w : List K,
      (matrixMutationWord (Function.Embedding.refl K) B w).IsBipartite ∧
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion = B.cartanCompanion := by
  let _ := Fintype.ofFinite K
  have hb : (diagramGraph B.cartanCompanion).IsBipartite := hacyc.isBipartite
  obtain ⟨c⟩ := Nonempty.map ((diagramGraph B.cartanCompanion).recolorOfEquiv finTwoEquiv) hb
  let A := h.toSymmetrizableDatum
  have hc' : (diagramGraph A.cartan).Coloring Bool := c
  let B' := A.bipartiteMatrix hc'
  have hB' := A.isSkewSymmetrizer_bipartiteMatrix hc'
  have hcomp : B'.cartanCompanion = B.cartanCompanion := A.cartanCompanion_bipartiteMatrix hc'
  obtain ⟨w, hw⟩ := exists_matrixMutationWord_eq_of_isAcyclic h hB' hcomp.symm hacyc
  refine ⟨w, ?_, ?_⟩
  · rw [hw]; exact A.isBipartite_bipartiteMatrix hc'
  · rw [hw]; exact hcomp

/-- Every skew-symmetrizable matrix whose Cartan companion is of finite type is mutation
equivalent to a bipartite matrix with the same Cartan companion. -/
theorem exists_matrixMutationWord_isBipartite_of_isFiniteType [Finite K] {B : Matrix K K ℤ}
    {s : K → ℤ} (h : B.IsSkewSymmetrizer s) (hft : IsFiniteType B.cartanCompanion) :
    ∃ w : List K,
      (matrixMutationWord (Function.Embedding.refl K) B w).IsBipartite ∧
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion = B.cartanCompanion :=
  exists_matrixMutationWord_isBipartite_of_isAcyclic h hft.isAcyclic_diagramGraph

end AcyclicCartan

end Matrix.IsSkewSymmetrizer

/-! ### Checks -/

section Checks

open TauCeti

private def checkG2Matrix : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -3, 0]

private theorem checkG2Skew : checkG2Matrix.IsSkewSymmetrizer ![3, 1] :=
  ⟨by decide, by decide⟩

example : checkG2Skew.diagram.weight 0 1 = 3 ∧ checkG2Skew.diagram.IsTwoFinite := by
  have hmut (w : List (Fin 2)) (i j : Fin 2) :
      |matrixMutationWord (Function.Embedding.refl (Fin 2)) checkG2Matrix w i j *
        matrixMutationWord (Function.Embedding.refl (Fin 2)) checkG2Matrix w j i| ≤ 3 := by
    by_cases hij : i = j
    · subst hij; simp [checkG2Skew.matrixMutationWord w |>.apply_self]
    · have hle : ∀ i j : Fin 2, i ≠ j → |checkG2Matrix i j * checkG2Matrix j i| ≤ 3 := by
        intro a b _
        fin_cases a <;> fin_cases b <;> norm_num [checkG2Matrix]
      exact (forall_abs_matrixMutationWord_mul_le_iff_of_card_le_two (by simp) checkG2Matrix 3).mpr
        hle w i j hij
  refine ⟨by norm_num [checkG2Skew.diagram_weight, checkG2Matrix], ?_⟩
  exact checkG2Skew.isTwoFinite_diagram_iff.mpr fun w i j _ ↦ hmut w i j

private def checkAffineA11Matrix : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; -2, 0]

private theorem checkAffineA11Skew : checkAffineA11Matrix.IsSkewSymmetrizer ![1, 1] :=
  ⟨by decide, by decide⟩

example : ¬checkAffineA11Skew.diagram.IsTwoFinite := by
  intro h2
  have hw := h2.weight_le_three 0 1
  norm_num [checkAffineA11Skew.diagram_weight, checkAffineA11Matrix] at hw

private def checkNonorientedTriangleMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, 1; -1, 0, 1; -1, -1, 0]

private theorem checkNonorientedTriangleSkew :
    checkNonorientedTriangleMatrix.IsSkewSymmetrizer ![1, 1, 1] :=
  ⟨by decide, by decide⟩

example : ¬checkNonorientedTriangleSkew.diagram.IsTwoFinite := by
  intro h2
  have hw := (h2.mutation 1).weight_le_three 0 2
  rw [← checkNonorientedTriangleSkew.diagram_matrixMutation 1,
    (checkNonorientedTriangleSkew.matrixMutation 1).diagram_weight] at hw
  have hm :
      matrixMutation (Function.Embedding.refl (Fin 3))
        checkNonorientedTriangleMatrix 1 0 2 = 2 := by
    norm_num [matrixMutation_apply, checkNonorientedTriangleMatrix, posPart_def, negPart_def]
  have hm' :
      matrixMutation (Function.Embedding.refl (Fin 3))
        checkNonorientedTriangleMatrix 1 2 0 = -2 := by
    norm_num [matrixMutation_apply, checkNonorientedTriangleMatrix, posPart_def, negPart_def]
  rw [hm, hm'] at hw
  norm_num at hw

private def checkLinearA3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; -1, 0, 1; 0, -1, 0]
private def checkBipartiteA3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; -1, 0, -1; 0, 1, 0]

example : matrixMutation (Function.Embedding.refl (Fin 3)) checkLinearA3 2 = checkBipartiteA3 ∧
    checkLinearA3.cartanCompanion = checkBipartiteA3.cartanCompanion := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [matrixMutation_apply, cartanCompanion_apply, checkLinearA3, checkBipartiteA3,
        posPart_def, negPart_def]

end Checks
