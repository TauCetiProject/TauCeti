/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.QuasiCartan.Basic

import TauCeti.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Mutation of quasi-Cartan companions and cycles through the mutated vertex

This module defines the Barot–Geiss–Zelevinsky mutation `Matrix.quasiCartanMutation` of a
quasi-Cartan companion, proves that it is realized on symmetrizations by an involutive congruence
(preserving positive definiteness and, when chordless 3-cycles are oriented, the quasi-Cartan
companion property), and proves that chordless cycles through the mutated vertex remain coherently
oriented.

## Main definitions

* `Matrix.quasiCartanMutation`: the Barot–Geiss–Zelevinsky mutation of a quasi-Cartan companion.
* `TauCeti.ExchangeDiagram.AllChordlessCyclesOriented`: every chordless cycle of an exchange
  diagram is coherently oriented.

## Main results

* `Matrix.IsQuasiCartanCompanion.posDef_quasiCartanMutation`: mutation preserves positive
  definiteness of the symmetrization.
* `Matrix.IsQuasiCartanCompanion.matrixMutation`: mutation produces a quasi-Cartan companion of
  the mutated exchange matrix when chordless 3-cycles are oriented.
* `TauCeti.ExchangeDiagram.AllChordlessCyclesOriented.of_isAcyclic`: every acyclic diagram has all
  chordless cycles oriented.
* `Matrix.IsSkewSymmetrizer.isChordlessCycle_oriented_matrixMutation_of_mem_range`: any chordless
  cycle in the mutated diagram passing through the mutated vertex `k` is coherently oriented.

## References

* M. Barot, C. Geiss, and A. Zelevinsky, *Cluster algebras of finite type and positive
  symmetrizable matrices*, J. London Math. Soc. (2) 73 (2006), 545–564, §3.
-/

public section

open Matrix TauCeti

/-! ### Mutation of quasi-Cartan companions -/

namespace Matrix

section QuasiCartanMutation

variable {K : Type*} [DecidableEq K]

/-- Barot–Geiss–Zelevinsky mutation of a quasi-Cartan companion `A` at vertex `k` relative to the
exchange matrix `B`. -/
def quasiCartanMutation (B A : Matrix K K ℤ) (k : K) : Matrix K K ℤ :=
  Matrix.of fun i j ↦
    if i = k then
      if j = k then A k k
      else if 0 < B k j then A k j else -A k j
    else if j = k then
      if 0 < B k i then A i k else -A i k
    else if (0 < B i k ∧ 0 < B k j) ∨ (B i k < 0 ∧ B k j < 0) then
      A i j - A i k * A k j
    else A i j

@[simp]
theorem quasiCartanMutation_apply_self (B A : Matrix K K ℤ) (k : K) :
    quasiCartanMutation B A k k k = A k k := by
  simp [quasiCartanMutation]

@[simp]
theorem quasiCartanMutation_apply_row (B A : Matrix K K ℤ) {k j : K} (hj : j ≠ k) :
    quasiCartanMutation B A k k j = if 0 < B k j then A k j else -A k j := by
  simp [quasiCartanMutation, hj]

@[simp]
theorem quasiCartanMutation_apply_col (B A : Matrix K K ℤ) {k i : K} (hi : i ≠ k) :
    quasiCartanMutation B A k i k = if 0 < B k i then A i k else -A i k := by
  simp [quasiCartanMutation, hi]

theorem quasiCartanMutation_apply_of_ne (B A : Matrix K K ℤ) {k i j : K} (hi : i ≠ k)
    (hj : j ≠ k) :
    quasiCartanMutation B A k i j =
      if (0 < B i k ∧ 0 < B k j) ∨ (B i k < 0 ∧ B k j < 0) then A i j - A i k * A k j
      else A i j := by
  simp [quasiCartanMutation, hi, hj]

/-- The involutive congruence matrix `R` realizing `quasiCartanMutation`. -/
private def quasiCartanCongruence (B A : Matrix K K ℤ) (k : K) : Matrix K K ℤ :=
  Matrix.of fun i j ↦
    if i = k then (if j = k then -1 else if 0 < B k j then -A k j else 0)
    else if i = j then 1 else 0

private theorem quasiCartanCongruence_mul_self [Fintype K] (B A : Matrix K K ℤ) (k : K) :
    quasiCartanCongruence B A k * quasiCartanCongruence B A k = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i = k
  · rw [hi]
    by_cases hj : k = j
    · rw [← hj, Finset.sum_eq_single k (fun r _ hr ↦ by simp [quasiCartanCongruence, hr])
        (by simp)]
      simp [quasiCartanCongruence]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        Finset.sum_eq_single j (fun r hr hrj ↦ by
          have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
          simp [quasiCartanCongruence, hrk, hrj]) (by simp [Ne.symm hj])]
      simp only [quasiCartanCongruence, Matrix.of_apply, ↓reduceIte, Ne.symm hj, hj]
      split_ifs <;> ring
  · have hsum : ∑ r : K, quasiCartanCongruence B A k i r * quasiCartanCongruence B A k r j =
        quasiCartanCongruence B A k i i * quasiCartanCongruence B A k i j :=
      Finset.sum_eq_single i (fun r _ hr ↦ by simp [quasiCartanCongruence, hi, hr.symm]) (by simp)
    rw [hsum]
    by_cases hij : i = j
    · subst hij; simp [quasiCartanCongruence, hi]
    · simp [quasiCartanCongruence, hi, hij]

private theorem sum_quasiCartanCongruence_col [Fintype K] (B A : Matrix K K ℤ) (k p : K)
    (f : K → ℚ) :
    ∑ q : K, ((quasiCartanCongruence B A k q p : ℤ) : ℚ) * f q =
      if p = k then -f k
      else f p + (if 0 < B k p then -(A k p : ℚ) else 0) * f k := by
  by_cases hp : p = k
  · subst hp
    rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [quasiCartanCongruence, hq]) (by simp)]
    simp [quasiCartanCongruence]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      Finset.sum_eq_single p (fun q hq hqp ↦ by
        have hqk : q ≠ k := (Finset.mem_erase.mp hq).1
        simp [quasiCartanCongruence, hqk, hqp]) (by simp [hp])]
    simp [quasiCartanCongruence, hp, add_comm]

private theorem symmetrization_quasiCartanMutation_eq_conj_offDiag {B : Matrix K K ℤ}
    {s : K → ℤ} {A : Matrix K K ℤ} (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A) {k i j : K} (hi : i ≠ k) (hj : j ≠ k) :
    (s i : ℚ) * (quasiCartanMutation B A k i j : ℚ) =
      (if j = k then -((s i : ℚ) * (A i k : ℚ) +
          (if 0 < B k i then -(A k i : ℚ) else 0) * ((s k : ℚ) * (A k k : ℚ)))
        else (s i : ℚ) * (A i j : ℚ) +
          (if 0 < B k i then -(A k i : ℚ) else 0) * ((s k : ℚ) * (A k j : ℚ)) +
          (if 0 < B k j then -(A k j : ℚ) else 0) *
            ((s i : ℚ) * (A i k : ℚ) +
              (if 0 < B k i then -(A k i : ℚ) else 0) * ((s k : ℚ) * (A k k : ℚ)))) := by
  have hkk : (A k k : ℚ) = 2 := by exact_mod_cast hA.diag k
  have hski : (s k : ℚ) * (A k i : ℚ) = (s i : ℚ) * (A i k : ℚ) := by
    exact_mod_cast hA.symmetrizes k i
  have hBki : B i k = 0 → (A i k : ℚ) = 0 := fun h0 ↦
    by exact_mod_cast (hA.apply_eq_zero_iff hi).mpr h0
  have hBkj : B k j = 0 → (A k j : ℚ) = 0 := fun h0 ↦
    by exact_mod_cast (hA.apply_eq_zero_iff hj.symm).mpr h0
  have hneg_i : B i k < 0 ↔ 0 < B k i := (h.apply_pos_iff (i := k) (j := i)).symm
  have hpos_i : 0 < B i k ↔ B k i < 0 := h.apply_pos_iff (i := i) (j := k)
  simp only [quasiCartanMutation_apply_of_ne _ _ hi hj, hj, ite_false]
  rcases lt_trichotomy (B k i) 0 with hki_neg | hki_zero | hki_pos <;>
    rcases lt_trichotomy (B k j) 0 with hkj_neg | hkj_zero | hkj_pos
  · have hik_pos : 0 < B i k := hpos_i.mpr hki_neg
    simp [hik_pos, hkj_neg, hki_neg.not_gt, not_lt.mpr hik_pos.le, not_lt.mpr hkj_neg.le]
  · have hAj : (A k j : ℚ) = 0 := hBkj hkj_zero
    simp [hkj_zero, hki_neg.not_gt, hAj]
  · have hik_pos : 0 < B i k := hpos_i.mpr hki_neg
    simp [hik_pos, hkj_pos, hki_neg.not_gt, not_lt.mpr hkj_pos.le]; ring
  · have hik_zero : B i k = 0 := h.apply_eq_zero_iff.mpr hki_zero
    simp [hik_zero, hki_zero, hBki hik_zero]
  · have hik_zero : B i k = 0 := h.apply_eq_zero_iff.mpr hki_zero
    simp [hik_zero, hki_zero, hkj_zero, hBki hik_zero]
  · have hik_zero : B i k = 0 := h.apply_eq_zero_iff.mpr hki_zero
    simp [hik_zero, hki_zero, hkj_pos, hBki hik_zero]
  · have hik_neg : B i k < 0 := hneg_i.mpr hki_pos
    simp [hik_neg, hkj_neg, not_lt.mpr hik_neg.le, hki_pos, not_lt.mpr hkj_neg.le]
    linear_combination (A k j : ℚ) * hski
  · have hAj : (A k j : ℚ) = 0 := hBkj hkj_zero
    simp [hkj_zero, hki_pos, hAj]
  · have hik_neg : B i k < 0 := hneg_i.mpr hki_pos
    simp [hik_neg, hkj_pos, not_lt.mpr hik_neg.le, hki_pos, not_lt.mpr hkj_pos.le, hkk]
    linear_combination -(A k j : ℚ) * hski

private theorem symmetrization_quasiCartanMutation_eq_conj_aux [Fintype K] {B : Matrix K K ℤ}
    {s : K → ℤ} {A : Matrix K K ℤ} (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A) (k i j : K) :
    ((s i : ℚ) * ((quasiCartanMutation B A k i j : ℤ) : ℚ)) =
      ∑ p : K, ((if i = k then -((s k : ℚ) * (A k p : ℚ))
        else (s i : ℚ) * (A i p : ℚ) +
          (if 0 < B k i then -(A k i : ℚ) else 0) * ((s k : ℚ) * (A k p : ℚ))) *
        ((quasiCartanCongruence B A k p j : ℤ) : ℚ)) := by
  simp_rw [mul_comm _ ((quasiCartanCongruence B A k _ j : ℤ) : ℚ)]
  rw [sum_quasiCartanCongruence_col]
  have hkk : (A k k : ℚ) = 2 := by exact_mod_cast hA.diag k
  have hski : (s k : ℚ) * (A k i : ℚ) = (s i : ℚ) * (A i k : ℚ) := by
    exact_mod_cast hA.symmetrizes k i
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi hj; simp [quasiCartanMutation]
  · subst hi
    simp only [quasiCartanMutation_apply_row _ _ hj, ↓reduceIte, hj]
    split_ifs <;> simp only [hkk] <;> push_cast <;> ring
  · subst hj
    simp only [quasiCartanMutation_apply_col _ _ hi, hi, ↓reduceIte]
    split_ifs <;> push_cast
    · simp only [hkk]; linear_combination -2 * hski
    · ring
  · simpa [hi, hj] using symmetrization_quasiCartanMutation_eq_conj_offDiag h hA hi hj

private theorem symmetrization_quasiCartanMutation_eq_conj [Fintype K] {B : Matrix K K ℤ}
    {s : K → ℤ} {A : Matrix K K ℤ} (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A) (k : K) :
    (Matrix.of fun i j ↦ (s i : ℚ) * ((quasiCartanMutation B A k i j : ℤ) : ℚ)) =
      ((quasiCartanCongruence B A k).map (Int.cast : ℤ → ℚ))ᴴ *
        (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)) *
        ((quasiCartanCongruence B A k).map (Int.cast : ℤ → ℚ)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial,
    Matrix.of_apply]
  have hcol (p : K) :
      ∑ q : K, ((quasiCartanCongruence B A k q i : ℤ) : ℚ) * ((s q : ℚ) * (A q p : ℚ)) =
        if i = k then -((s k : ℚ) * (A k p : ℚ))
        else (s i : ℚ) * (A i p : ℚ) +
          (if 0 < B k i then -(A k i : ℚ) else 0) * ((s k : ℚ) * (A k p : ℚ)) := by
    simpa only [← Finset.sum_mul] using
      sum_quasiCartanCongruence_col B A k i (fun q ↦ (s q : ℚ) * (A q p : ℚ))
  simp_rw [hcol]
  exact symmetrization_quasiCartanMutation_eq_conj_aux h hA k i j

/-- Mutation of a quasi-Cartan companion preserves positive definiteness of its symmetrization. -/
theorem IsQuasiCartanCompanion.posDef_quasiCartanMutation [Finite K] {B : Matrix K K ℤ}
    {s : K → ℤ} {A : Matrix K K ℤ} (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef) (k : K) :
    (Matrix.of fun i j ↦ (s i : ℚ) * ((quasiCartanMutation B A k i j : ℤ) : ℚ)).PosDef := by
  let _ := Fintype.ofFinite K
  rw [symmetrization_quasiCartanMutation_eq_conj h hA k]
  let Rq : Matrix K K ℚ := (quasiCartanCongruence B A k).map (Int.cast : ℤ → ℚ)
  have hRq_mul : Rq * Rq = 1 := by
    have hRq' : Rq = (Int.castRingHom ℚ).mapMatrix (quasiCartanCongruence B A k) := by
      ext a b; rfl
    rw [hRq', ← map_mul, quasiCartanCongruence_mul_self B A k, map_one]
  have hRq_inj : Function.Injective Rq.mulVec := fun x y hxy ↦ by
    have h1 := congrArg Rq.mulVec hxy
    simpa only [Matrix.mulVec_mulVec, hRq_mul, Matrix.one_mulVec] using h1
  exact hpd.conjTranspose_mul_mul_same hRq_inj

private theorem abs_sub_of_same_sign {x y : ℤ} (hsign : Int.sign x = Int.sign y) :
    |x - y| = |(|x| - |y|)| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [abs_of_neg hx, abs_of_neg hy, show -x - -y = -(x - y) by ring, abs_neg]
  · simp [Int.sign_eq_neg_one_of_neg hx] at hsign
  · simp [Int.sign_eq_neg_one_of_neg hx, Int.sign_eq_one_of_pos hy] at hsign
  · simp [Int.sign_eq_neg_one_of_neg hy] at hsign
  · simp
  · simp [Int.sign_eq_one_of_pos hy] at hsign
  · simp [Int.sign_eq_one_of_pos hx, Int.sign_eq_neg_one_of_neg hy] at hsign
  · simp [Int.sign_eq_one_of_pos hx] at hsign
  · rw [abs_of_pos hx, abs_of_pos hy]

private theorem abs_add_of_opposite_sign {x y : ℤ}
    (hx : x < 0 ∧ 0 < y ∨ 0 < x ∧ y < 0) :
    |x + y| = |(|x| - |y|)| := by
  rcases hx with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_neg hx, abs_of_pos hy, show -x - y = -(x + y) by ring, abs_neg]
  · rw [abs_of_pos hx, abs_of_neg hy, sub_neg_eq_add]

private theorem opposite_sign_of_oriented_triangle {K' : Type*} {B : Matrix K' K' ℤ}
    {s : K' → ℤ} (h : B.IsSkewSymmetrizer s)
    (htri : ∀ {v : Fin 3 → K'}, h.diagram.IsChordlessCycle v →
      (∀ a : Fin 3, h.diagram.edge (v a) (v (a + 1))) ∨
        (∀ a : Fin 3, h.diagram.edge (v (a + 1)) (v a)))
    {i j k : K'} (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) (hBij : B i j ≠ 0)
    (hsign : (0 < B i k ∧ 0 < B k j) ∨ (B i k < 0 ∧ B k j < 0)) :
    (0 < B i k ∧ 0 < B k j ∧ B i j < 0) ∨ (B i k < 0 ∧ B k j < 0 ∧ 0 < B i j) := by
  classical
  have hBjk : B j k ≠ 0 := by
    rcases hsign with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      exact (h.apply_eq_zero_iff (i := k) (j := j)).not.mp (by omega)
  have hBki : B k i ≠ 0 := by
    rcases hsign with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      exact (h.apply_eq_zero_iff (i := i) (j := k)).not.mp (by omega)
  have hadj_of (x y : K') (hxy : x ≠ y) (hBxy : B x y ≠ 0) : h.diagram.graph.Adj x y := by
    rw [h.diagram_graph, diagramGraph_adj]
    exact ⟨hxy, by simpa [hxy] using hBxy,
      by simpa [hxy.symm] using (h.apply_eq_zero_iff (i := x) (j := y)).not.mp hBxy⟩
  let v : Fin 3 → K' := ![i, j, k]
  have hv : h.diagram.IsChordlessCycle v := by
    refine ⟨le_rfl, fun a b hab ↦ ?_, fun a b ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all [v]
    · constructor
      · intro ha; have hab : a ≠ b := fun he ↦ h.diagram.graph.ne_of_adj ha (congrArg v he)
        fin_cases a <;> fin_cases b <;> simp_all
      · rintro (rfl | rfl)
        · fin_cases a
          · exact hadj_of i j hij hBij
          · exact hadj_of j k hj hBjk
          · exact hadj_of k i hi.symm hBki
        · fin_cases b
          · exact hadj_of j i hij.symm ((h.apply_eq_zero_iff (i := i) (j := j)).not.mp hBij)
          · exact hadj_of k j hj.symm ((h.apply_eq_zero_iff (i := j) (j := k)).not.mp hBjk)
          · exact hadj_of i k hi ((h.apply_eq_zero_iff (i := k) (j := i)).not.mp hBki)
  rcases htri hv with hfwd | hbwd
  · have h20 : h.diagram.edge k i := by simpa [v] using hfwd 2
    have h01 : h.diagram.edge i j := by simpa [v] using hfwd 0
    rw [h.diagram_edge_iff] at h20 h01
    rcases hsign with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact absurd ((h.apply_pos_iff (i := k) (j := i)).mp h20) (by linarith)
    · exact Or.inr ⟨h1, h2, h01⟩
  · have h10 : h.diagram.edge j i := by simpa [v] using hbwd 0
    have h21 : h.diagram.edge k j := by simpa [v] using hbwd 1
    rw [h.diagram_edge_iff] at h10 h21
    rcases hsign with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact Or.inl ⟨h1, h2, (h.apply_pos_iff (i := j) (j := i)).mp h10⟩
    · linarith

private theorem matrixMutation_abs_of_oriented_triangle {B : Matrix K K ℤ} {s : K → ℤ}
    (h : B.IsSkewSymmetrizer s)
    (htri : ∀ {v : Fin 3 → K}, h.diagram.IsChordlessCycle v →
      (∀ a : Fin 3, h.diagram.edge (v a) (v (a + 1))) ∨
        (∀ a : Fin 3, h.diagram.edge (v (a + 1)) (v a)))
    {k i j : K} (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) (hBij : B i j ≠ 0)
    (hsign : (0 < B i k ∧ 0 < B k j) ∨ (B i k < 0 ∧ B k j < 0)) :
    |matrixMutation (Function.Embedding.refl K) B k i j| = |(|B i j| - |B i k * B k j|)| := by
  rw [matrixMutation_apply_of_ne (row := Function.Embedding.refl K) hi hj]
  simp only [Function.Embedding.refl_apply]
  rcases opposite_sign_of_oriented_triangle h htri hij hi hj hBij hsign with
    ⟨h1, h2, hBij_neg⟩ | ⟨h1, h2, hBij_pos⟩
  · rw [posPart_eq_self.mpr h1.le, posPart_eq_self.mpr h2.le,
      negPart_eq_zero.mpr h1.le, zero_mul, sub_zero]
    exact abs_add_of_opposite_sign (Or.inl ⟨hBij_neg, mul_pos h1 h2⟩)
  · rw [posPart_eq_zero.mpr h1.le, zero_mul, add_zero,
      negPart_eq_neg.mpr h1.le, negPart_eq_neg.mpr h2.le]
    have heq : B i j - -B i k * -B k j = B i j + -(B i k * B k j) := by ring
    rw [heq,
      abs_add_of_opposite_sign (Or.inr ⟨hBij_pos, neg_lt_zero.mpr (mul_pos_of_neg_of_neg h1 h2)⟩),
      abs_neg]

private theorem quasiCartanMutation_abs_offDiag_of_ne {B : Matrix K K ℤ} {s : K → ℤ}
    {A : Matrix K K ℤ} (h : B.IsSkewSymmetrizer s) (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef)
    (htri : ∀ {v : Fin 3 → K}, h.diagram.IsChordlessCycle v →
      (∀ a : Fin 3, h.diagram.edge (v a) (v (a + 1))) ∨
        (∀ a : Fin 3, h.diagram.edge (v (a + 1)) (v a)))
    {k i j : K} (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    |quasiCartanMutation B A k i j| =
      |matrixMutation (Function.Embedding.refl K) B k i j| := by
  rw [quasiCartanMutation_apply_of_ne _ _ hi hj]
  by_cases hsign : (0 < B i k ∧ 0 < B k j) ∨ (B i k < 0 ∧ B k j < 0)
  · simp only [hsign, ite_true]
    by_cases hBij : B i j = 0
    · have hAij : A i j = 0 := (hA.apply_eq_zero_iff hij).mpr hBij
      rw [matrixMutation_apply_of_ne (row := Function.Embedding.refl K) hi hj]
      simp only [Function.Embedding.refl_apply, hBij, hAij, zero_sub, zero_add, abs_neg]
      rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [posPart_eq_self.mpr h1.le, posPart_eq_self.mpr h2.le,
          negPart_eq_zero.mpr h1.le, zero_mul, sub_zero, abs_mul, abs_mul,
          hA.abs_offDiag i k hi, hA.abs_offDiag k j hj.symm]
      · rw [posPart_eq_zero.mpr h1.le, zero_mul,
          negPart_eq_neg.mpr h1.le, negPart_eq_neg.mpr h2.le,
          show 0 - -B i k * -B k j = -(B i k * B k j) by ring, abs_neg, abs_mul, abs_mul,
          hA.abs_offDiag i k hi, hA.abs_offDiag k j hj.symm]
    · have hBki : B k i ≠ 0 := by rcases hsign with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact (h.apply_eq_zero_iff (i := i) (j := k)).not.mp (by omega)
      have hBjk : B j k ≠ 0 := by rcases hsign with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        exact (h.apply_eq_zero_iff (i := k) (j := j)).not.mp (by omega)
      have hsignA : Int.sign (A i j) = Int.sign (A i k * A k j) := by
        rw [hA.sign_triangle_of_posDef h hpd hij hi hj hBij hBjk hBki, Int.sign_mul]
      rw [abs_sub_of_same_sign hsignA, abs_mul, hA.abs_offDiag i j hij,
        hA.abs_offDiag i k hi, hA.abs_offDiag k j hj.symm,
        matrixMutation_abs_of_oriented_triangle h htri hij hi hj hBij hsign, abs_mul]
  · simp only [hsign, ite_false]
    rw [matrixMutation_apply_of_ne (row := Function.Embedding.refl K) hi hj]
    simp only [Function.Embedding.refl_apply]
    have h1 : (B i k)⁺ * (B k j)⁺ = 0 := by
      by_cases h1a : B i k ≤ 0
      · simp [posPart_eq_zero.mpr h1a]
      · have h2a : B k j ≤ 0 := by by_contra! hgt; exact hsign (Or.inl ⟨not_le.mp h1a, hgt⟩)
        simp [posPart_eq_zero.mpr h2a]
    have h2 : (B i k)⁻ * (B k j)⁻ = 0 := by
      by_cases h1a : 0 ≤ B i k
      · simp [negPart_eq_zero.mpr h1a]
      · have h2a : 0 ≤ B k j := by by_contra! hlt; exact hsign (Or.inr ⟨not_le.mp h1a, hlt⟩)
        simp [negPart_eq_zero.mpr h2a]
    rw [h1, h2, add_zero, sub_zero, hA.abs_offDiag i j hij]

private theorem symmetrizes_quasiCartanMutation {B : Matrix K K ℤ} {s : K → ℤ} {A : Matrix K K ℤ}
    (h : B.IsSkewSymmetrizer s) (hA : B.IsQuasiCartanCompanion s A) (k i j : K) :
    s i * quasiCartanMutation B A k i j = s j * quasiCartanMutation B A k j i := by
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi hj; rfl
  · subst hi
    rw [quasiCartanMutation_apply_row _ _ hj, quasiCartanMutation_apply_col _ _ hj]
    split_ifs <;> simp [hA.symmetrizes]
  · subst hj
    rw [quasiCartanMutation_apply_col _ _ hi, quasiCartanMutation_apply_row _ _ hi]
    split_ifs <;> simp [hA.symmetrizes]
  · rw [quasiCartanMutation_apply_of_ne _ _ hi hj, quasiCartanMutation_apply_of_ne _ _ hj hi]
    have hcond : ((0 < B i k ∧ 0 < B k j) ∨ (B i k < 0 ∧ B k j < 0)) ↔
        ((0 < B j k ∧ 0 < B k i) ∨ (B j k < 0 ∧ B k i < 0)) := by
      simp only [h.apply_pos_iff (i := i) (j := k), h.apply_pos_iff (i := k) (j := j),
        h.apply_pos_iff (i := j) (j := k), h.apply_pos_iff (i := k) (j := i)]
      tauto
    by_cases h1 : (0 < B i k ∧ 0 < B k j) ∨ (B i k < 0 ∧ B k j < 0)
    · have h2 : (0 < B j k ∧ 0 < B k i) ∨ (B j k < 0 ∧ B k i < 0) := hcond.mp h1
      simp only [h1, ite_true, h2]
      linear_combination hA.symmetrizes i j - A k j * hA.symmetrizes i k -
        A k i * hA.symmetrizes k j
    · have h2 : ¬((0 < B j k ∧ 0 < B k i) ∨ (B j k < 0 ∧ B k i < 0)) := mt hcond.mpr h1
      simp only [h1, ite_false, h2]
      exact hA.symmetrizes i j

/-- When `A` has positive definite symmetrization and every chordless 3-cycle in `h.diagram` is
oriented, `quasiCartanMutation B A k` is a quasi-Cartan companion of `matrixMutation B k`. -/
theorem IsQuasiCartanCompanion.matrixMutation {B : Matrix K K ℤ} {s : K → ℤ} {A : Matrix K K ℤ}
    (h : B.IsSkewSymmetrizer s) (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef)
    (htri : ∀ {v : Fin 3 → K}, h.diagram.IsChordlessCycle v →
      (∀ a : Fin 3, h.diagram.edge (v a) (v (a + 1))) ∨
        (∀ a : Fin 3, h.diagram.edge (v (a + 1)) (v a)))
    (k : K) :
    (TauCeti.matrixMutation (Function.Embedding.refl K) B k).IsQuasiCartanCompanion s
      (quasiCartanMutation B A k) where
  diag i := by
    by_cases hi : i = k
    · subst hi; simp [hA.diag]
    · rw [quasiCartanMutation_apply_of_ne _ _ hi hi]
      have hnot : ¬((0 < B i k ∧ 0 < B k i) ∨ (B i k < 0 ∧ B k i < 0)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · linarith [(h.apply_pos_iff (i := i) (j := k)).mp h1]
        · linarith [(h.apply_pos_iff (i := i) (j := k)).mpr h2]
      simp [hnot, hA.diag]
  abs_offDiag i j hij := by
    by_cases hi : i = k
    · rw [hi, quasiCartanMutation_apply_row _ _ (hi ▸ hij).symm]
      split_ifs <;> simp [hA.abs_offDiag k j (hi ▸ hij)]
    · by_cases hj : j = k
      · rw [hj, quasiCartanMutation_apply_col _ _ (hj ▸ hij)]
        split_ifs <;> simp [hA.abs_offDiag i k (hj ▸ hij)]
      · exact quasiCartanMutation_abs_offDiag_of_ne h hA hpd htri hij hi hj
  symmetrizes i j := symmetrizes_quasiCartanMutation h hA k i j

end QuasiCartanMutation

end Matrix

/-! ### Coherent orientation of chordless cycles and cycles through the mutated vertex -/

namespace TauCeti.ExchangeDiagram

/-- Every chordless cycle of `Γ` is coherently oriented. -/
def AllChordlessCyclesOriented {K : Type*} (Γ : ExchangeDiagram K) : Prop :=
  ∀ {m : ℕ} [NeZero m] {v : Fin m → K}, Γ.IsChordlessCycle v →
    (∀ a : Fin m, Γ.edge (v a) (v (a + 1))) ∨ (∀ a : Fin m, Γ.edge (v (a + 1)) (v a))

theorem allChordlessCyclesOriented_def {K : Type*} (Γ : ExchangeDiagram K) :
    Γ.AllChordlessCyclesOriented ↔
      ∀ {m : ℕ} [NeZero m] {v : Fin m → K}, Γ.IsChordlessCycle v →
        (∀ a : Fin m, Γ.edge (v a) (v (a + 1))) ∨ (∀ a : Fin m, Γ.edge (v (a + 1)) (v a)) :=
  Iff.rfl

@[simp]
theorem allChordlessCyclesOriented_neg_iff {K : Type*} (Γ : ExchangeDiagram K) :
    (-Γ).AllChordlessCyclesOriented ↔ Γ.AllChordlessCyclesOriented := by
  constructor
  · intro h m _ v hv
    simpa [or_comm] using h ((isChordlessCycle_neg_iff Γ v).mpr hv)
  · intro h m _ v hv
    simpa [or_comm] using h ((isChordlessCycle_neg_iff Γ v).mp hv)

/-- An acyclic exchange diagram vacuously has all chordless cycles oriented. -/
theorem AllChordlessCyclesOriented.of_isAcyclic {K : Type*} {Γ : ExchangeDiagram K}
    (hacyc : Γ.graph.IsAcyclic) : Γ.AllChordlessCyclesOriented := by
  intro m _ v hv
  obtain ⟨hm, e, -⟩ := (isChordlessCycle_iff_exists_embedding_cycleGraph).mp hv
  exact False.elim
    ((SimpleGraph.isAcyclic_iff_free_cycleGraph.mp hacyc) m hm ⟨⟨e.toHom, e.injective⟩⟩)

end TauCeti.ExchangeDiagram

namespace Matrix.IsSkewSymmetrizer

section CyclesThroughVertex

variable {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ} {A : Matrix K K ℤ}

/-- Negating the exchange matrix reverses all edges in its mutated diagram. -/
theorem diagram_neg_matrixMutation (h : B.IsSkewSymmetrizer s) (k : K) :
    (h.neg.matrixMutation k).diagram = -(h.matrixMutation k).diagram := by
  rw [h.neg.diagram_matrixMutation, h.diagram_matrixMutation, h.diagram_neg,
    ExchangeDiagram.mutation_neg]

private theorem diagram_eq_mutation_matrixMutation (h : B.IsSkewSymmetrizer s) (k : K) :
    h.diagram = (h.matrixMutation k).diagram.mutation k := by
  rw [← (h.matrixMutation k).diagram_matrixMutation k]
  congr 1; ext i j
  exact congrFun (congrFun (matrixMutation_matrixMutation (Function.Embedding.refl K) B k).symm i) j

private theorem oriented_of_k_zero_three_fwd (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef) (k : K)
    {v : Fin 3 → K} (hv0 : v 0 = k) (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (h20 : (h.matrixMutation k).diagram.edge (v 2) (v 0))
    (h01 : (h.matrixMutation k).diagram.edge (v 0) (v 1)) :
    ∀ a : Fin 3, (h.matrixMutation k).diagram.edge (v a) (v (a + 1)) := by
  set h' := h.matrixMutation k
  rcases hv.edge_or_edge_succ 1 with h12 | h21
  · intro a; fin_cases a <;> assumption
  · exfalso
    have he1 := h'.one_le_diagram_weight_of_adj (hv.adj_succ 2)
    have he2 := h'.one_le_diagram_weight_of_adj (hv.adj_succ 0)
    have he3 := h'.one_le_diagram_weight_of_adj ((hv.adj_iff 1 2).mpr (Or.inl rfl))
    have w20 : 1 ≤ h'.diagram.entry (v 2) k := hv0 ▸ h'.diagram.one_le_entry_of_edge h20 he1
    have w01 : 1 ≤ h'.diagram.entry k (v 1) := hv0 ▸ h'.diagram.one_le_entry_of_edge h01 he2
    have w21 : 1 ≤ h'.diagram.entry (v 2) (v 1) :=
      h'.diagram.one_le_entry_of_edge h21 (by simpa only [ExchangeDiagram.weight_symm] using he3)
    have hmut : h.diagram.entry (v 2) (v 1) =
        h'.diagram.entry (v 2) (v 1) + h'.diagram.entry (v 2) k * h'.diagram.entry k (v 1) := by
      rw [h.diagram_eq_mutation_matrixMutation k]
      exact h'.diagram.mutation_entry_of_edge_edge (hv0 ▸ h20) (hv0 ▸ h01)
    have hge : 2 ≤ h.diagram.entry (v 2) (v 1) := by nlinarith
    have hw : 4 ≤ h.diagram.weight (v 2) (v 1) := by rw [ExchangeDiagram.weight_def]; nlinarith
    rw [h.diagram_weight] at hw
    have hle : |B (v 2) (v 1) * B (v 1) (v 2)| ≤ 3 :=
      hA.abs_mul_le_three_of_posDef h hpd (hv.injective.ne (by decide))
    have hleR : |(B (v 2) (v 1) * B (v 1) (v 2) : ℝ)| ≤ 3 := by exact_mod_cast hle
    linarith

private theorem oriented_of_k_zero_three_source (h : B.IsSkewSymmetrizer s)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K)
    {v : Fin 3 → K} (hv0 : v 0 = k) (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (h01 : (h.matrixMutation k).diagram.edge (v 0) (v 1))
    (h02 : (h.matrixMutation k).diagram.edge (v 0) (v 2)) : False := by
  set B' := TauCeti.matrixMutation (Function.Embedding.refl K) B k
  set h' := h.matrixMutation k
  have h12_eq : B (v 1) (v 2) = B' (v 1) (v 2) := by
    have hne1 : v 1 ≠ k := hv0 ▸ hv.injective.ne (by decide)
    have hne2 : v 2 ≠ k := hv0 ▸ hv.injective.ne (by decide)
    have hB' : B = TauCeti.matrixMutation (Function.Embedding.refl K) B' k :=
      (matrixMutation_matrixMutation (Function.Embedding.refl K) B k).symm
    rw [hB', matrixMutation_apply_of_ne (row := Function.Embedding.refl K) hne1 hne2]
    rw [h'.diagram_edge_iff, hv0] at h01 h02
    simp only [Function.Embedding.refl_apply]
    have h1k : B' (v 1) k < 0 := (h'.apply_pos_iff (i := k) (j := v 1)).mp h01
    rw [posPart_eq_zero.mpr h1k.le, zero_mul, add_zero, negPart_eq_zero.mpr h02.le,
      mul_zero, sub_zero]
  have hvB : h.diagram.IsChordlessCycle v := by
    refine ⟨hv.three_le, hv.injective, fun a b ↦ ?_⟩
    rw [← hv.adj_iff a b, h.diagram_graph, h'.diagram_graph, diagramGraph_adj, diagramGraph_adj]
    refine and_congr_right fun _ ↦ ?_
    fin_cases a <;> fin_cases b <;>
      simp [B', hv0, h12_eq, h.apply_eq_zero_iff, h'.apply_eq_zero_iff]
  rw [h'.diagram_edge_iff, hv0] at h01 h02
  rcases hori hvB with hfwd | hbwd
  · have h01' := hfwd 0
    rw [h.diagram_edge_iff] at h01'
    simp only [Fin.reduceAdd, hv0] at h01'
    have h01'' : B k (v 1) = -B' k (v 1) := by simp [B']
    linarith [h01', show 0 < B' k (v 1) from h01]
  · have h02' := hbwd 2
    rw [h.diagram_edge_iff] at h02'
    simp only [Fin.reduceAdd, hv0] at h02'
    have h02'' : B k (v 2) = -B' k (v 2) := by simp [B']
    linarith [h02', show 0 < B' k (v 2) from h02]

private theorem oriented_of_k_zero_three (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K)
    {v : Fin 3 → K} (hv0 : v 0 = k) (hv : (h.matrixMutation k).diagram.IsChordlessCycle v) :
    (∀ a : Fin 3, (h.matrixMutation k).diagram.edge (v a) (v (a + 1))) ∨
      (∀ a : Fin 3, (h.matrixMutation k).diagram.edge (v (a + 1)) (v a)) := by
  have h_neg : (h.neg.matrixMutation k).diagram.IsChordlessCycle v := by
    rw [h.diagram_neg_matrixMutation k, ExchangeDiagram.isChordlessCycle_neg_iff]; exact hv
  have hori_neg : h.neg.diagram.AllChordlessCyclesOriented := by
    rw [h.diagram_neg, ExchangeDiagram.allChordlessCyclesOriented_neg_iff]; exact hori
  rcases hv.edge_or_edge_succ 0 with h01 | h10 <;> rcases hv.edge_or_edge_succ 2 with h20 | h02
  · exact Or.inl (oriented_of_k_zero_three_fwd h hA hpd k hv0 hv h20 h01)
  · exact False.elim (oriented_of_k_zero_three_source h hori k hv0 hv h01 h02)
  · have h10' : (h.neg.matrixMutation k).diagram.edge (v 0) (v 1) := by
      rw [h.diagram_neg_matrixMutation k, ExchangeDiagram.neg_edge]; exact h10
    have h20' : (h.neg.matrixMutation k).diagram.edge (v 0) (v 2) := by
      rw [h.diagram_neg_matrixMutation k, ExchangeDiagram.neg_edge]; exact h20
    exact False.elim (oriented_of_k_zero_three_source h.neg hori_neg k hv0 h_neg h10' h20')
  · have h02' : (h.neg.matrixMutation k).diagram.edge (v 2) (v 0) := by
      rw [h.diagram_neg_matrixMutation k, ExchangeDiagram.neg_edge]; exact h02
    have h10' : (h.neg.matrixMutation k).diagram.edge (v 0) (v 1) := by
      rw [h.diagram_neg_matrixMutation k, ExchangeDiagram.neg_edge]; exact h10
    have hres := oriented_of_k_zero_three_fwd h.neg hA.neg hpd k hv0 h_neg h02' h10'
    right; intro a
    simpa only [h.diagram_neg_matrixMutation k, ExchangeDiagram.neg_edge] using hres a

private theorem oriented_of_k_zero_ge_four_source_entry (h : B.IsSkewSymmetrizer s) (k : K)
    {n : ℕ} {v : Fin (n + 1) → K} (hv0 : v 0 = k)
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (h01 : (h.matrixMutation k).diagram.edge (v 0) (v 1))
    (h0l : (h.matrixMutation k).diagram.edge (v 0) (v (Fin.last n))) (a b : Fin (n + 1)) :
    h.diagram.entry (v a) (v b) =
      if a = 0 ∨ b = 0 then -(h.matrixMutation k).diagram.entry (v a) (v b)
      else (h.matrixMutation k).diagram.entry (v a) (v b) := by
  set h' := h.matrixMutation k
  rw [h.diagram_eq_mutation_matrixMutation k]
  by_cases ha : a = 0
  · subst ha; simp [hv0]
  · by_cases hb : b = 0
    · subst hb; simp [hv0]
    · simp only [ha, hb, or_self, ite_false]
      by_cases ha_adj : a = 1 ∨ a = Fin.last n
      · by_cases hb_adj : b = 1 ∨ b = Fin.last n
        · have hsrc (j : Fin (n + 1)) (hj : j = 1 ∨ j = Fin.last n) :
              h'.diagram.edge k (v j) := by
            rcases hj with rfl | rfl
            · exact hv0 ▸ h01
            · exact hv0 ▸ h0l
          refine h'.diagram.mutation_entry_eq_of_no_two_step_path_in_either_direction
            (hv0 ▸ hv.injective.ne ha) (hv0 ▸ hv.injective.ne hb) ?_ ?_
          · exact Or.inl
              ((h'.diagram.entry_neg_iff (v a) k).mpr
                ((h'.diagram.edge_def k (v a)).mp (hsrc a ha_adj))).le
          · exact Or.inr ((h'.diagram.edge_def k (v b)).mp (hsrc b hb_adj)).le
        · have hk0' : h'.diagram.entry (v 0) (v b) = 0 := hv.entry_eq_zero_of_not_consecutive
            (fun heq ↦ hb_adj (Or.inl (by simpa using heq)))
            (fun heq ↦ hb_adj (Or.inr (Fin.ext (by
              have := (Fin.add_one_eq_zero_iff b).mp (by simpa using heq.symm)
              simp only [Fin.val_last]; omega))))
          exact h'.diagram.mutation_entry_of_eq_zero (hv0 ▸ hv.injective.ne ha)
            (hv0 ▸ hv.injective.ne hb) (Or.inr (by simpa [hv0] using hk0'))
      · have hk0' : h'.diagram.entry (v a) (v 0) = 0 := hv.entry_eq_zero_of_not_consecutive
          (fun heq ↦ ha_adj (Or.inr (Fin.ext (by
            have := (Fin.add_one_eq_zero_iff a).mp (by simpa using heq.symm)
            simp only [Fin.val_last]; omega))))
          (fun heq ↦ ha_adj (Or.inl (by simpa using heq)))
        exact h'.diagram.mutation_entry_of_eq_zero (hv0 ▸ hv.injective.ne ha)
          (hv0 ▸ hv.injective.ne hb) (Or.inl (by simpa [hv0] using hk0'))

private theorem oriented_of_k_zero_ge_four_source (h : B.IsSkewSymmetrizer s)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K) {n : ℕ}
    {v : Fin (n + 1) → K} (hv0 : v 0 = k) (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (h01 : (h.matrixMutation k).diagram.edge (v 0) (v 1))
    (h0l : (h.matrixMutation k).diagram.edge (v 0) (v (Fin.last n))) : False := by
  set h' := h.matrixMutation k
  have hentry := oriented_of_k_zero_ge_four_source_entry h k hv0 hv h01 h0l
  have hvB : h.diagram.IsChordlessCycle v := by
    refine ⟨hv.three_le, hv.injective, fun a b ↦ ?_⟩
    rw [← hv.adj_iff a b, ExchangeDiagram.graph_adj, ExchangeDiagram.graph_adj, hentry]
    split_ifs <;> simp
  rcases hori hvB with hfwd | hbwd
  · have h1 := hfwd 0
    rw [ExchangeDiagram.edge_def, hentry, ite_eq_left (Or.inl rfl), neg_pos,
      ← ExchangeDiagram.entry_pos_iff] at h1
    exact h'.diagram.edge_asymm h01 (by simpa [ExchangeDiagram.edge_def] using h1)
  · have hl := hbwd (Fin.last n)
    rw [Fin.last_add_one, ExchangeDiagram.edge_def, hentry, ite_eq_left (Or.inl rfl), neg_pos,
      ← ExchangeDiagram.entry_pos_iff] at hl
    exact h'.diagram.edge_asymm h0l (by simpa [ExchangeDiagram.edge_def] using hl)

private theorem oriented_of_k_zero_ge_four_entry_eq (h : B.IsSkewSymmetrizer s) (k : K)
    {n : ℕ} [NeZero n] {v : Fin (n + 1) → K} (hv0 : v 0 = k)
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    {a b : Fin n} (hab : ¬((a + 1 = 0 ∧ b = 0) ∨ (b + 1 = 0 ∧ a = 0))) :
    h.diagram.entry (v a.succ) (v b.succ) =
      (h.matrixMutation k).diagram.entry (v a.succ) (v b.succ) := by
  set h' := h.matrixMutation k
  rw [h.diagram_eq_mutation_matrixMutation k]
  rcases eq_or_ne a b with rfl | hne
  · simp
  have hk0 (c : Fin n) (hc1 : c.succ ≠ 1) (hcl : c.succ ≠ Fin.last n) :
      h'.diagram.entry (v c.succ) k = 0 := by
    have hk0' : h'.diagram.entry (v c.succ) (v 0) = 0 := hv.entry_eq_zero_of_not_consecutive
      (fun heq ↦ hcl (Fin.ext (by
        have := (Fin.add_one_eq_zero_iff c.succ).mp (by simpa using heq.symm)
        simp only [Fin.val_last]; omega)))
      (fun heq ↦ hc1 (by simpa using heq))
    simpa [hv0] using hk0'
  refine h'.diagram.mutation_entry_of_eq_zero (hv0 ▸ hv.injective.ne (Fin.succ_ne_zero a))
    (hv0 ▸ hv.injective.ne (Fin.succ_ne_zero b)) ?_
  by_cases ha1 : a.succ = 1
  · have ha0 : a = 0 := Fin.succ_eq_one_iff.mp ha1
    have hb1 : b.succ ≠ 1 := fun h1 ↦ hne (ha0.trans (Fin.succ_eq_one_iff.mp h1).symm)
    have hbl : b.succ ≠ Fin.last n := fun hl ↦
      hab (Or.inr ⟨Fin.succ_eq_last_iff_add_one_eq_zero.mp hl, ha0⟩)
    exact Or.inr ((h'.diagram.entry_eq_zero_iff _ _).mp (hk0 b hb1 hbl))
  · by_cases hal : a.succ = Fin.last n
    · have ha0 : a + 1 = 0 := Fin.succ_eq_last_iff_add_one_eq_zero.mp hal
      have hb1 : b.succ ≠ 1 := fun h1 ↦ hab (Or.inl ⟨ha0, Fin.succ_eq_one_iff.mp h1⟩)
      have hbl : b.succ ≠ Fin.last n := fun hl ↦ hne (Fin.succ_injective _ (hal.trans hl.symm))
      exact Or.inr ((h'.diagram.entry_eq_zero_iff _ _).mp (hk0 b hb1 hbl))
    · exact Or.inl (hk0 a ha1 hal)

private theorem oriented_of_k_zero_ge_four_subcycle (h : B.IsSkewSymmetrizer s) (k : K)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) {v : Fin (n + 1) → K} (hv0 : v 0 = k)
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (hlast_one : h.diagram.edge (v (Fin.last n)) (v 1)) :
    h.diagram.IsChordlessCycle (v ∘ Fin.succ) := by
  refine ⟨hn, hv.injective.comp (Fin.succ_injective n), fun a b ↦ ?_⟩
  by_cases hcon : (a + 1 = 0 ∧ b = 0) ∨ (b + 1 = 0 ∧ a = 0)
  · have hadjB : h.diagram.graph.Adj (v a.succ) (v b.succ) := by
      rw [ExchangeDiagram.graph_adj_iff_edge_or_edge]
      rcases hcon with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · left; simpa [Fin.succ_eq_last_iff_add_one_eq_zero.mpr ha] using hlast_one
      · right; simpa [Fin.succ_eq_last_iff_add_one_eq_zero.mpr hb] using hlast_one
    refine iff_of_true hadjB ?_
    rcases hcon with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · exact Or.inl ha.symm
    · exact Or.inr hb.symm
  · have heq := oriented_of_k_zero_ge_four_entry_eq h k hv0 hv hcon
    rw [Function.comp_apply, Function.comp_apply, ExchangeDiagram.graph_adj, heq,
      ← ExchangeDiagram.graph_adj, hv.adj_iff]
    have hsucc (x y : Fin n) (hx : x + 1 ≠ 0 ∨ y ≠ 0) :
        y.succ = x.succ + 1 ↔ y = x + 1 := by
      by_cases hx0 : x + 1 = 0
      · have hy0 : y ≠ 0 := hx.resolve_left (not_not.mpr hx0)
        rw [Fin.succ_eq_last_iff_add_one_eq_zero.mpr hx0, Fin.last_add_one]
        exact iff_of_false (Fin.succ_ne_zero y) (fun h' ↦ hy0 (h'.trans hx0))
      · rw [← Fin.succ_add_one_of_add_one_ne_zero hx0, Fin.succ_inj]
    rw [hsucc a b (or_iff_not_imp_left.mpr fun h1 h2 ↦ hcon (Or.inl ⟨not_not.mp h1, h2⟩)),
      hsucc b a (or_iff_not_imp_left.mpr fun h1 h2 ↦ hcon (Or.inr ⟨not_not.mp h1, h2⟩))]

private theorem oriented_of_k_zero_ge_four_fwd (h : B.IsSkewSymmetrizer s)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K) {n : ℕ} (hn : 3 ≤ n)
    {v : Fin (n + 1) → K} (hv0 : v 0 = k) (hv : (h.matrixMutation k).diagram.IsChordlessCycle v)
    (hl0 : (h.matrixMutation k).diagram.edge (v (Fin.last n)) (v 0))
    (h01 : (h.matrixMutation k).diagram.edge (v 0) (v 1)) :
    ∀ a : Fin (n + 1), (h.matrixMutation k).diagram.edge (v a) (v (a + 1)) := by
  set h' := h.matrixMutation k
  have : NeZero n := ⟨by omega⟩
  have hlast_one : h.diagram.edge (v (Fin.last n)) (v 1) := by
    have h0 : h'.diagram.entry (v (Fin.last n)) (v 1) = 0 := by
      refine hv.entry_eq_zero_of_not_consecutive ?_ ?_
      · rw [Fin.last_add_one]
        intro h1; have hv1 := congrArg Fin.val h1
        simp only [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 1), Fin.val_zero] at hv1
        omega
      · intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_last, Fin.val_add, Fin.val_one',
          Nat.mod_eq_of_lt (by omega : 1 < n + 1)] at hval
        rw [Nat.mod_eq_of_lt (by omega)] at hval
        omega
    rw [ExchangeDiagram.edge_def, h.diagram_eq_mutation_matrixMutation k,
      h'.diagram.mutation_entry_of_edge_edge (hv0 ▸ hl0) (hv0 ▸ h01), h0, zero_add]
    exact mul_pos ((h'.diagram.edge_def _ _).mp (hv0 ▸ hl0))
      ((h'.diagram.edge_def _ _).mp (hv0 ▸ h01))
  have hfwd : ∀ a : Fin n, h.diagram.edge (v a.succ) (v (a + 1).succ) := by
    rcases hori (oriented_of_k_zero_ge_four_subcycle h k hn hv0 hv hlast_one) with h1 | h2
    · exact h1
    · exfalso
      let a0 : Fin n := -1
      have ha0 : a0 + 1 = 0 := by simp [a0]
      have h20 := h2 a0
      dsimp only [Function.comp_apply] at h20
      rw [ha0, Fin.succ_zero_eq_one', Fin.succ_eq_last_iff_add_one_eq_zero.mpr ha0] at h20
      exact h.diagram.edge_asymm hlast_one h20
  intro c
  rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨a, rfl⟩
  · simpa using h01
  · by_cases ha : a + 1 = 0
    · simpa [Fin.succ_eq_last_iff_add_one_eq_zero.mpr ha, Fin.last_add_one] using hl0
    · have heq := oriented_of_k_zero_ge_four_entry_eq h k hv0 hv (a := a) (b := a + 1)
        (by rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
            · exact ha h1
            · subst h2
              have hv1 := congrArg Fin.val h1
              simp only [zero_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
                Fin.val_add, Fin.val_zero] at hv1
              rw [Nat.mod_eq_of_lt (by omega)] at hv1; omega)
      rw [← Fin.succ_add_one_of_add_one_ne_zero ha, ExchangeDiagram.edge_def, ← heq]
      exact (h.diagram.edge_def _ _).mp (hfwd a)

private theorem oriented_of_k_zero_ge_four (h : B.IsSkewSymmetrizer s)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K) {n : ℕ} (hn : 3 ≤ n)
    {v : Fin (n + 1) → K} (hv0 : v 0 = k) (hv : (h.matrixMutation k).diagram.IsChordlessCycle v) :
    (∀ a : Fin (n + 1), (h.matrixMutation k).diagram.edge (v a) (v (a + 1))) ∨
      (∀ a : Fin (n + 1), (h.matrixMutation k).diagram.edge (v (a + 1)) (v a)) := by
  have h_neg : (h.neg.matrixMutation k).diagram.IsChordlessCycle v := by
    rw [h.diagram_neg_matrixMutation k, ExchangeDiagram.isChordlessCycle_neg_iff]; exact hv
  have hori_neg : h.neg.diagram.AllChordlessCyclesOriented := by
    rw [h.diagram_neg, ExchangeDiagram.allChordlessCyclesOriented_neg_iff]; exact hori
  have hln := hv.edge_or_edge_succ (Fin.last n)
  rw [Fin.last_add_one] at hln
  rcases hv.edge_or_edge_succ 0 with h01 | h10 <;> rcases hln with hl0 | h0l
  · exact Or.inl (oriented_of_k_zero_ge_four_fwd h hori k hn hv0 hv hl0 (by simpa using h01))
  · exact False.elim (oriented_of_k_zero_ge_four_source h hori k hv0 hv (by simpa using h01) h0l)
  · have h10' : (h.neg.matrixMutation k).diagram.edge (v 0) (v 1) := by
      rw [h.diagram_neg_matrixMutation k, ExchangeDiagram.neg_edge]; simpa using h10
    have hl0' : (h.neg.matrixMutation k).diagram.edge (v 0) (v (Fin.last n)) := by
      rw [h.diagram_neg_matrixMutation k, ExchangeDiagram.neg_edge]; exact hl0
    exact False.elim (oriented_of_k_zero_ge_four_source h.neg hori_neg k hv0 h_neg h10' hl0')
  · have h0l' : (h.neg.matrixMutation k).diagram.edge (v (Fin.last n)) (v 0) := by
      rw [h.diagram_neg_matrixMutation k, ExchangeDiagram.neg_edge]; exact h0l
    have h10' : (h.neg.matrixMutation k).diagram.edge (v 0) (v 1) := by
      rw [h.diagram_neg_matrixMutation k, ExchangeDiagram.neg_edge]; simpa using h10
    have hres := oriented_of_k_zero_ge_four_fwd h.neg hori_neg k hn hv0 h_neg h0l' h10'
    right; intro a
    simpa only [h.diagram_neg_matrixMutation k, ExchangeDiagram.neg_edge] using hres a

/-- Any chordless cycle in the mutated diagram that passes through the mutated vertex `k` is
coherently oriented. -/
theorem isChordlessCycle_oriented_matrixMutation_of_mem_range (h : B.IsSkewSymmetrizer s)
    (hA : B.IsQuasiCartanCompanion s A)
    (hpd : (Matrix.of fun i j ↦ (s i : ℚ) * (A i j : ℚ)).PosDef)
    (hori : h.diagram.AllChordlessCyclesOriented) (k : K)
    {m : ℕ} [NeZero m] {v : Fin m → K} (hk : k ∈ Set.range v)
    (hv : (h.matrixMutation k).diagram.IsChordlessCycle v) :
    (∀ a : Fin m, (h.matrixMutation k).diagram.edge (v a) (v (a + 1))) ∨
      (∀ a : Fin m, (h.matrixMutation k).diagram.edge (v (a + 1)) (v a)) := by
  obtain ⟨a₀, ha₀⟩ := hk
  have hv0 : (v ∘ Equiv.addLeft a₀) 0 = k := by simpa using ha₀
  have hrot := hv.rotate a₀
  suffices hres :
      (∀ a : Fin m, (h.matrixMutation k).diagram.edge ((v ∘ Equiv.addLeft a₀) a)
        ((v ∘ Equiv.addLeft a₀) (a + 1))) ∨
      (∀ a : Fin m, (h.matrixMutation k).diagram.edge ((v ∘ Equiv.addLeft a₀) (a + 1))
        ((v ∘ Equiv.addLeft a₀) a)) by
    rcases hres with hfwd | hbwd
    · left; intro a
      have h1 := hfwd (a - a₀)
      simp only [Function.comp_apply, Equiv.coe_addLeft] at h1
      rw [add_sub_cancel, ← add_assoc, add_sub_cancel] at h1
      exact h1
    · right; intro a
      have h1 := hbwd (a - a₀)
      simp only [Function.comp_apply, Equiv.coe_addLeft] at h1
      rw [← add_assoc, add_sub_cancel] at h1
      exact h1
  rcases Nat.eq_or_lt_of_le hv.three_le with rfl | hm3
  · exact oriented_of_k_zero_three h hA hpd hori k hv0 hrot
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    exact oriented_of_k_zero_ge_four h hori k (by omega) hv0 hrot

end CyclesThroughVertex

end Matrix.IsSkewSymmetrizer
