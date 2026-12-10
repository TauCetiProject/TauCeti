/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.RootSystem.Bipartite.Orbit
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Matrix symmetry of bipartite Weyl walks

This file establishes the weighted symmetry identity for the simple-root coefficients of a simple
root transported along an alternating bipartite walk in the Weyl group
(`RootPairing.Base.rootCoefficients_weylWalk_weighted_symm`), via the matrix conjugation identity
between `diag(d) * W(c, x)` and `-(K * W(c, !x)ᵀ * K * diag(d))`.

## Main results

* `RootPairing.Base.rootCoefficients_weylWalk_weighted_symm`: weighted symmetry of the
  simple-root coefficients along alternating bipartite walks in `P.weylGroup`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §3.
-/

public noncomputable section

namespace RootPairing.Base

open Matrix TauCeti

section MatrixSymmetry

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced]

private noncomputable def weylMat (b : P.Base) (S : Type*) [CommRing S] (w : P.weylGroup) :
    Matrix b.support b.support S :=
  fun p q ↦ (b.rootCoefficients (P.weylGroupToPerm w q) p : S)

omit [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
private lemma weylMat_mul (b : P.Base) (S : Type*) [CommRing S] (w₁ w₂ : P.weylGroup) :
    weylMat b S (w₁ * w₂) = weylMat b S w₁ * weylMat b S w₂ := by
  classical
  ext p q
  have hwq : b.rootCoefficients (P.weylGroupToPerm (w₁ * w₂) q) =
      fun r : b.support ↦ ∑ k : b.support,
        b.rootCoefficients (P.weylGroupToPerm w₁ k) r *
          b.rootCoefficients (P.weylGroupToPerm w₂ q) k := by
    rw [b.rootCoefficients_eq_iff, ← P.weylGroup_apply_root, mul_smul, P.weylGroup_apply_root,
      ← b.sum_rootCoefficients_smul_root (P.weylGroupToPerm w₂ q)]
    have hsm : w₁ • (∑ k : b.support,
          b.rootCoefficients (P.weylGroupToPerm w₂ q) k • P.root (k : ι)) =
        ∑ k : b.support, b.rootCoefficients (P.weylGroupToPerm w₂ q) k •
          (∑ r : b.support, b.rootCoefficients (P.weylGroupToPerm w₁ k) r • P.root (r : ι)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_comm, P.weylGroup_apply_root, b.sum_rootCoefficients_smul_root]
    rw [hsm]
    simp_rw [Finset.smul_sum, smul_smul, mul_comm (b.rootCoefficients (P.weylGroupToPerm w₂ q) _)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Finset.sum_smul]
  rw [weylMat, congrFun hwq p, Matrix.mul_apply]
  push_cast; rfl

private noncomputable def walkProd (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) : List Bool → P.weylGroup
  | [] => 1
  | x :: l => (weylCoxeterSystem P b).colorClassProd c x * walkProd b c l

@[simp]
private lemma walkProd_append (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (l₁ l₂ : List Bool) :
    walkProd b c (l₁ ++ l₂) = walkProd b c l₁ * walkProd b c l₂ := by
  induction l₁ with
  | nil => simp [walkProd]
  | cons x l₁ ih => simp [walkProd, ih, mul_assoc]

private def walkList (x : Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => altBool x (n + 1) :: walkList x n

@[simp]
private lemma walkList_length (x : Bool) (n : ℕ) : (walkList x n).length = n := by
  induction n <;> simp [walkList, *]

private lemma walkProd_walkList (b : P.Base) (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (x : Bool) (n : ℕ) : walkProd b c (walkList x n) = weylWalk b c x (n + 1) := by
  induction n with
  | zero => simp [walkList, walkProd]
  | succ n ih => rw [walkList, walkProd, ih, weylWalk_succ_succ]

private lemma walkList_add_one_right (x : Bool) (n : ℕ) :
    walkList x (n + 1) = walkList (!x) n ++ [!x] := by
  induction n with
  | zero => simp [walkList]
  | succ n ih =>
    rw [walkList, ih, altBool_succ_eq_altBool_not, ← List.cons_append, walkList]

private lemma reverse_map_not_walkList (x : Bool) (n : ℕ) :
    (walkList x n).reverse.map Bool.not = walkList (altBool x n) n := by
  induction n with
  | zero => simp [walkList]
  | succ n ih =>
    rw [walkList, List.reverse_cons, List.map_append, List.map_singleton, ih,
      walkList_add_one_right, altBool_succ, Bool.not_not]

private lemma boolSign_mul_altBool {S : Type*} [CommRing S] (x : Bool) (n : ℕ) :
    (-1 : S) ^ n * (if altBool x n = true then (1 : S) else -1) *
      (if x = true then (1 : S) else -1) = 1 := by
  induction n with
  | zero => cases x <;> simp
  | succ n ih =>
    rw [pow_succ', altBool_succ]
    have hnot : (if (!altBool x n) = true then (1 : S) else -1) =
        -(if altBool x n = true then (1 : S) else -1) := by cases altBool x n <;> simp
    rw [hnot]
    calc
      ((-1 : S) * (-1) ^ n) * (-(if altBool x n = true then (1 : S) else -1)) *
          (if x = true then (1 : S) else -1)
          = (-1 : S) ^ n * (if altBool x n = true then (1 : S) else -1) *
              (if x = true then (1 : S) else -1) := by ring
      _ = 1 := ih

private lemma diag_mul_weylMat_colorClassProd (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) {S : Type*} [CommRing S]
    [DecidableEq b.support] {d : b.support → S}
    (hd : ∀ p q : b.support, d p * (P.pairingIn ℤ q p : S) = d q * (P.pairingIn ℤ p q : S)) :
    Matrix.diagonal d * weylMat b S ((weylCoxeterSystem P b).colorClassProd c x) =
      -(Matrix.diagonal (fun p : b.support ↦ if c p = true then (1 : S) else -1) *
        Matrix.transpose (weylMat b S ((weylCoxeterSystem P b).colorClassProd c (!x))) *
        Matrix.diagonal (fun p : b.support ↦ if c p = true then (1 : S) else -1) *
        Matrix.diagonal d) := by
  classical
  ext p q
  simp only [Matrix.neg_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
  dsimp only [weylMat]
  simp_rw [rootCoefficients_colorClassProd_apply]
  by_cases hpq : p = q
  · subst hpq; cases hcp : c p <;> cases x <;> simp
  · have hqp : q ≠ p := Ne.symm hpq
    cases hcp : c p <;> cases hcq : c q <;> cases x
    · have h0 : P.pairingIn ℤ q p = 0 := pairingIn_eq_zero_of_color_eq P b c hqp (by rw [hcq, hcp])
      simp [hpq, hqp, h0]
    · have h0 : P.pairingIn ℤ p q = 0 := pairingIn_eq_zero_of_color_eq P b c hpq (by rw [hcp, hcq])
      simp [hpq, hqp, h0]
    · simp [hpq, hqp, hd p q, mul_comm]
    · simp [hpq, hqp]
    · simp [hpq, hqp]
    · simp [hpq, hqp, hd p q, mul_comm]
    · have h0 : P.pairingIn ℤ p q = 0 := pairingIn_eq_zero_of_color_eq P b c hpq (by rw [hcp, hcq])
      simp [hpq, hqp, h0]
    · have h0 : P.pairingIn ℤ q p = 0 := pairingIn_eq_zero_of_color_eq P b c hqp (by rw [hcq, hcp])
      simp [hpq, hqp, h0]

private lemma diag_mul_weylMat_walkProd [DecidableEq ι] (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {S : Type*} [CommRing S]
    {d : b.support → S}
    (hd : ∀ p q : b.support, d p * (P.pairingIn ℤ q p : S) = d q * (P.pairingIn ℤ p q : S))
    (l : List Bool) :
    Matrix.diagonal d * weylMat b S (walkProd b c l) = (-1 : S) ^ l.length •
      (Matrix.diagonal (fun p : b.support ↦ if c p = true then (1 : S) else -1) *
        Matrix.transpose (weylMat b S (walkProd b c (l.reverse.map Bool.not))) *
        Matrix.diagonal (fun p : b.support ↦ if c p = true then (1 : S) else -1) *
        Matrix.diagonal d) := by
  let k : b.support → S := fun p ↦ if c p = true then 1 else -1
  let D := Matrix.diagonal d
  let K := Matrix.diagonal k
  have hKK : K * K = 1 := by
    ext p q; by_cases hpq : p = q
    · subst hpq; cases hcp : c p <;> simp [K, k, hcp]
    · simp [K, hpq]
  have hone : weylMat b S 1 = 1 := by
    ext p q
    rw [weylMat, map_one, Equiv.Perm.one_apply, b.rootCoefficients_coe, Pi.single_apply,
      Matrix.one_apply, eq_comm]
    split_ifs <;> simp
  induction l with
  | nil =>
    ext p q; by_cases hpq : p = q
    · subst hpq; cases hcp : c p <;> simp [walkProd, hone, hcp]
    · simp [walkProd, hone, hpq]
  | cons x l ih =>
    have hstep := diag_mul_weylMat_colorClassProd b c x hd
    calc
      D * weylMat b S (walkProd b c (x :: l))
          = (D * weylMat b S ((weylCoxeterSystem P b).colorClassProd c x)) *
              weylMat b S (walkProd b c l) := by rw [walkProd, weylMat_mul, Matrix.mul_assoc]
      _ = -(K * Matrix.transpose (weylMat b S ((weylCoxeterSystem P b).colorClassProd c (!x))) *
            K * (D * weylMat b S (walkProd b c l))) := by
          rw [hstep, neg_mul]; dsimp only [D, K, k]; simp only [Matrix.mul_assoc]
      _ = -((-1 : S) ^ l.length • (K *
            Matrix.transpose (weylMat b S ((weylCoxeterSystem P b).colorClassProd c (!x))) *
            ((K * K) * Matrix.transpose (weylMat b S (walkProd b c (l.reverse.map Bool.not))) *
              K * D))) := by
          rw [ih, Matrix.mul_smul]
          congr 2; dsimp only [D, K, k]; simp only [Matrix.mul_assoc]
      _ = (-1 : S) ^ (x :: l).length • (K *
            Matrix.transpose (weylMat b S (walkProd b c ((x :: l).reverse.map Bool.not))) *
            K * D) := by
          rw [hKK, Matrix.one_mul, List.length_cons, pow_succ', mul_smul, neg_one_smul,
            List.reverse_cons, List.map_append, List.map_singleton, walkProd_append, walkProd,
            walkProd, mul_one, weylMat_mul, Matrix.transpose_mul]
          congr 2; dsimp only [D, K, k]; simp only [Matrix.mul_assoc]

private lemma rootCoefficients_weylWalk_weighted_symm_of_color_eq (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {S : Type*} [CommRing S]
    (d : b.support → S)
    (hd : ∀ p q : b.support, d p * (P.pairingIn ℤ q p : S) = d q * (P.pairingIn ℤ p q : S))
    (p q : b.support) {n : ℕ} (hn1 : 1 ≤ n) (hcol : c p = altBool (c q) (n - 1)) :
    d p * (b.rootCoefficients (P.weylGroupToPerm (weylWalk b c (c q) n) (q : ι)) p : S) =
      d q * (b.rootCoefficients (P.weylGroupToPerm (weylWalk b c (c p) n) (p : ι)) q : S) := by
  classical
  have hmat := congrFun (congrFun (diag_mul_weylMat_walkProd b c hd (walkList (c q) (n - 1))) p) q
  have hn : n - 1 + 1 = n := by omega
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul, reverse_map_not_walkList, ← hcol, walkProd_walkList, walkList_length,
    hn, weylMat] at hmat
  have hsign : (-1 : S) ^ (n - 1) * (if c p = true then 1 else -1) *
      (if c q = true then 1 else -1) = 1 := by
    rw [hcol]; exact boolSign_mul_altBool (c q) (n - 1)
  calc
    d p * (b.rootCoefficients (P.weylGroupToPerm (weylWalk b c (c q) n) (q : ι)) p : S)
        = ((-1 : S) ^ (n - 1) * (if c p = true then 1 else -1) *
            (if c q = true then 1 else -1)) * (d q *
              (b.rootCoefficients (P.weylGroupToPerm (weylWalk b c (c p) n) (p : ι)) q : S)) := by
          rw [hmat]; ring
    _ = d q * (b.rootCoefficients (P.weylGroupToPerm (weylWalk b c (c p) n) (p : ι)) q : S) := by
          rw [hsign, one_mul]

/-- Weighted symmetry of simple-root coefficients along alternating bipartite Weyl walks,
for any length and either choice of endpoint colours. -/
theorem rootCoefficients_weylWalk_weighted_symm (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {S : Type*} [CommRing S]
    (d : b.support → S)
    (hd : ∀ p q : b.support, d p * (P.pairingIn ℤ q p : S) = d q * (P.pairingIn ℤ p q : S))
    (p q : b.support) (n : ℕ) :
    d p * (b.rootCoefficients (P.weylGroupToPerm (weylWalk b c (c q) n) (q : ι)) p : S) =
      d q * (b.rootCoefficients (P.weylGroupToPerm (weylWalk b c (c p) n) (p : ι)) q : S) := by
  classical
  have hid : d p * (b.rootCoefficients (q : ι) p : S) =
      d q * (b.rootCoefficients (p : ι) q : S) := by
    by_cases hpq : p = q
    · subst q; rfl
    · simp [b.rootCoefficients_coe, hpq, Ne.symm hpq]
  cases n with
  | zero => simpa using hid
  | succ n =>
    by_cases hcol : c p = altBool (c q) n
    · exact rootCoefficients_weylWalk_weighted_symm_of_color_eq b c d hd p q
        (Nat.succ_pos n) (by simpa using hcol)
    · cases n with
      | zero => simpa using hid
      | succ m =>
        -- With mismatched colours the last reflection changes neither displayed coefficient.
        have hp : c p = altBool (c q) m := by
          rw [altBool_succ] at hcol
          exact (Bool.eq_not_iff.mpr hcol).trans (Bool.not_not _)
        have hq : c q = altBool (c p) m := by rw [hp, altBool_altBool]
        have hq' : c q ≠ altBool (c p) (m + 1) := by rw [altBool_succ, ← hq]; simp
        simpa only [weylWalk_succ_succ, map_mul, Equiv.Perm.mul_apply,
          b.rootCoefficients_colorClassProd_of_ne c _ hcol,
          b.rootCoefficients_colorClassProd_of_ne c _ hq'] using
          (rootCoefficients_weylWalk_weighted_symm_of_color_eq b c d hd p q
            (Nat.succ_pos m) (by simpa using hp))

end MatrixSymmetry

end RootPairing.Base
