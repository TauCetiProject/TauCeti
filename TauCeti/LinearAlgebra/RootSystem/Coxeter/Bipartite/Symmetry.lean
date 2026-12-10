/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Bipartite.Walk
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.ActsBy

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
open Bool (altBool altBool_altBool altBool_not altBool_succ neg_one_pow_mul_altBool_sign_mul_sign)
open CoxeterSystem (alternatingWord length_alternatingWord map_alternatingWord)

section MatrixSymmetry

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced]

private lemma diag_mul_weylGroupToMatrix_colorClassProd (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) {S : Type*} [CommRing S]
    [DecidableEq ι] {d : b.support → S}
    (hd : ∀ p q : b.support, d p * (P.pairingIn ℤ q p : S) = d q * (P.pairingIn ℤ p q : S)) :
    Matrix.diagonal d * b.weylGroupToMatrix S ((weylCoxeterSystem P b).colorClassProd c x) =
      -(Matrix.diagonal (fun p : b.support ↦ if c p = true then (1 : S) else -1) *
        Matrix.transpose (b.weylGroupToMatrix S ((weylCoxeterSystem P b).colorClassProd c (!x))) *
        Matrix.diagonal (fun p : b.support ↦ if c p = true then (1 : S) else -1) *
        Matrix.diagonal d) := by
  classical
  ext p q
  simp only [Matrix.neg_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [weylGroupToMatrix_apply]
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

private lemma diag_mul_weylGroupToMatrix_prod [DecidableEq ι] (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {S : Type*} [CommRing S]
    {d : b.support → S}
    (hd : ∀ p q : b.support, d p * (P.pairingIn ℤ q p : S) = d q * (P.pairingIn ℤ p q : S))
    (l : List Bool) :
    Matrix.diagonal d *
        b.weylGroupToMatrix S (l.map ((weylCoxeterSystem P b).colorClassProd c)).prod =
      (-1 : S) ^ l.length •
        (Matrix.diagonal (fun p : b.support ↦ if c p = true then (1 : S) else -1) *
          Matrix.transpose (b.weylGroupToMatrix S
            ((l.reverse.map Bool.not).map ((weylCoxeterSystem P b).colorClassProd c)).prod) *
          Matrix.diagonal (fun p : b.support ↦ if c p = true then (1 : S) else -1) *
          Matrix.diagonal d) := by
  let k : b.support → S := fun p ↦ if c p = true then 1 else -1
  let D := Matrix.diagonal d
  let K := Matrix.diagonal k
  let f := (weylCoxeterSystem P b).colorClassProd c
  let W := b.weylGroupToMatrix S
  have hKK : K * K = 1 := by
    ext p q; by_cases hpq : p = q
    · subst hpq; cases hcp : c p <;> simp [K, k, hcp]
    · simp [K, hpq]
  induction l with
  | nil =>
    ext p q; by_cases hpq : p = q
    · subst hpq; cases hcp : c p <;> simp [hcp]
    · simp [hpq]
  | cons x l ih =>
    have hstep := diag_mul_weylGroupToMatrix_colorClassProd b c x hd
    calc
      D * W (((x :: l).map f).prod) = (D * W (f x)) * W ((l.map f).prod) := by
        rw [List.map_cons, List.prod_cons, map_mul, Matrix.mul_assoc]
      _ = -(K * Matrix.transpose (W (f (!x))) * K * (D * W ((l.map f).prod))) := by
          rw [hstep, neg_mul]; dsimp only [D, K, k, f, W]; simp only [Matrix.mul_assoc]
      _ = -((-1 : S) ^ l.length • (K * Matrix.transpose (W (f (!x))) *
            ((K * K) * Matrix.transpose (W (((l.reverse.map Bool.not).map f).prod)) *
              K * D))) := by
          rw [ih, Matrix.mul_smul]
          congr 2; dsimp only [D, K, k, f, W]; simp only [Matrix.mul_assoc]
      _ = (-1 : S) ^ (x :: l).length •
          (K * Matrix.transpose (W ((((x :: l).reverse.map Bool.not).map f).prod)) *
            K * D) := by
          rw [hKK, Matrix.one_mul, List.length_cons, pow_succ', mul_smul, neg_one_smul,
            List.reverse_cons, List.map_append, List.map_append, List.prod_append,
            List.map_singleton, List.map_singleton, List.prod_singleton, map_mul,
            Matrix.transpose_mul]
          congr 2; dsimp only [D, K, k, f, W]; simp only [Matrix.mul_assoc]

private lemma rootCoefficients_weylWalk_weighted_symm_of_color_eq (b : P.Base)
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {S : Type*} [CommRing S]
    (d : b.support → S)
    (hd : ∀ p q : b.support, d p * (P.pairingIn ℤ q p : S) = d q * (P.pairingIn ℤ p q : S))
    (p q : b.support) {n : ℕ} (hcol : c p = altBool (c q) (n - 1)) :
    d p * (b.rootCoefficients (P.weylGroupToPerm (weylWalk b c (c q) n) (q : ι)) p : S) =
      d q * (b.rootCoefficients (P.weylGroupToPerm (weylWalk b c (c p) n) (p : ι)) q : S) := by
  classical
  have hrev : (alternatingWord (c q) (!(c q)) (n - 1)).reverse.map Bool.not =
      alternatingWord (c p) (!(c p)) (n - 1) := by
    cases hlen : n - 1 with
    | zero => simp [alternatingWord]
    | succ m =>
      have h := reverse_alternatingWord_altBool (!(c q)) (m + 1)
      rw [Bool.not_not] at h
      rw [h, map_alternatingWord, Nat.add_sub_cancel, altBool_not, Bool.not_not, hcol, hlen,
        altBool_succ, Bool.not_not]
  have hprod (x : Bool) :
      ((alternatingWord x (!x) (n - 1)).map ((weylCoxeterSystem P b).colorClassProd c)).prod =
        weylWalk b c x n :=
    (weylWalk_eq_prod b c x n).symm
  have hmat := congrFun (congrFun
    (diag_mul_weylGroupToMatrix_prod b c hd (alternatingWord (c q) (!(c q)) (n - 1))) p) q
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul, hrev, hprod, length_alternatingWord, weylGroupToMatrix_apply] at hmat
  have hsign : (-1 : S) ^ (n - 1) * (if c p = true then 1 else -1) *
      (if c q = true then 1 else -1) = 1 := by
    rw [hcol]; exact neg_one_pow_mul_altBool_sign_mul_sign (c q) (n - 1)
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
        (n := n + 1) (by simpa using hcol)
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
            (n := m + 1) (by simpa using hp))

end MatrixSymmetry

end RootPairing.Base
