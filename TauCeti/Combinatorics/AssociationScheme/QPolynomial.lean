/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Combinatorics.AssociationScheme.Cometric

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.SMul
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Data.Fin.Basic

/-!
# `Q`-polynomial association schemes

A scheme with an ordered family `E_0, …, E_d` of primitive idempotents is *`Q`-polynomial* for
that order when there are reals `z_i` and real polynomials `q_k` with `deg q_k = k` and
`Q_ik = q_k(z_i)` for all classes `i` and all `k`, where `Q` is the second eigenmatrix
(`TauCeti.dualEigenmatrix`). This is the dual of the `P`-polynomial property of
`TauCeti/Combinatorics/AssociationScheme/Metric.lean`, and it is equivalent to the scheme being
cometric (`TauCeti.IsCometric`) for the same order: the Krein parameters `q^k_1j` vanish for
`k > j + 1` and are nonzero for `k = j + 1` (Brouwer–Cohen–Neumaier, Proposition 2.7.1; both
sources prove the metric half and leave the dual half to the reader).

## Main definitions

* `TauCeti.IsQPolynomial rel E`: the scheme is `Q`-polynomial for the order of the family `E`.

## Main results

* `TauCeti.isQPolynomial_iff`: unfolds the definition.
* `TauCeti.IsAssocScheme.isCometric_iff_isQPolynomial`: a scheme is cometric for the order of its
  primitive idempotents exactly when it is `Q`-polynomial for that order.

When `d = 0` the index `1` is `0`; both sides are then true.

## Implementation notes

The proof evaluates the entrywise identity `Q_l1 Q_lj = ∑_k q^k_1j Q_lk`
(`TauCeti.dualEigenmatrix_apply_mul_dualEigenmatrix_apply`). For a cometric scheme it expresses
`Q_(l,j+1)` through `Q_l1 Q_lj` and the `Q_lk` with `k ≤ j`, which builds the `q_k` by induction
with `z_l = Q_l1`. Conversely, the functional `p ↦ ∑_l P_kl p(z_l)`, with `P` the first
eigenmatrix, takes the value `|X| δ_km` at `q_m` since `P Q = |X| I`, so it vanishes on the
polynomials of degree less than `k`; applied to `q_1 q_j`, of degree `j + 1`, it gives
`|X| q^k_1j` by the Krein identity, which yields both cometric conditions.

## References

* A. E. Brouwer, A. M. Cohen and A. Neumaier, *Distance-Regular Graphs*, Springer, 1989,
  Proposition 2.7.1, pp. 58–59.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, Theorem 11.6.1, p. 173.
* C. Godsil, *Association Schemes*, lecture notes, University of Waterloo, 2010, §12.3.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {X : Type*} [Fintype X] {d : ℕ}

/-- A scheme is **`Q`-polynomial** for the given order of its primitive idempotents when there are
reals `z_i` and real polynomials `q_k` with `deg q_k = k` and `Q_ik = q_k(z_i)` for all `i` and
`k`, where `Q` is the second eigenmatrix. -/
def IsQPolynomial (rel : X → X → Fin (d + 1)) (E : Fin (d + 1) → Matrix X X ℝ) : Prop :=
  ∃ z : Fin (d + 1) → ℝ, ∃ q : Fin (d + 1) → ℝ[X], ∀ k, (q k).natDegree = k ∧
    ∀ i, dualEigenmatrix rel E i k = (q k).eval (z i)

/-- Unfolds `IsQPolynomial`. -/
theorem isQPolynomial_iff {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ} :
    IsQPolynomial rel E ↔ ∃ z : Fin (d + 1) → ℝ, ∃ q : Fin (d + 1) → ℝ[X], ∀ k,
      (q k).natDegree = k ∧ ∀ i, dualEigenmatrix rel E i k = (q k).eval (z i) :=
  Iff.rfl

namespace IsAssocScheme

variable [DecidableEq X] {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}

/-- If `q^k_1j = 0` for `k > j + 1`, then
`Q_l1 Q_lj = ∑_(k ≤ j) q^k_1j Q_lk + q^(j+1)_1j Q_(l,j+1)`. -/
private theorem dualEigenmatrix_one_mul_dualEigenmatrix (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E)
    (hA : ∀ j k : Fin (d + 1), (j : ℕ) + 1 < k → kreinParam rel E 1 j k = 0)
    (l j K : Fin (d + 1)) (hK : (K : ℕ) = j + 1) :
    dualEigenmatrix rel E l 1 * dualEigenmatrix rel E l j =
      ∑ k ∈ univ.filter (fun k : Fin (d + 1) => (k : ℕ) ≤ j),
          kreinParam rel E 1 j k * dualEigenmatrix rel E l k +
        kreinParam rel E 1 j K * dualEigenmatrix rel E l K := by
  rw [dualEigenmatrix_apply_mul_dualEigenmatrix_apply h hE,
    ← sum_filter_add_sum_filter_not univ (fun k : Fin (d + 1) => (k : ℕ) ≤ j)]
  congr 1
  refine sum_eq_single_of_mem K
    (by simp only [mem_filter, mem_univ, true_and, not_le]; omega) fun k hk hkK => ?_
  have hk' : j + 1 < (k : ℕ) := by
    simp only [mem_filter, mem_univ, true_and, not_le] at hk
    have : (k : ℕ) ≠ K := fun h' => hkK (Fin.ext h')
    omega
  rw [hA j k hk', zero_mul]

/-- A cometric scheme has, for every `n`, polynomials `q_l` with `deg q_l = l` and
`Q_il = q_l(Q_i1)` for the indices `l ≤ n`. -/
private theorem exists_qPolynomial_le (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (hC : IsCometric rel E) :
    ∀ n : ℕ, ∃ q : Fin (d + 1) → ℝ[X], ∀ l : Fin (d + 1), (l : ℕ) ≤ n →
      (q l).natDegree = l ∧ ∀ i, dualEigenmatrix rel E i l = (q l).eval (dualEigenmatrix rel E i 1)
  | 0 => by
    refine ⟨fun _ => 1, fun l hl => ?_⟩
    obtain rfl : l = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    exact ⟨natDegree_one, fun i => by rw [eval_one, dualEigenmatrix_apply_zero_right h hE]⟩
  | n + 1 => by
    obtain ⟨q, hq⟩ := exists_qPolynomial_le h hE hC n
    obtain ⟨hA, hB⟩ := isCometric_iff.1 hC
    by_cases hn : n + 1 ≤ d
    swap
    · exact ⟨q, fun l hl => hq l (by have := l.isLt; omega)⟩
    set J : Fin (d + 1) := ⟨n, by omega⟩
    set K : Fin (d + 1) := ⟨n + 1, by omega⟩
    set c := kreinParam rel E 1 J K
    have hc : c ≠ 0 := hB J K rfl
    -- `p(Q_i1) = c Q_iK`, where `p = X q_n - ∑_(l ≤ n) q^l_1n q_l` has degree `n + 1`.
    set p : ℝ[X] := Polynomial.X * q J - ∑ l ∈ univ.filter (fun l : Fin (d + 1) => (l : ℕ) ≤ J),
      kreinParam rel E 1 J l • q l
    have hqJ : q J ≠ 0 := fun h0 => hE.trace_ne_zero J (by
      rw [← dualEigenmatrix_apply_zero_left h, (hq J le_rfl).2 0, h0, eval_zero])
    have hqJdeg : (q J).natDegree = n := (hq J le_rfl).1
    have hp : p.natDegree = n + 1 := by
      have hsum : (∑ l ∈ univ.filter (fun l : Fin (d + 1) => (l : ℕ) ≤ J),
          kreinParam rel E 1 J l • q l).natDegree ≤ n :=
        natDegree_sum_le_of_forall_le _ _ fun l hl =>
          (natDegree_smul_le _ _).trans ((hq l (mem_filter.1 hl).2).1.le.trans (mem_filter.1 hl).2)
      rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_mul hqJ, hqJdeg]
      rw [natDegree_X_mul hqJ, hqJdeg]
      omega
    have heval : ∀ i, p.eval (dualEigenmatrix rel E i 1) = c * dualEigenmatrix rel E i K := by
      intro i
      have hs : ∑ l ∈ univ.filter (fun l : Fin (d + 1) => (l : ℕ) ≤ J),
          kreinParam rel E 1 J l * (q l).eval (dualEigenmatrix rel E i 1) =
            ∑ l ∈ univ.filter (fun l : Fin (d + 1) => (l : ℕ) ≤ J),
              kreinParam rel E 1 J l * dualEigenmatrix rel E i l :=
        sum_congr rfl fun l hl => by rw [(hq l (mem_filter.1 hl).2).2 i]
      simp only [p, eval_sub, eval_mul, eval_X, eval_finsetSum, eval_smul, smul_eq_mul]
      rw [hs, ← (hq J le_rfl).2 i, h.dualEigenmatrix_one_mul_dualEigenmatrix hE hA i J K rfl,
        add_sub_cancel_left]
    refine ⟨fun l => if (l : ℕ) ≤ n then q l else c⁻¹ • p, fun l hl => ?_⟩
    rcases Nat.lt_or_ge n l with hl' | hl'
    · obtain rfl : l = K := Fin.ext (by simp only [K]; omega)
      simp only [K, show ¬n + 1 ≤ n by omega, ↓reduceIte]
      refine ⟨by rw [natDegree_smul _ (inv_ne_zero hc), hp], fun i => ?_⟩
      rw [eval_smul, heval, smul_eq_mul, inv_mul_cancel_left₀ hc]
    · simp only [hl', ↓reduceIte]
      exact hq l hl'

/-- If `Q_lm = q_m(z_l)` for all `l`, `m`, then `∑_l P_kl q_m(z_l) = |X| δ_km`, by `P Q = |X| I`. -/
private theorem sum_eigenmatrix_mul_eval (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    {z : Fin (d + 1) → ℝ} {q : Fin (d + 1) → ℝ[X]}
    (hq : ∀ m i, dualEigenmatrix rel E i m = (q m).eval (z i)) (k m : Fin (d + 1)) :
    ∑ l, eigenmatrix rel E k l * (q m).eval (z l) =
      if k = m then (Fintype.card X : ℝ) else 0 := by
  have hPQ := congrFun (congrFun (eigenmatrix_mul_dualEigenmatrix_eq_card_smul_one h hE) k) m
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, hq m] at hPQ
  exact hPQ

/-- If `Q_lm = q_m(z_l)` with `deg q_m = m` for all `l`, `m`, the functional
`p ↦ ∑_l P_kl p(z_l)` vanishes on the polynomials of degree less than `k`. -/
private theorem sum_eigenmatrix_mul_eval_eq_zero (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) {z : Fin (d + 1) → ℝ} {q : Fin (d + 1) → ℝ[X]}
    (hq : ∀ m, (q m).natDegree = m ∧ ∀ i, dualEigenmatrix rel E i m = (q m).eval (z i)) :
    ∀ (n : ℕ) (p : ℝ[X]), p.natDegree ≤ n → ∀ k : Fin (d + 1), n < k →
      ∑ l, eigenmatrix rel E k l * p.eval (z l) = 0
  | 0, p, hp, k, hk => by
    -- `p` is a constant and `q_0(z_l) = Q_l0 = 1`
    have h0 := sum_eigenmatrix_mul_eval h hE (fun m => (hq m).2) k 0
    have hk0 : k ≠ 0 := fun hk0 => by simp [hk0] at hk
    simp only [hk0, ↓reduceIte] at h0
    rw [eq_C_of_natDegree_le_zero hp, ← mul_zero (p.coeff 0), ← h0, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [eval_C, ← (hq 0).2 l, dualEigenmatrix_apply_zero_right h hE, mul_one, mul_comm]
  | n + 1, p, hp, k, hk => by
    set N : Fin (d + 1) := ⟨n + 1, by have := k.isLt; omega⟩
    have hr := sum_eigenmatrix_mul_eval_eq_zero h hE hq n _
      (natDegree_sub_smul_le hp (hq N).1) k (by omega)
    have hkN : k ≠ N := fun h' => by rw [h'] at hk; simp [N] at hk
    simp only [eval_sub, eval_smul, smul_eq_mul, mul_sub, sum_sub_distrib,
      mul_left_comm (eigenmatrix rel E k _), ← mul_sum,
      sum_eigenmatrix_mul_eval h hE (fun m => (hq m).2) k N, hkN, ↓reduceIte, mul_zero,
      sub_zero] at hr
    exact hr

/-- A `Q`-polynomial scheme is cometric. -/
private theorem isCometric_of_isQPolynomial (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (hQ : IsQPolynomial rel E) : IsCometric rel E := by
  obtain ⟨z, q, hq⟩ := hQ
  have hcard := h.natCast_card_ne_zero
  have hqne : ∀ k, q k ≠ 0 := fun k h0 => hE.trace_ne_zero k (by
    rw [← dualEigenmatrix_apply_zero_left h, (hq k).2 0, h0, eval_zero])
  -- the functional `p ↦ ∑_l P_kl p(z_l)` takes the value `|X| q^k_1j` at `q_1 q_j`
  have hkrein : ∀ j k : Fin (d + 1), ∑ l, eigenmatrix rel E k l * (q 1 * q j).eval (z l) =
      Fintype.card X * kreinParam rel E 1 j k := fun j k => by
    simp only [eval_mul, ← (hq 1).2, ← (hq j).2]
    simp only [dualEigenmatrix_apply_mul_dualEigenmatrix_apply h hE, mul_sum]
    rw [sum_comm]
    simp_rw [mul_left_comm (eigenmatrix rel E k _) (kreinParam rel E 1 j _), ← mul_sum, (hq _).2,
      sum_eigenmatrix_mul_eval h hE (fun m => (hq m).2) k]
    rw [sum_eq_single_of_mem k (mem_univ k) fun m _ hmk => by simp [Ne.symm hmk]]
    simp only [↓reduceIte]
    exact mul_comm _ _
  -- `q_1 q_j` has degree `j + 1` once `d ≥ 1`
  have hdeg : ∀ j : Fin (d + 1), 1 ≤ d → (q 1 * q j).natDegree = j + 1 := fun j hd => by
    rw [natDegree_mul (hqne 1) (hqne j), (hq 1).1, (hq j).1, Fin.val_one_of_two_le (by omega),
      add_comm]
  refine isCometric_iff.2 ⟨fun j k hjk => ?_, fun j k hjk => ?_⟩
  · have hd : 1 ≤ d := by have := k.isLt; omega
    have h0 := sum_eigenmatrix_mul_eval_eq_zero h hE hq (j + 1) _ (hdeg j hd).le k hjk
    rw [hkrein] at h0
    exact (mul_eq_zero.1 h0).resolve_left hcard
  · -- subtract the multiple of `q_k` with the same leading coefficient
    have hd : 1 ≤ d := by have := k.isLt; omega
    have h0 := sum_eigenmatrix_mul_eval_eq_zero h hE hq j _
      (natDegree_sub_smul_le (hdeg j hd).le ((hq k).1.trans hjk)) k (by omega)
    simp only [eval_sub, eval_smul, smul_eq_mul, mul_sub, sum_sub_distrib,
      mul_left_comm (eigenmatrix rel E k _), ← mul_sum, hkrein,
      sum_eigenmatrix_mul_eval h hE (fun m => (hq m).2) k k, ↓reduceIte, sub_eq_zero] at h0
    intro hc
    rw [hc, mul_zero, eq_comm, mul_eq_zero, div_eq_zero_iff] at h0
    rcases h0 with (h0 | h0) | h0
    · rw [← hdeg j hd, coeff_natDegree] at h0
      exact leadingCoeff_ne_zero.2 (mul_ne_zero (hqne 1) (hqne j)) h0
    · exact leadingCoeff_ne_zero.2 (hqne k) h0
    · exact hcard h0

/-- **Cometric is `Q`-polynomial** (Brouwer–Cohen–Neumaier, Proposition 2.7.1). For a scheme with
its primitive idempotents in a given order, the Krein parameters `q^k_1j` vanish for `k > j + 1`
and are nonzero for `k = j + 1 ≤ d` exactly when there are reals `z_i` and real polynomials `q_k`
with `deg q_k = k` and `Q_ik = q_k(z_i)` for all `i` and `k`. -/
theorem isCometric_iff_isQPolynomial (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E) :
    IsCometric rel E ↔ IsQPolynomial rel E := by
  refine ⟨fun hC => ?_, h.isCometric_of_isQPolynomial hE⟩
  obtain ⟨q, hq⟩ := h.exists_qPolynomial_le hE hC d
  exact ⟨fun i => dualEigenmatrix rel E i 1, q, fun k => hq k (by have := k.isLt; omega)⟩

end IsAssocScheme

end TauCeti
