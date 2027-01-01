/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Cometric

import Mathlib.Algebra.Polynomial.Eval.SMul
import TauCeti.Algebra.Polynomial.MultiplicationRecurrence
import TauCeti.Algebra.Polynomial.Sequence
import TauCeti.Data.Fin.Basic

/-!
# `Q`-polynomial association schemes

A scheme with an ordered family `E_0, …, E_d` of primitive idempotents is *`Q`-polynomial* for
that order when there are reals `z_i` and real polynomials `q_k` with `deg q_k = k` and
`Q_ik = q_k(z_i)` for all classes `i` and all `k`, where `Q` is the second eigenmatrix
(`TauCeti.dualEigenmatrix`). This is the dual of the `P`-polynomial property of
`TauCeti/Combinatorics/AssociationScheme/Metric.lean`, and it is equivalent to the scheme being
cometric (`TauCeti.IsCometric`) for the same order: the Krein parameters `q^k_1j` vanish for
`k > j + 1` and are nonzero for `k = j + 1` (Brouwer–Cohen–Neumaier, Proposition 2.7.1).

## Main definitions

* `TauCeti.IsQPolynomial rel E`: the scheme is `Q`-polynomial for the order of the family `E`.

## Main results

* `TauCeti.isQPolynomial_iff`: unfolds the definition.
* `TauCeti.IsAssocScheme.exists_qPolynomial_of_isCometric`: for a cometric scheme, polynomials
  `q_k` as above exist with `z_i = Q_i1`.
* `TauCeti.IsAssocScheme.isCometric_iff_isQPolynomial`: a scheme is cometric for the order of its
  primitive idempotents exactly when it is `Q`-polynomial for that order.

When `d = 0` the index `1` is `0`; both sides are then true.

## Implementation notes

The proof evaluates the entrywise identity `Q_l1 Q_lj = ∑_k q^k_1j Q_lk`
(`TauCeti.dualEigenmatrix_apply_mul_dualEigenmatrix_apply`). For a cometric scheme it expresses
`Q_(l,j+1)` through `Q_l1 Q_lj` and the `Q_lk` with `k ≤ j`, which builds the `q_k` by induction
with `z_l = Q_l1`. Conversely, the functional `p ↦ ∑_l P_kl p(z_l)`, with `P` the first
eigenmatrix, takes the value `|X| δ_km` at `q_m` since `P Q = |X| I`, so it vanishes on the
polynomials of degree less than `k`. When `d ≥ 1`, the product `q_1 q_j` has degree `j + 1`.
The Krein identity gives the value `|X| q^k_1j` on this product, yielding both cometric conditions.

## References

* A. E. Brouwer, A. M. Cohen and A. Neumaier, *Distance-Regular Graphs*, Springer, 1989,
  Proposition 2.7.1, pp. 58–59.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, Theorem 11.6.1, p. 173.
* C. D. Godsil, *Algebraic Combinatorics*, Chapman and Hall, 1993, §12.3, pp. 229–230. There a
  scheme is `Q`-polynomial when, for a suitable order, each `E_j` is a polynomial of degree `j` in
  `E_1` for the entrywise product.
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

/-- For a cometric scheme, the entries of column `1` of the dual eigenmatrix can be used
as the evaluation points of the `Q`-polynomial witnesses. -/
theorem exists_qPolynomial_of_isCometric (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (hC : IsCometric rel E) :
    ∃ q : Fin (d + 1) → ℝ[X], ∀ k, (q k).natDegree = k ∧
      ∀ i, dualEigenmatrix rel E i k = (q k).eval (dualEigenmatrix rel E i 1) := by
  let v := fun k i => dualEigenmatrix rel E i k
  have hzero : v 0 = 1 := funext (dualEigenmatrix_apply_zero_right h hE)
  have hmul (j) : v 1 * v j = ∑ k, kreinParam rel E 1 j k • v k := by
    funext i
    simp only [v, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      dualEigenmatrix_apply_mul_dualEigenmatrix_apply h hE]
  obtain ⟨hA, hB⟩ := isCometric_iff.1 hC
  obtain ⟨q, hq⟩ := exists_aeval_of_mul_recurrence hzero (fun j _ => hmul j) hA hB
  refine ⟨q, fun k => ⟨(hq k).1, fun i => ?_⟩⟩
  simpa only [aeval_fn_apply, coe_aeval_eq_eval] using congrFun (hq k).2.symm i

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
  have hzero (j k : Fin (d + 1)) (hle : (j : ℕ) + 1 ≤ k) :
      kreinParam rel E 1 j k = 0 ↔ (j : ℕ) + 1 < k := by
    have hd : 1 ≤ d := by have := k.isLt; omega
    let L : ℝ[X] →ₗ[ℝ] ℝ := ∑ l, eigenmatrix rel E k l • leval (z l)
    have hL (r : ℝ[X]) : L r = ∑ l, eigenmatrix rel E k l * r.eval (z l) := by
      simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, leval_apply]
    have hqL (i) : L (q i) = if k = i then (Fintype.card X : ℝ) else 0 := by
      rw [hL, sum_eigenmatrix_mul_eval h hE (fun m => (hq m).2)]
    have hp := (degree_eq_natDegree (mul_ne_zero (hqne 1) (hqne j))).trans
      (congrArg (fun n : ℕ => (n : WithBot ℕ)) (hdeg j hd))
    have hz := L.apply_eq_zero_iff_degree_lt (k := k)
      (fun i _ => by rw [degree_eq_natDegree (hqne i), (hq i).1])
      (fun i hi => by rw [hqL, ite_eq_right hi.ne'])
      (by rw [hqL, ite_eq_left rfl]; exact hcard)
      (hp.le.trans (WithBot.coe_le_coe.mpr hle))
    rwa [hL, hkrein, mul_eq_zero, or_iff_right hcard, hp, Nat.cast_lt] at hz
  exact isCometric_iff.2 ⟨fun j k hjk => (hzero j k hjk.le).2 hjk,
    fun j k hjk => mt (hzero j k hjk.ge).1 (not_lt_of_ge hjk.le)⟩

/-- **Cometric is `Q`-polynomial** (Brouwer–Cohen–Neumaier, Proposition 2.7.1). For a scheme with
its primitive idempotents in a given order, the Krein parameters `q^k_1j` vanish for `k > j + 1`
and are nonzero for `k = j + 1 ≤ d` exactly when there are reals `z_i` and real polynomials `q_k`
with `deg q_k = k` and `Q_ik = q_k(z_i)` for all `i` and `k`. -/
theorem isCometric_iff_isQPolynomial (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E) :
    IsCometric rel E ↔ IsQPolynomial rel E := by
  refine ⟨fun hC => ?_, h.isCometric_of_isQPolynomial hE⟩
  exact ⟨fun i => dualEigenmatrix rel E i 1, h.exists_qPolynomial_of_isCometric hE hC⟩

end IsAssocScheme

end TauCeti
