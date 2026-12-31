/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Combinatorics.AssociationScheme.ClassGraph
public import TauCeti.Combinatorics.SimpleGraph.Metric

import TauCeti.Algebra.Polynomial.MultiplicationRecurrence
import TauCeti.Algebra.Polynomial.Sequence
import TauCeti.Data.Fin.Basic

/-!
# Metric and `P`-polynomial association schemes

A symmetric association scheme `rel` with `d` classes is *metric* (for its class `1`) when the
class of every pair is the graph distance in the class graph of class `1`,
`TauCeti.classGraph rel {1}`, which joins two distinct points in class `1`. It is
*`P`-polynomial* when there are real polynomials `f_k` with `deg f_k = k` and `f_k(A_1) = A_k` for
every class `k`. The two notions agree (Brouwer–Haemers, Theorem 11.6.1), and both are
characterized by the intersection numbers `p^k_1j`: they vanish for `k > j + 1` and are nonzero for
`k = j + 1`.

## Main results

* `TauCeti.IsAssocScheme.metric_iff_intersectionNumber`: a scheme is metric exactly when
  `p^k_1j = 0` for `k > j + 1` and `p^(j+1)_1j ≠ 0`.
* `TauCeti.IsAssocScheme.pPolynomial_iff_intersectionNumber`: a scheme is `P`-polynomial exactly
  when the same two conditions hold.
* `TauCeti.IsAssocScheme.metric_iff_pPolynomial`: a scheme is metric exactly when it is
  `P`-polynomial.

When `d = 0` the class index `1` is `0`, and all three statements have both sides true.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §11.6, Theorem 11.6.1.
* C. Godsil, *Association Schemes*, lecture notes, University of Waterloo, 2010, §2.3.
-/

public section

open Finset Polynomial SimpleGraph

namespace TauCeti

namespace IsAssocScheme

variable {X : Type*} [Fintype X] {d : ℕ} {rel : X → X → Fin (d + 1)}

/-! ### Metric schemes -/

/-- If `p^k_1j = 0` whenever `k > j + 1`, a walk of length `m` in the class graph of class `1`
joins only points of class at most `m`. -/
private theorem rel_le_length (h : IsAssocScheme rel)
    (hA : ∀ j k : Fin (d + 1), (j : ℕ) + 1 < k → intersectionNumber rel 1 j k = 0) {x y : X}
    (w : (classGraph rel {1}).Walk x y) : (rel x y : ℕ) ≤ w.length := by
  induction w with
  | nil => simp [h.rel_self]
  | @cons x z y hadj w ih =>
    rw [h.classGraph_adj, Set.mem_singleton_iff] at hadj
    have hne := mt (hA (rel z y) (rel x y)) (h.intersectionNumber_ne_zero_iff.2 ⟨z, hadj.2, rfl⟩)
    rw [Walk.length_cons]
    omega

/-- If `p^(j+1)_1j ≠ 0` for every `j`, every pair of class `n` is joined by a walk of length `n` in
the class graph of class `1`. -/
private theorem exists_walk_length_eq (h : IsAssocScheme rel)
    (hB : ∀ j k : Fin (d + 1), (k : ℕ) = j + 1 → intersectionNumber rel 1 j k ≠ 0) :
    ∀ (n : ℕ) (x y : X), (rel x y : ℕ) = n → ∃ w : (classGraph rel {1}).Walk x y, w.length = n
  | 0, x, y, hxy => by
    obtain rfl : x = y := (h.rel_eq_zero_iff x y).1 (Fin.ext hxy)
    exact ⟨.nil, rfl⟩
  | n + 1, x, y, hxy => by
    have h1 : ((1 : Fin (d + 1)) : ℕ) = 1 :=
      Fin.val_one_of_two_le (by have := (rel x y).isLt; omega)
    obtain ⟨z, hxz, hzy⟩ := h.intersectionNumber_ne_zero_iff.1
      (hB ⟨n, by have := (rel x y).isLt; omega⟩ (rel x y) hxy)
    have hadj : (classGraph rel {1}).Adj x z := by
      refine (h.classGraph_adj _ x z).2 ⟨fun hxz' => ?_, hxz⟩
      rw [hxz', h.rel_self] at hxz
      have h10 := congrArg Fin.val hxz
      rw [h1, Fin.val_zero] at h10
      omega
    obtain ⟨w, hw⟩ := exists_walk_length_eq h hB n z y (by rw [hzy])
    exact ⟨.cons hadj w, by rw [Walk.length_cons, hw]⟩

/-- **Metric schemes.** A scheme is metric, that is, the class of every pair is its distance in
the class graph of class `1`, exactly when the intersection numbers `p^k_1j` vanish for
`k > j + 1` and are nonzero for `k = j + 1`. -/
theorem metric_iff_intersectionNumber (h : IsAssocScheme rel) :
    (∀ x y, (classGraph rel {1}).dist x y = rel x y) ↔
      (∀ j k : Fin (d + 1), (j : ℕ) + 1 < k → intersectionNumber rel 1 j k = 0) ∧
        ∀ j k : Fin (d + 1), (k : ℕ) = j + 1 → intersectionNumber rel 1 j k ≠ 0 := by
  constructor
  · intro hm
    refine ⟨fun j k hjk => ?_, fun j k hjk => ?_⟩
    · -- The triangle inequality through a point `z` with `rel x z = 1` and `rel z y = j`.
      obtain ⟨x, y, rfl⟩ := h.exists_rel_eq k
      by_contra hne
      obtain ⟨z, hxz, rfl⟩ := h.intersectionNumber_ne_zero_iff.1 hne
      have h1 : ((1 : Fin (d + 1)) : ℕ) = 1 :=
        Fin.val_one_of_two_le (by have := (rel x y).isLt; omega)
      have hadj : (classGraph rel {1}).Adj x z := by
        rw [← dist_eq_one_iff_adj, hm, hxz, h1]
      have htri := hadj.reachable.dist_triangle_left y
      rw [hm, hm, hm, hxz, h1] at htri
      omega
    · -- A neighbour `z` of `x` one step closer to `y` has `rel z y = j`.
      obtain ⟨x, y, rfl⟩ := h.exists_rel_eq k
      obtain ⟨z, hadj, hzy⟩ := exists_adj_dist_eq (G := classGraph rel {1}) (i := j)
        (by rw [hm]; exact hjk)
      rw [h.classGraph_adj, Set.mem_singleton_iff] at hadj
      rw [hm] at hzy
      exact h.intersectionNumber_ne_zero_iff.2 ⟨z, hadj.2, Fin.ext hzy⟩
  · rintro ⟨hA, hB⟩ x y
    obtain ⟨w, hw⟩ := h.exists_walk_length_eq hB _ x y rfl
    obtain ⟨w', hw'⟩ := w.reachable.exists_walk_length_eq_dist
    have := dist_le w
    have := h.rel_le_length hA w'
    omega

/-! ### `P`-polynomial schemes -/

variable [DecidableEq X]

/-- A `P`-polynomial scheme satisfies the conditions on `p^k_1j` of
`TauCeti.IsAssocScheme.metric_iff_intersectionNumber`. -/
private theorem intersectionNumber_of_pPolynomial (h : IsAssocScheme rel)
    {f : Fin (d + 1) → ℝ[X]}
    (hf : ∀ k, (f k).natDegree = k ∧ aeval (adjMat rel 1) (f k) = adjMat rel k) :
    (∀ j k : Fin (d + 1), (j : ℕ) + 1 < k → intersectionNumber rel 1 j k = 0) ∧
      ∀ j k : Fin (d + 1), (k : ℕ) = j + 1 → intersectionNumber rel 1 j k ≠ 0 := by
  -- `A_1 A_j` is the polynomial `X f_j`, of degree `j + 1`, in `A_1`.
  have hmul : ∀ j : Fin (d + 1),
      aeval (adjMat rel 1) (Polynomial.X * f j) = adjMat rel 1 * adjMat rel j := fun j => by
    rw [map_mul, aeval_X, (hf j).2]
  have hfj : ∀ j : Fin (d + 1), f j ≠ 0 := fun j h0 =>
    h.adjMat_ne_zero j (by rw [← (hf j).2, h0, map_zero])
  have hdeg : ∀ j : Fin (d + 1), (Polynomial.X * f j).natDegree = (j : ℕ) + 1 := fun j => by
    rw [natDegree_X_mul (hfj j), (hf j).1]
  have hzero (j k : Fin (d + 1)) (hle : (j : ℕ) + 1 ≤ k) :
      intersectionNumber rel 1 j k = 0 ↔ (j : ℕ) + 1 < k := by
    obtain ⟨x, y, rfl⟩ := h.exists_rel_eq k
    let L := Matrix.entryLinearMap ℝ ℝ x y ∘ₗ (aeval (adjMat rel 1)).toLinearMap
    have hL (i) : L (f i) = if rel x y = i then 1 else 0 := by
      simp only [L, LinearMap.comp_apply, Matrix.entryLinearMap_apply, AlgHom.toLinearMap_apply,
        (hf i).2, adjMat_apply]
    have hp := (degree_eq_natDegree (mul_ne_zero X_ne_zero (hfj j))).trans
      (congrArg (fun n : ℕ => (n : WithBot ℕ)) (hdeg j))
    have hz := L.apply_eq_zero_iff_degree_lt (k := rel x y)
      (fun i _ => by rw [degree_eq_natDegree (hfj i), (hf i).1])
      (fun i hi => by rw [hL, ite_eq_right hi.ne'])
      (by rw [hL, ite_eq_left rfl]; exact one_ne_zero)
      (hp.le.trans (WithBot.coe_le_coe.mpr hle))
    simpa only [L, LinearMap.comp_apply, Matrix.entryLinearMap_apply, AlgHom.toLinearMap_apply,
      hmul, h.adjMat_mul_adjMat_apply, hp, Nat.cast_lt] using hz
  exact ⟨fun j k hjk => (hzero j k hjk.le).2 hjk,
    fun j k hjk => mt (hzero j k hjk.ge).1 (not_lt_of_ge hjk.le)⟩

/-- **`P`-polynomial schemes.** A scheme has polynomials `f_k` with `deg f_k = k` and
`f_k(A_1) = A_k` for every class `k` exactly when the intersection numbers `p^k_1j` vanish for
`k > j + 1` and are nonzero for `k = j + 1`. -/
theorem pPolynomial_iff_intersectionNumber (h : IsAssocScheme rel) :
    (∃ f : Fin (d + 1) → ℝ[X], ∀ k,
        (f k).natDegree = k ∧ aeval (adjMat rel 1) (f k) = adjMat rel k) ↔
      (∀ j k : Fin (d + 1), (j : ℕ) + 1 < k → intersectionNumber rel 1 j k = 0) ∧
        ∀ j k : Fin (d + 1), (k : ℕ) = j + 1 → intersectionNumber rel 1 j k ≠ 0 := by
  refine ⟨fun ⟨f, hf⟩ => h.intersectionNumber_of_pPolynomial hf, fun ⟨hA, hB⟩ => ?_⟩
  exact exists_aeval_of_mul_recurrence h.adjMat_zero (fun j _ => h.adjMat_mul_adjMat 1 j) hA hB

/-- **Metric and `P`-polynomial schemes** (Brouwer–Haemers, Theorem 11.6.1). The class of every
pair of a scheme is its distance in the class graph of class `1` exactly when there are real
polynomials `f_k` with `deg f_k = k` and `f_k(A_1) = A_k` for every class `k`. -/
theorem metric_iff_pPolynomial (h : IsAssocScheme rel) :
    (∀ x y, (classGraph rel {1}).dist x y = rel x y) ↔
      ∃ f : Fin (d + 1) → ℝ[X], ∀ k,
        (f k).natDegree = k ∧ aeval (adjMat rel 1) (f k) = adjMat rel k := by
  rw [h.metric_iff_intersectionNumber, h.pPolynomial_iff_intersectionNumber]

end IsAssocScheme

end TauCeti
