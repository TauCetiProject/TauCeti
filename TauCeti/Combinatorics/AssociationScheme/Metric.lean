/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Combinatorics.AssociationScheme.ClassGraph
public import TauCeti.Combinatorics.SimpleGraph.Metric

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas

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

/-- In a scheme with at least one class, the class index `1` is `1`. -/
private theorem val_one_of_ne_zero (hd : d ≠ 0) : ((1 : Fin (d + 1)) : ℕ) = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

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
    have hd : d ≠ 0 := by have := (rel x y).isLt; omega
    obtain ⟨z, hxz, hzy⟩ := h.intersectionNumber_ne_zero_iff.1
      (hB ⟨n, by have := (rel x y).isLt; omega⟩ (rel x y) hxy)
    have hadj : (classGraph rel {1}).Adj x z := by
      refine (h.classGraph_adj _ x z).2 ⟨fun hxz' => ?_, hxz⟩
      rw [hxz', h.rel_self] at hxz
      exact hd (by simpa [val_one_of_ne_zero hd] using congrArg Fin.val hxz.symm)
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
      have hd : d ≠ 0 := by have := (rel x y).isLt; omega
      have hadj : (classGraph rel {1}).Adj x z := by
        rw [← dist_eq_one_iff_adj, hm, hxz, val_one_of_ne_zero hd]
      have htri := hadj.reachable.dist_triangle_left y
      rw [hm, hm, hm, hxz, val_one_of_ne_zero hd] at htri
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

/-- Subtracting from a polynomial `q` of degree at most `n + 1` the multiple of a polynomial `f`
of degree `n + 1` with the same coefficient of `X ^ (n + 1)` leaves degree at most `n`. -/
private theorem natDegree_sub_smul_le {q f : ℝ[X]} {n : ℕ} (hq : q.natDegree ≤ n + 1)
    (hf : f.natDegree = n + 1) :
    (q - (q.coeff (n + 1) / f.leadingCoeff) • f).natDegree ≤ n := by
  have hf0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hf)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_sub, smul_eq_C_mul, coeff_C_mul]
  rcases (Nat.succ_le_of_lt hm).eq_or_lt with rfl | hm'
  · rw [leadingCoeff, hf, div_mul_cancel₀ _ (hf ▸ hf0), sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (p := q) (by omega),
      coeff_eq_zero_of_natDegree_lt (p := f) (by omega), mul_zero, sub_zero]

/-- If `p^k_1j = 0` for `k > j + 1`, then `A_1 A_j = ∑_(l ≤ j) p^l_1j A_l + p^(j+1)_1j A_(j+1)`. -/
private theorem adjMat_one_mul_adjMat (h : IsAssocScheme rel)
    (hA : ∀ j k : Fin (d + 1), (j : ℕ) + 1 < k → intersectionNumber rel 1 j k = 0)
    (j k : Fin (d + 1)) (hjk : (k : ℕ) = j + 1) :
    adjMat rel 1 * adjMat rel j =
      ∑ l ∈ univ.filter (fun l : Fin (d + 1) => (l : ℕ) ≤ j),
          intersectionNumber rel 1 j l • adjMat rel l +
        intersectionNumber rel 1 j k • adjMat rel k := by
  ext x y
  simp only [h.adjMat_mul_adjMat_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    adjMat_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_filter, mem_univ,
    true_and]
  rcases lt_trichotomy (rel x y : ℕ) (j + 1) with hlt | heq | hgt
  · have hk : rel x y ≠ k := fun hk => by rw [hk] at hlt; omega
    simp [hk, show (rel x y : ℕ) ≤ j by omega]
  · have hk : rel x y = k := Fin.ext (by omega)
    simp [hk, show ¬k ≤ j by rw [Fin.le_def]; omega]
  · have hk : rel x y ≠ k := fun hk => by rw [hk] at hgt; omega
    simp [hk, show ¬(rel x y : ℕ) ≤ j by omega, hA j _ hgt]

variable [DecidableEq X]

/-- If `f_k(A_1) = A_k` with `deg f_k = k` for every class `k`, a polynomial of degree at most `n`
in `A_1` vanishes on every pair of class larger than `n`. -/
private theorem aeval_apply_eq_zero (h : IsAssocScheme rel) {f : Fin (d + 1) → ℝ[X]}
    (hf : ∀ k, (f k).natDegree = k ∧ aeval (adjMat rel 1) (f k) = adjMat rel k) :
    ∀ (n : ℕ) (q : ℝ[X]), q.natDegree ≤ n → ∀ x y, n < (rel x y : ℕ) →
      aeval (adjMat rel 1) q x y = 0
  | 0, q, hq, x, y, hxy => by
    have hne : x ≠ y := fun hxy' => by simp [hxy', h.rel_self] at hxy
    rw [eq_C_of_natDegree_le_zero hq, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply_ne hne, smul_zero]
  | n + 1, q, hq, x, y, hxy => by
    have hn : n + 1 < d + 1 := by have := (rel x y).isLt; omega
    set K : Fin (d + 1) := ⟨n + 1, hn⟩
    have hr := aeval_apply_eq_zero h hf n _ (natDegree_sub_smul_le hq (hf K).1) x y (by omega)
    have hK : rel x y ≠ K := fun h' => by rw [h'] at hxy; simp [K] at hxy
    rw [map_sub, map_smul, (hf K).2, Matrix.sub_apply, Matrix.smul_apply, adjMat_apply] at hr
    simpa [hK] using hr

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
  refine ⟨fun j k hjk => ?_, fun j k hjk => ?_⟩
  · obtain ⟨x, y, rfl⟩ := h.exists_rel_eq k
    rw [← h.adjMat_mul_adjMat_apply, ← hmul]
    exact h.aeval_apply_eq_zero hf (j + 1) _ (hdeg j).le x y hjk
  · -- `X f_j - c f_(j+1)` has degree at most `j`, for `c` the ratio of leading coefficients.
    obtain ⟨x, y, rfl⟩ := h.exists_rel_eq k
    have hr := h.aeval_apply_eq_zero hf j _
      (natDegree_sub_smul_le (hdeg j).le ((hf (rel x y)).1.trans hjk)) x y (by omega)
    rw [map_sub, map_smul, hmul, (hf _).2, Matrix.sub_apply, Matrix.smul_apply] at hr
    simp only [adjMat_apply, ↓reduceIte, smul_eq_mul, mul_one, sub_eq_zero,
      h.adjMat_mul_adjMat_apply] at hr
    rw [hr, coeff_X_mul, ← (hf j).1, coeff_natDegree]
    exact div_ne_zero (leadingCoeff_ne_zero.2 (hfj j)) (leadingCoeff_ne_zero.2 (hfj _))

/-- If `p^k_1j = 0` for `k > j + 1` and `p^(j+1)_1j ≠ 0`, then for every `n` there are polynomials
`f_l` with `deg f_l = l` and `f_l(A_1) = A_l` for the classes `l ≤ n`. -/
private theorem exists_pPolynomial_le (h : IsAssocScheme rel)
    (hA : ∀ j k : Fin (d + 1), (j : ℕ) + 1 < k → intersectionNumber rel 1 j k = 0)
    (hB : ∀ j k : Fin (d + 1), (k : ℕ) = j + 1 → intersectionNumber rel 1 j k ≠ 0) :
    ∀ n : ℕ, ∃ f : Fin (d + 1) → ℝ[X], ∀ l : Fin (d + 1), (l : ℕ) ≤ n →
      (f l).natDegree = l ∧ aeval (adjMat rel 1) (f l) = adjMat rel l
  | 0 => by
    classical
    refine ⟨fun _ => 1, fun l hl => ?_⟩
    obtain rfl : l = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    rw [natDegree_one, map_one, h.adjMat_zero, Fin.val_zero]
    exact ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨f, hf⟩ := exists_pPolynomial_le h hA hB n
    by_cases hn : n + 1 ≤ d
    swap
    · exact ⟨f, fun l hl => hf l (by have := l.isLt; omega)⟩
    set J : Fin (d + 1) := ⟨n, by omega⟩
    set K : Fin (d + 1) := ⟨n + 1, by omega⟩
    set c := intersectionNumber rel 1 J K
    have hc : c ≠ 0 := hB J K rfl
    -- `q (A_1) = c A_(n+1)`, where `q = X f_n - ∑_(l ≤ n) p^l_1n f_l` has degree `n + 1`.
    set q : ℝ[X] := Polynomial.X * f J - ∑ l ∈ univ.filter (fun l : Fin (d + 1) => (l : ℕ) ≤ J),
      intersectionNumber rel 1 J l • f l
    have hfJ : f J ≠ 0 := fun h0 => h.adjMat_ne_zero J (by rw [← (hf J le_rfl).2, h0, map_zero])
    have hfJdeg : (f J).natDegree = n := (hf J le_rfl).1
    have hq : q.natDegree = n + 1 := by
      have hsum : (∑ l ∈ univ.filter (fun l : Fin (d + 1) => (l : ℕ) ≤ J),
          intersectionNumber rel 1 J l • f l).natDegree ≤ n :=
        natDegree_sum_le_of_forall_le _ _ fun l hl =>
          (natDegree_smul_le _ _).trans ((hf l (mem_filter.1 hl).2).1.le.trans (mem_filter.1 hl).2)
      rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_mul hfJ, hfJdeg]
      rw [natDegree_X_mul hfJ, hfJdeg]
      omega
    have haeval : aeval (adjMat rel 1) q = c • adjMat rel K := by
      have hsum : aeval (adjMat rel 1) (∑ l ∈ univ.filter (fun l : Fin (d + 1) => (l : ℕ) ≤ J),
          intersectionNumber rel 1 J l • f l) =
          ∑ l ∈ univ.filter (fun l : Fin (d + 1) => (l : ℕ) ≤ J),
            intersectionNumber rel 1 J l • adjMat rel l := by
        rw [map_sum]
        exact sum_congr rfl fun l hl => by rw [map_smul, (hf l (mem_filter.1 hl).2).2]
      rw [map_sub, map_mul, aeval_X, (hf J le_rfl).2, h.adjMat_one_mul_adjMat hA J K rfl, hsum,
        add_sub_cancel_left]
    refine ⟨fun l => if (l : ℕ) ≤ n then f l else c⁻¹ • q, fun l hl => ?_⟩
    rcases Nat.lt_or_ge n l with hl' | hl'
    · obtain rfl : l = K := Fin.ext (by simp only [K]; omega)
      simp only [K, show ¬n + 1 ≤ n by omega, ↓reduceIte]
      rw [natDegree_smul _ (inv_ne_zero hc), hq, map_smul, haeval, smul_smul,
        inv_mul_cancel₀ hc, one_smul]
      exact ⟨rfl, rfl⟩
    · simp only [hl', ↓reduceIte]
      exact hf l hl'

/-- **`P`-polynomial schemes.** A scheme has polynomials `f_k` with `deg f_k = k` and
`f_k(A_1) = A_k` for every class `k` exactly when the intersection numbers `p^k_1j` vanish for
`k > j + 1` and are nonzero for `k = j + 1`. -/
theorem pPolynomial_iff_intersectionNumber (h : IsAssocScheme rel) :
    (∃ f : Fin (d + 1) → ℝ[X], ∀ k,
        (f k).natDegree = k ∧ aeval (adjMat rel 1) (f k) = adjMat rel k) ↔
      (∀ j k : Fin (d + 1), (j : ℕ) + 1 < k → intersectionNumber rel 1 j k = 0) ∧
        ∀ j k : Fin (d + 1), (k : ℕ) = j + 1 → intersectionNumber rel 1 j k ≠ 0 := by
  refine ⟨fun ⟨f, hf⟩ => h.intersectionNumber_of_pPolynomial hf, fun ⟨hA, hB⟩ => ?_⟩
  obtain ⟨f, hf⟩ := h.exists_pPolynomial_le hA hB d
  exact ⟨f, fun k => hf k (by have := k.isLt; omega)⟩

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
