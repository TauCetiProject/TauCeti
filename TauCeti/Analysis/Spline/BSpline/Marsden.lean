/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Analysis.Spline.BSpline.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Marsden's identity

For a nondecreasing knot sequence `t` and `x ∈ [t k, t n)`, Marsden's identity expands the power
`(y - x) ^ k` in the B-splines of degree `k`:

`(y - x) ^ k = ∑_{i < n} ψ_{i,k}(y) N_{i,k}(x)`,
where `ψ_{i,k}(y) = (y - t (i + 1)) ⋯ (y - t (i + k))`.

Comparing coefficients of `y ^ k` recovers the partition of unity `TauCeti.sum_bSpline_eq_one`,
and comparing the other coefficients shows that every polynomial of degree at most `k` is a
combination of B-splines on `[t k, t n)`. The identity is the input to the de Boor–Fix dual
functionals (`TauCeti.deBoorFix_bSpline`), and through them to the linear independence of
B-splines.

## Main results

* `TauCeti.marsden_identity`: Marsden's identity.
* `TauCeti.marsden_identity_of_mem_Ico`: on a knot interval `[t l, t (l + 1))` with `k ≤ l`, only
  the `k + 1` B-splines `N_{l-k,k}, …, N_{l,k}` contribute.
* `TauCeti.marsden_identity_bSplinePoly`: the same identity between polynomials, for the
  polynomial pieces of these B-splines on `[t l, t (l + 1))`.

## References

* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorem 4.21.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5, (3.6).
-/

public section

noncomputable section

open Polynomial Set

namespace TauCeti

/-- The two Cox–de Boor contributions of `N_{i,k}` to the sum in Marsden's identity in degree
`k + 1` combine to `(y - x) c N_{i,k}(x)`, where `c` is the common factor `ψ_{i,k}(y)`. -/
private theorem marsden_step {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) (x y c : ℝ) :
    (c * (y - t (i + k + 1)) * (x - t i) + (y - t i) * c * (t (i + k + 1) - x)) /
        (t (i + k + 1) - t i) * bSpline t k i x =
      (y - x) * (c * bSpline t k i x) := by
  by_cases hi : x ∈ Ico (t i) (t (i + k + 1))
  · have hne : t (i + k + 1) - t i ≠ 0 := sub_ne_zero.2 (hi.1.trans_lt hi.2).ne'
    field_simp
    ring
  · rw [bSpline_eq_zero_of_notMem ht k i hi]
    ring

/-- The coefficient `ψ_{i,k+1}(y) = (y - t (i + 1)) ⋯ (y - t (i + k + 1))` of Marsden's identity
splits off its last factor, leaving `ψ_{i,k}(y)`, or its first factor, leaving `ψ_{i+1,k}(y)`. -/
private theorem prod_Icc_one_succ (t : ℕ → ℝ) (y : ℝ) (i k : ℕ) :
    ∏ j ∈ Finset.Icc 1 (k + 1), (y - t (i + j)) =
        (∏ j ∈ Finset.Icc 1 k, (y - t (i + j))) * (y - t (i + k + 1)) ∧
      ∏ j ∈ Finset.Icc 1 (k + 1), (y - t (i + j)) =
        (y - t (i + 1)) * ∏ j ∈ Finset.Icc 1 k, (y - t (i + 1 + j)) := by
  constructor
  · rw [Finset.prod_Icc_succ_top (by omega), Nat.add_assoc]
  · rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_eq_prod_Ico_succ_bot (by omega),
      ← Finset.Ico_add_one_right_eq_Icc, ← Finset.prod_Ico_add']
    exact congrArg _ <| Finset.prod_congr rfl fun j _ => by rw [Nat.add_right_comm, Nat.add_assoc]

/-- **Marsden's identity**: for a nondecreasing knot sequence and `x ∈ [t k, t n)`, the power
`(y - x) ^ k` is the combination of the B-splines `N_{i,k}`, `i < n`, with coefficients
`ψ_{i,k}(y) = (y - t (i + 1)) ⋯ (y - t (i + k))`. -/
theorem marsden_identity {t : ℕ → ℝ} (ht : Monotone t) {k n : ℕ} {x : ℝ}
    (hx : x ∈ Ico (t k) (t n)) (y : ℝ) :
    (y - x) ^ k =
      ∑ i ∈ Finset.range n, (∏ j ∈ Finset.Icc 1 k, (y - t (i + j))) * bSpline t k i x := by
  induction k with
  | zero => simp only [pow_zero, Finset.Icc_eq_empty_of_lt one_pos, Finset.prod_empty, one_mul,
      sum_bSpline_eq_one ht hx]
  | succ k ih =>
    rw [sum_mul_bSpline_succ ht hx, pow_succ, mul_comm,
      ih ⟨(ht (Nat.le_succ k)).trans hx.1, hx.2⟩, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases i with _ | i
    · -- `N_{0,k}` vanishes on `[t (k + 1), t n)`.
      have hnot : x ∉ Ico (t 0) (t (0 + k + 1)) := fun h =>
        not_lt.2 hx.1 (by simpa only [Nat.zero_add] using h.2)
      rw [bSpline_eq_zero_of_notMem ht k 0 hnot, mul_zero, mul_zero, mul_zero]
    · rw [Nat.add_sub_cancel, (prod_Icc_one_succ t y (i + 1) k).1,
        (prod_Icc_one_succ t y i k).2]
      exact (marsden_step ht k (i + 1) x y _).symm

/-- **Marsden's identity on a knot interval**: for `x ∈ [t l, t (l + 1))` with `k ≤ l`, only the
`k + 1` B-splines with indices `l - k, …, l` contribute to Marsden's identity. -/
theorem marsden_identity_of_mem_Ico {t : ℕ → ℝ} (ht : Monotone t) {k l : ℕ} (hkl : k ≤ l)
    {x : ℝ} (hx : x ∈ Ico (t l) (t (l + 1))) (y : ℝ) :
    (y - x) ^ k = ∑ a : Fin (k + 1),
      (∏ j ∈ Finset.Icc 1 k, (y - t (l - k + a + j))) * bSpline t k (l - k + a) x := by
  rw [marsden_identity ht ⟨(ht hkl).trans hx.1, hx.2⟩ y, show l + 1 = l - k + (k + 1) by omega,
    Finset.sum_range_add, Fin.sum_univ_eq_sum_range
      (fun a => (∏ j ∈ Finset.Icc 1 k, (y - t (l - k + a + j))) * bSpline t k (l - k + a) x),
    add_eq_right]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i + k + 1 ≤ l := by have := Finset.mem_range.1 hi; omega
  rw [bSpline_eq_zero_of_notMem ht k i fun h => not_lt.2 ((ht hi').trans hx.1) h.2, mul_zero]

/-- **Marsden's identity for the polynomial pieces**: on a nonempty knot interval
`[t l, t (l + 1))` with `k ≤ l`, `(y - X) ^ k = ∑_{a ≤ k} ψ_{l-k+a,k}(y) P_{l-k+a}`, where
`P_i = bSplinePoly t k i l` is the polynomial piece of `N_{i,k}` on that interval. -/
theorem marsden_identity_bSplinePoly {t : ℕ → ℝ} (ht : Monotone t) {k l : ℕ}
    (hkl : k ≤ l) (hl : t l < t (l + 1)) (y : ℝ) :
    (C y - X) ^ k = ∑ a : Fin (k + 1),
      (∏ j ∈ Finset.Icc 1 k, (y - t (l - k + a + j))) • bSplinePoly t k (l - k + a) l := by
  refine eq_of_infinite_eval_eq _ _ ((Set.Ico_infinite hl).mono fun x hx => ?_)
  simp only [Set.mem_ofPred_eq, eval_pow, eval_sub, eval_C, eval_X, eval_finsetSum, eval_smul,
    smul_eq_mul]
  rw [marsden_identity_of_mem_Ico ht hkl hx y]
  exact Finset.sum_congr rfl fun a _ => by rw [bSpline_eq_eval_bSplinePoly ht k _ l hx]

end TauCeti
