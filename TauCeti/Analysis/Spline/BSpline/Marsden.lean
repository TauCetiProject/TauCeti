/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Analysis.Spline.BSpline.Basic
import Mathlib.Algebra.BigOperators.Intervals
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
    c * (y - t (i + k + 1)) * ((x - t i) / (t (i + k + 1) - t i) * bSpline t k i x) +
        (y - t i) * c * ((t (i + k + 1) - x) / (t (i + k + 1) - t i) * bSpline t k i x) =
      (y - x) * (c * bSpline t k i x) := by
  by_cases hi : x ∈ Ico (t i) (t (i + k + 1))
  · have hne : t (i + k + 1) - t i ≠ 0 := sub_ne_zero.2 (hi.1.trans_lt hi.2).ne'
    field_simp
    ring
  · rw [bSpline_eq_zero_of_notMem ht k i hi]
    ring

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
    let ψ := fun i : ℕ => ∏ j ∈ Finset.Icc 1 k, (y - t (i + j))
    let F := fun i : ℕ => (x - t i) / (t (i + k + 1) - t i) * bSpline t k i x
    let G := fun i : ℕ => (y - t i) * ψ i *
      ((t (i + k + 1) - x) / (t (i + k + 1) - t i) * bSpline t k i x)
    have hG0 : G 0 = 0 := by
      have hnot : x ∉ Ico (t 0) (t (0 + k + 1)) := fun h =>
        not_lt.2 hx.1 (by simpa only [Nat.zero_add] using h.2)
      dsimp only [G]
      rw [bSpline_eq_zero_of_notMem ht k 0 hnot, mul_zero, mul_zero]
    have hGn : G n = 0 := by
      dsimp only [G]
      rw [bSpline_eq_zero_of_notMem ht k n fun h => not_le.2 hx.2 h.1, mul_zero, mul_zero]
    have hsum := (Finset.sum_range_succ' G n).symm.trans (Finset.sum_range_succ G n)
    rw [hG0, hGn, add_zero, add_zero] at hsum
    calc
      _ = (y - x) * ∑ i ∈ Finset.range n, ψ i * bSpline t k i x := by
        rw [pow_succ, mul_comm, ih ⟨(ht (Nat.le_succ k)).trans hx.1, hx.2⟩]
      _ = ∑ i ∈ Finset.range n, (ψ i * (y - t (i + k + 1)) * F i + G i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (marsden_step ht k i x y (ψ i)).symm
      _ = ∑ i ∈ Finset.range n, (ψ i * (y - t (i + k + 1)) * F i + G (i + 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum]
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hindex : i + 1 + k + 1 = i + k + 2 := by omega
        have htop :
            ∏ j ∈ Finset.Icc 1 (k + 1), (y - t (i + j)) = ψ i * (y - t (i + k + 1)) := by
          rw [Finset.prod_Icc_succ_top (by omega), Nat.add_assoc]
        have hbot :
            ∏ j ∈ Finset.Icc 1 (k + 1), (y - t (i + j)) = (y - t (i + 1)) * ψ (i + 1) := by
          simp only [ψ]
          rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_eq_prod_Ico_succ_bot (by omega),
            ← Finset.Ico_add_one_right_eq_Icc, ← Finset.prod_Ico_add']
          exact congrArg _ <| Finset.prod_congr rfl fun j _ => by
            rw [Nat.add_right_comm, Nat.add_assoc]
        rw [bSpline_succ, mul_add]
        congr 1
        · rw [htop]
        · rw [hbot]
          simp only [G, hindex]

end TauCeti
