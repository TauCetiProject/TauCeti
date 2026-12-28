/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.BoxLattice.Basic
public import TauCeti.Order.Grade.Rank.GenFun
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# The rank-generating function of Young's lattice `L(m, n)`

The number of partitions in `L(m, n)` with `j` boxes is the coefficient of `t ^ j` in the
Gaussian polynomial `[m+n m]`; equivalently, the rank-generating function `∑_λ t ^ |λ|` of
`L(m, n)` is `[m+n m]`.

The proof follows the successor recursion `[N+1 K+1] = [N K] + t ^ (K+1) [N K+1]` of
`TauCeti.gaussianPoly`. A partition in `L(m + 1, n + 1)` either has last part `0`, and then it is
a partition in `L(m, n + 1)` with a zero part appended, or all its parts are positive, and then
subtracting `1` from every part gives a partition in `L(m + 1, n)` with `m + 1` fewer boxes.

These rank numbers are the coefficients whose symmetry and unimodality are Sylvester's theorem.

## Main results

* `TauCeti.YoungBox.rankGenFun_eq_gaussianPoly`: the rank-generating function `∑_λ t ^ |λ|` of
  `L(m, n)` is `[m+n m]`.
* `TauCeti.YoungBox.card_filter_grade_eq_coeff_gaussianPoly`: the number of partitions in
  `L(m, n)` with `j` boxes is the coefficient of `t ^ j` in `[m+n m]`.

## References

* R. P. Stanley, *Algebraic Combinatorics: Walks, Trees, Tableaux, and More*, Springer, 2013,
  Theorem 6.6.
-/

public section

open Finset Polynomial

namespace TauCeti

namespace YoungBox

variable {m n : ℕ}

/-- Append a zero part to a partition with at most `m` parts. -/
private def snocZero (l : YoungBox m (n + 1)) : YoungBox (m + 1) (n + 1) :=
  ⟨Fin.snoc (α := fun _ ↦ Fin (n + 2)) l.val 0, fun s t hst ↦ by
    induction t using Fin.lastCases with
    | last => simp
    | cast t =>
      induction s using Fin.lastCases with
      | last => exact absurd hst (not_le.2 (Fin.castSucc_lt_last t))
      | cast s => simpa using l.property (Fin.castSucc_le_castSucc_iff.1 hst)⟩

/-- Add one box to each of the `m + 1` rows (a full first column). -/
private def succParts (l : YoungBox (m + 1) n) : YoungBox (m + 1) (n + 1) :=
  ⟨fun r ↦ (l.val r).succ, fun _ _ hst ↦ Fin.succ_le_succ_iff.2 (l.property hst)⟩

/-- Forget the last part of a partition. -/
private def initParts (l : YoungBox (m + 1) (n + 1)) : YoungBox m (n + 1) :=
  ⟨fun r ↦ l.val r.castSucc, fun _ _ hst ↦ l.property (Fin.castSucc_le_castSucc_iff.2 hst)⟩

/-- If the last part is positive, then so is every part. -/
private theorem val_ne_zero_of_last_ne_zero (l : YoungBox (m + 1) (n + 1))
    (h : l.val (Fin.last m) ≠ 0) (r : Fin (m + 1)) : l.val r ≠ 0 := by
  intro hr
  have := l.property (Fin.le_last r)
  rw [hr, Fin.le_zero_iff] at this
  exact h this

/-- Remove one box from each row of a partition whose `m + 1` parts are all positive. -/
private def predParts (l : YoungBox (m + 1) (n + 1)) (h : l.val (Fin.last m) ≠ 0) :
    YoungBox (m + 1) n :=
  ⟨fun r ↦ (l.val r).pred (val_ne_zero_of_last_ne_zero l h r), fun _ _ hst ↦
    Fin.pred_le_pred_iff.2 (l.property hst)⟩

/-- A partition in `L(m + 1, n + 1)` is either a partition in `L(m, n + 1)` with a zero part
appended, or a partition in `L(m + 1, n)` with one box added to each row. -/
private def sumEquiv (m n : ℕ) :
    YoungBox m (n + 1) ⊕ YoungBox (m + 1) n ≃ YoungBox (m + 1) (n + 1) where
  toFun := Sum.elim snocZero succParts
  invFun l := if h : l.val (Fin.last m) = 0 then .inl (initParts l) else .inr (predParts l h)
  left_inv := by
    rintro (l | l)
    · simp [snocZero, initParts]
    · simp [succParts, predParts]
  right_inv l := by
    by_cases h : l.val (Fin.last m) = 0
    · simp only [h, dite_true, Sum.elim_inl]
      refine Subtype.ext (funext fun r ↦ ?_)
      induction r using Fin.lastCases with
      | last => simp [snocZero, h]
      | cast r => simp [snocZero, initParts]
    · simp only [h, dite_false, Sum.elim_inr]
      exact Subtype.ext (funext fun r ↦ Fin.succ_pred _ (val_ne_zero_of_last_ne_zero l h r))

private theorem grade_snocZero (l : YoungBox m (n + 1)) : grade ℕ (snocZero l) = grade ℕ l := by
  simp [grade_eq_sum, snocZero, Fin.sum_univ_castSucc]

private theorem grade_succParts (l : YoungBox (m + 1) n) :
    grade ℕ (succParts l) = grade ℕ l + (m + 1) := by
  simp [grade_eq_sum, succParts, Finset.sum_add_distrib]

/-- **The rank-generating function of Young's lattice**: summing `t ^ |λ|` over the partitions
`λ` in `L(m, n)` gives the Gaussian polynomial `[m+n m]`. -/
@[simp]
theorem rankGenFun_eq_gaussianPoly (m n : ℕ) :
    rankGenFun ℕ (YoungBox m n) = gaussianPoly (m + n) m := by
  simp only [rankGenFun_def]
  induction m generalizing n with
  | zero =>
    rw [Fintype.sum_subsingleton _ ⊥]
    simp [gaussianPoly_zero_right]
  | succ m ihm =>
    induction n with
    | zero =>
      have : Subsingleton (YoungBox (m + 1) 0) :=
        ⟨fun a b ↦ Subtype.ext (funext fun r ↦ Fin.ext (by omega))⟩
      rw [Fintype.sum_subsingleton _ ⊥]
      simp [gaussianPoly_self]
    | succ n ihn =>
      rw [← (sumEquiv m n).sum_comp, Fintype.sum_sum_type]
      simp only [sumEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, grade_snocZero,
        grade_succParts, pow_add, ← Finset.sum_mul, ihm, ihn]
      rw [show m + 1 + (n + 1) = m + n + 1 + 1 by omega, gaussianPoly_succ_succ,
        show m + (n + 1) = m + n + 1 by omega, show m + 1 + n = m + n + 1 by omega]
      ring

/-- **The rank numbers of Young's lattice**: the number of partitions in `L(m, n)` with `j` boxes
is the coefficient of `t ^ j` in the Gaussian polynomial `[m+n m]`. -/
theorem card_filter_grade_eq_coeff_gaussianPoly (m n j : ℕ) :
    #{l : YoungBox m n | grade ℕ l = j} = (gaussianPoly (m + n) m).coeff j := by
  rw [← rankGenFun_eq_gaussianPoly, coeff_rankGenFun, Nat.cast_id]

end YoungBox

end TauCeti
