/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Enumeration.CoeffBound
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Polynomial.Card.BoundedCoeff
import TauCeti.Data.Int.Interval

/-!
# Counting monic integer polynomials of bounded T₂

`TauCeti.NumberField.ncard_candidates_le` bounds the size of the search space for defining
polynomials by the product of the numbers of integers in the coefficient intervals.
Each interval uses the Maclaurin bound for its own coefficient. The leading coefficient
is fixed, so the product has just `n` factors in degree `n`.
-/

public section

open Polynomial Finset

namespace TauCeti.NumberField

/-- The number of monic degree-`n` integer polynomials of T₂ norm at most `B` is bounded by
the product of the numbers of choices for their lower coefficients. The T₂ norm is the sum of
the squared absolute values of the complex roots, with multiplicity. The bound also holds
for negative `B` (no candidates) and degree zero (empty product). -/
theorem ncard_candidates_le (n : ℕ) (B : ℝ) :
    (candidates n B).ncard ≤
      ∏ k ∈ Icc 1 n, (2 * ⌊(n.choose k : ℝ) * (B / n) ^ ((k : ℝ) / 2)⌋₊ + 1) := by
  let radius (k : ℕ) := ⌊(n.choose k : ℝ) * (B / n) ^ ((k : ℝ) / 2)⌋₊
  let box (i : Fin n) : Finset ℤ := Icc (-(radius (n - i) : ℤ)) (radius (n - i))
  have hsub : candidates n B ⊆
      {P : ℤ[X] | P.Monic ∧ P.natDegree = n ∧ ∀ i : Fin n, P.coeff i ∈ box i} := by
    intro P hP
    obtain ⟨hm, hd, hB⟩ := mem_candidates.mp hP
    refine ⟨hm, hd, fun i ↦ ?_⟩
    dsimp only [box]
    rw [mem_Icc, ← abs_le, ← Int.natCast_natAbs, Int.ofNat_le]
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]
    have h := hm.abs_coeff_le_choose_mul_t2_rpow hd (Nat.sub_le n i.val)
    rw [Nat.sub_sub_self i.isLt.le] at h
    refine h.trans ?_
    have ht := t2_nonneg P
    gcongr
  refine (Set.ncard_le_ncard hsub (Polynomial.finite_setOf_monic_natDegree_eq_coeff_mem_pi n
    fun i ↦ (box i).finite_toSet)).trans_eq ?_
  rw [Polynomial.ncard_monic_natDegree_eq_coeff_mem_pi]
  simp only [box, Int.card_Icc_neg_natCast_natCast]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ 2 * radius (n - i) + 1)]
  simpa only [Nat.Ico_zero_eq_range, Nat.add_sub_cancel_left, Nat.sub_zero,
    Ico_add_one_right_eq_Icc] using prod_Ico_reflect (fun k ↦ 2 * radius k + 1) 0 n.le_succ

end TauCeti.NumberField
