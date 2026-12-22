/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Enumeration.CoeffBound
import TauCeti.Algebra.Polynomial.Card.BoundedCoeff
import TauCeti.Data.Int.Interval

/-!
# Counting monic integer polynomials of bounded T₂

`TauCeti.NumberField.ncard_candidates_le` bounds the size of the search space for defining
polynomials by the product of the lengths of the integer coefficient intervals. Each interval
uses the Maclaurin bound for its own coefficient. The leading coefficient is fixed, so the
product has just `n` factors in degree `n`.

The count uses `TauCeti.Polynomial.ncard_natDegree_le_coeff_mem_pi`, following the singleton
leading interval in `TauCeti.ncard_monicWeightedBox_le` (MonicWeightedBox/Basic.lean,
revision c94bd97fad6a9c288d5ab6396bbc16d44fec84a1).
-/

public section

open Polynomial Finset

namespace TauCeti.NumberField

/-- The number of monic degree-`n` integer polynomials of root norm at most `B` is bounded
by the product of the numbers of choices for their lower coefficients. The bound also holds
for negative `B` (no candidates) and degree zero (empty product). -/
theorem ncard_candidates_le (n : ℕ) (B : ℝ) :
    (candidates n B).ncard ≤
      ∏ k ∈ Icc 1 n, (2 * ⌊(n.choose k : ℝ) * (B / n) ^ ((k : ℝ) / 2)⌋₊ + 1) := by
  let radius (k : ℕ) := ⌊(n.choose k : ℝ) * (B / n) ^ ((k : ℝ) / 2)⌋₊
  let box (i : Fin (n + 1)) : Finset ℤ :=
    if i.val < n then Icc (-(radius (n - i.val) : ℤ)) (radius (n - i.val)) else {1}
  have hsub : candidates n B ⊆
      {P : ℤ[X] | P.natDegree ≤ n ∧ ∀ i : Fin (n + 1), P.coeff i ∈ box i} := by
    intro P hP
    obtain ⟨hm, hd, hB⟩ := mem_candidates.mp hP
    refine ⟨hd.le, fun i ↦ ?_⟩
    dsimp only [box]
    split_ifs with hi
    · rw [mem_Icc, ← abs_le, ← Int.natCast_natAbs, Int.ofNat_le]
      apply Nat.le_floor
      rw [Nat.cast_natAbs, Int.cast_abs]
      have h := hm.abs_coeff_le_choose_mul_t2_rpow hd (Nat.sub_le n i.val)
      rw [Nat.sub_sub_self hi.le] at h
      refine h.trans ?_
      have ht := t2_nonneg P
      gcongr
    · rw [mem_singleton, show i.val = n by omega, ← hd]
      exact hm.coeff_natDegree
  refine (Set.ncard_le_ncard hsub (Polynomial.finite_setOf_natDegree_le_coeff_mem_pi n
    fun i ↦ (box i).finite_toSet)).trans_eq ?_
  rw [Polynomial.ncard_natDegree_le_coeff_mem_pi, Fin.prod_univ_castSucc]
  have hlast : box (Fin.last n) = {1} := by simp [box]
  rw [hlast, card_singleton, mul_one]
  -- Index by distance from the leading term.
  refine prod_bij (fun i _ ↦ n - i.val) (fun i _ ↦ mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩)
    (fun i _ j _ h ↦ Fin.ext (by omega)) ?_ ?_
  · intro k hk
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    exact ⟨⟨n - k, by omega⟩, mem_univ _, Nat.sub_sub_self hk₂⟩
  · intro i _
    simp only [box, Fin.val_castSucc, i.isLt, ↓reduceIte, Int.card_Icc_neg_natCast_natCast,
      radius]

end TauCeti.NumberField
