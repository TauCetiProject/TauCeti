/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Topology.Algebra.InfiniteSum.Order

/-!
# Power sums of antitone sequences

`Antitone.add_one_mul_rpow_le_tsum` bounds a tail sum from below by counting the terms
between the start of the tail and a given index.
-/

public section

open scoped ENNReal NNReal

/-- If `ε ≤ a (m + k)` for an antitone sequence, the first `k + 1` terms of the tail starting
at `m` are at least `ε`. For negative exponents the tail sum is infinite. -/
theorem Antitone.add_one_mul_rpow_le_tsum {a : ℕ → ℝ≥0} (ha : Antitone a) (r : ℝ)
    (m k : ℕ) {ε : ℝ≥0∞} (h : ε ≤ a (m + k)) :
    (k + 1 : ℝ≥0∞) * ε ^ r ≤ ∑' j, if m ≤ j then (a j : ℝ≥0∞) ^ r else 0 := by
  set f : ℕ → ℝ≥0∞ := fun j ↦ if m ≤ j then (a j : ℝ≥0∞) ^ r else 0
  have hshift : ∑' i, f (m + i) ≤ ∑' j, f j :=
    tsum_comp_le_tsum_of_injective (add_right_injective m) f
  have hf (i : ℕ) : f (m + i) = (a (m + i) : ℝ≥0∞) ^ r := by
    simp [f]
  rcases lt_or_ge r 0 with hr | hr
  · -- for `r < 0` every term is at least `(a 0) ^ r ≠ 0`, so the sum is `⊤`
    refine le_top.trans ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
      (c := (a 0 : ℝ≥0∞) ^ r) ?_).symm.le.trans ((tsum_le_tsum fun i ↦ ?_).trans hshift))
    · simp [ENNReal.rpow_eq_zero_iff, hr.not_gt]
    · rw [hf]
      exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.coe_le_coe.2
        (ha (Nat.zero_le _))) hr.le
  have hcount := (CompleteLattice.summable (f := f)).card_add_one_nsmul_le_tsum
    (s := Finset.Ico m (m + k)) (j := m + k) (by simp) (by
      intro i hi
      obtain ⟨hmi, hik⟩ := Finset.mem_Ico.1 hi
      rw [hf, show f i = _ from ite_eq_left hmi]
      exact ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 (ha hik.le)) hr)
    (fun _ _ _ ↦ zero_le)
  rw [Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, Nat.cast_add_one, hf] at hcount
  exact (mul_le_mul_right (ENNReal.rpow_le_rpow h hr) _).trans hcount
