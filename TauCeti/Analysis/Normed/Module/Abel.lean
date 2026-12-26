/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Analysis.Normed.Module.Basic

/-!
# Abel's inequality for finite tuples

The finite-tuple form of Abel's inequality uses closed initial intervals in `Fin n` for the
nonempty prefixes and a nonnegative bound to include the empty prefix.
-/

public section

open Finset

namespace TauCeti

/-- Decreasing weights in `[0, 1]` preserve a uniform bound on the norms of the prefix sums. -/
theorem norm_sum_fin_smul_le_of_antitone {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    [IsBoundedSMul ℝ E] {n : ℕ} {x : Fin n → E} {a : Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ k, ‖∑ j ∈ Iic k, x j‖ ≤ B) (ha : Antitone a)
    (ha₀ : ∀ i, 0 ≤ a i) (ha₁ : ∀ i, a i ≤ 1) :
    ‖∑ i, a i • x i‖ ≤ B := by
  let w (i : ℕ) := if hi : i < n then a ⟨i, hi⟩ else 0
  let v (i : ℕ) := if hi : i < n then x ⟨i, hi⟩ else 0
  have hpref (k : ℕ) (hk : k ≤ n) : ‖∑ j ∈ range k, v j‖ ≤ B := by
    rcases k with _ | k
    · simpa using hB
    · let i : Fin n := ⟨k, hk⟩
      have hmap : range (k + 1) = (Iic i).map Fin.valEmbedding := by
        simpa only [Fin.map_valEmbedding_Iic] using Nat.range_succ_eq_Iic k
      rw [hmap, sum_map]
      simpa [v] using hx i
  have hw : AntitoneOn w (Set.Iio n) := by
    intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    simpa [w, hi, hj] using ha (Fin.mk_le_mk.mpr hij : (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩)
  have hw₀ : 0 ≤ w (n - 1) := by simp only [w]; split <;> simp [ha₀]
  have hw₁ : w 0 ≤ 1 := by simp only [w]; split <;> simp [ha₁]
  have h := (norm_sum_range_smul_le_of_antitoneOn hpref hw hw₀).trans
    (mul_le_of_le_one_right hB hw₁)
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ w i • v i)] at h
  simpa [w, v] using h

end TauCeti
