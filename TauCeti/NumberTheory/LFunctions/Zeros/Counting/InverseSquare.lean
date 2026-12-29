/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.SumLogDiv.Sq
import TauCeti.NumberTheory.LFunctions.Zeros.Counting.CappedReciprocal

/-!
# An inverse square weight for zeros in height bands

A bound of order `log (N (|t| + 2))` per band `|Im ρ - t| ≤ 1` (width two)
gives a bound of order `(1 + log (N T)) / T` with weight `(T + |Im ρ|)⁻²`.

The decomposition by the integer part of the absolute height is shared with
`sum_mul_min_inv_norm_le_harmonic`. The Dirichlet specialization uses the
width-two estimate `exists_sum_analyticOrderNatAt_LFunction_le_mul_log`.
-/

public section

open Finset Complex
open scoped Nat

namespace TauCeti

/-- A logarithmic mass bound for each band `|Im ρ - t| ≤ 1` (width two)
controls the total mass weighted by the inverse square of shifted absolute height. -/
theorem sum_div_add_abs_im_sq_le_of_band_le (m : ℂ → ℝ) {S : Finset ℂ} {T N B : ℝ}
    (hT : 2 ≤ T) (hN : 1 ≤ N) (hm : ∀ ρ ∈ S, 0 ≤ m ρ)
    (hband : ∀ (t : ℝ) (V : Finset ℂ), V ⊆ S → (∀ ρ ∈ V, |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ V, m ρ ≤ B * Real.log (N * (|t| + 2))) :
    ∑ ρ ∈ S, m ρ / (T + |ρ.im|) ^ 2 ≤ 4 * B * ((1 + Real.log (N * T)) / T) := by
  have hB : 0 ≤ B := by
    have he := hband 0 ∅ (empty_subset _) (by simp)
    rw [sum_empty, abs_zero, zero_add] at he
    exact nonneg_of_mul_nonneg_left he (Real.log_pos (by linarith))
  let k (ρ : ℂ) := ⌊|ρ.im|⌋₊
  let n := S.sup k + 1
  have _hT₀ := two_pos.trans_le hT
  have hk : ∀ ρ ∈ S, k ρ < n := fun ρ hρ ↦ Nat.lt_succ_of_le (le_sup hρ)
  have hc (j : ℕ) : ∑ ρ ∈ S with k ρ = j, m ρ ≤ 2 * B * Real.log (N * (j + 2 : ℝ)) := by
    rw [two_mul, add_mul]
    apply sum_filter_floor_abs_im_eq_le_of_band_le (B := fun _ ↦ B * Real.log (N * (j + 2 : ℝ)))
    intro t ht V hV h
    simpa only [ht] using hband t V hV h
  calc
    _ ≤ ∑ ρ ∈ S, m ρ / (T + k ρ) ^ 2 := by
      refine sum_le_sum fun ρ hρ ↦ ?_
      exact div_le_div_of_nonneg_left (hm ρ hρ) (by positivity)
        (by gcongr; exact Nat.floor_le (abs_nonneg _))
    _ ≤ ∑ j ∈ range n, 2 * B * (Real.log (N * (j + 2 : ℝ)) / (T + j) ^ 2) := by
      simpa only [div_eq_mul_inv, mul_assoc] using
        sum_mul_le_of_floor_abs_im_band_le m (fun j ↦ ((T + j) ^ 2)⁻¹)
          (fun j ↦ 2 * B * Real.log (N * (j + 2 : ℝ))) hk
          (fun _ _ ↦ by positivity) (fun j _ ↦ hc j)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (Real.sum_range_log_div_add_sq_le hT hN n)
        (by positivity : 0 ≤ 2 * B)).trans_eq (by ring)

end TauCeti
