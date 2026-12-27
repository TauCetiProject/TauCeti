/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Dirichlet
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.Counting.CappedReciprocal

/-!
# An inverse square weight for zeros in height bands

A bound of order `log (N (|t| + 2))` per unit band gives a bound of order
`(1 + log (N T)) / T` after weighting by `(T + |Im ρ|)⁻²`. This is useful for
a second difference of the Riesz sum. It saves one logarithm over estimating
two first differences separately.

We majorize the sum of band weights by differences of `(1 + log (N x)) / x`.
This treats the low zeros and the tail together and works for any finite set.
-/

public section

open Finset Complex
open scoped Nat

namespace Real

private theorem log_div_sq_le_two_mul_sub {x N : ℝ} (hx : 1 ≤ x) (hN : 1 ≤ N) :
    log (N * x) / x ^ 2 ≤
      2 * ((1 + log (N * x)) / x - (1 + log (N * (x + 1))) / (x + 1)) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hN₀ := zero_lt_one.trans_le hN
  have hlog : 0 ≤ log (N * x) := log_nonneg (one_le_mul_of_one_le_of_one_le hN hx)
  have hd : (log (N * (x + 1)) - log (N * x)) * x ≤ 1 := by
    rw [log_mul hN₀.ne' (by positivity), log_mul hN₀.ne' hx₀.ne', add_sub_add_left_eq_sub]
    simpa using (le_div_iff₀ hx₀).mp (log_sub_log_le_sub_div hx₀ (by positivity : 0 < x + 1))
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hd hx₀.le, mul_le_mul_of_nonneg_right hx hlog]

/-- A uniform bound for partial sums of the inverse square weight with a logarithmic
factor. The shift by `T` makes the estimate useful even when `k = 0`. -/
theorem sum_range_log_div_add_sq_le {T N : ℝ} (hT : 2 ≤ T) (hN : 1 ≤ N) (n : ℕ) :
    ∑ k ∈ range n, log (N * (k + 2 : ℝ)) / (T + k) ^ 2 ≤
      2 * ((1 + log (N * T)) / T) := by
  let f (k : ℕ) := (1 + log (N * (T + k))) / (T + k)
  have hN₀ := zero_lt_one.trans_le hN
  have _hT₀ := two_pos.trans_le hT
  have hf (k : ℕ) : 0 ≤ f k := by
    have := log_nonneg (one_le_mul_of_one_le_of_one_le hN (by linarith : 1 ≤ T + k))
    unfold f
    positivity
  calc
    _ ≤ ∑ k ∈ range n, 2 * (f k - f (k + 1)) := by
      refine sum_le_sum fun k _ ↦ ?_
      have h := log_div_sq_le_two_mul_sub (by linarith : 1 ≤ T + k) hN
      simp only [f, Nat.cast_add, Nat.cast_one, ← add_assoc]
      refine le_trans ?_ h
      exact div_le_div_of_nonneg_right (log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hN₀.le)) (by positivity)
    _ = 2 * (f 0 - f n) := by rw [← mul_sum, sum_range_sub']
    _ ≤ _ := by simpa [f] using mul_le_mul_of_nonneg_left (sub_le_self (f 0) (hf n)) two_pos.le

end Real

namespace TauCeti

/-- A logarithmic mass bound per unit band controls the total mass weighted by
the inverse square of shifted absolute height. -/
theorem sum_div_add_abs_im_sq_le_of_band_le (m : ℂ → ℝ) {S : Finset ℂ} {T N B : ℝ}
    (hT : 2 ≤ T) (hN : 1 ≤ N) (hB : 0 ≤ B) (hm : ∀ ρ ∈ S, 0 ≤ m ρ)
    (hband : ∀ (t : ℝ) (V : Finset ℂ), V ⊆ S → (∀ ρ ∈ V, |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ V, m ρ ≤ B * Real.log (N * (|t| + 2))) :
    ∑ ρ ∈ S, m ρ / (T + |ρ.im|) ^ 2 ≤ 4 * B * ((1 + Real.log (N * T)) / T) := by
  let k (ρ : ℂ) := ⌊|ρ.im|⌋₊
  let n := S.sup k + 1
  have _hT₀ := two_pos.trans_le hT
  have hk : ∀ ρ ∈ S, k ρ ∈ range n :=
    fun ρ hρ ↦ mem_range.mpr (Nat.lt_succ_of_le (le_sup hρ))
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
    _ = ∑ j ∈ range n, ∑ ρ ∈ S with k ρ = j, m ρ / (T + k ρ) ^ 2 :=
      (sum_fiberwise_of_maps_to hk _).symm
    _ ≤ ∑ j ∈ range n, 2 * B * (Real.log (N * (j + 2 : ℝ)) / (T + j) ^ 2) := by
      refine sum_le_sum fun j _ ↦ ?_
      rw [← mul_div_assoc]
      refine le_trans ?_ (div_le_div_of_nonneg_right (hc j) (by positivity : 0 ≤ (T + j) ^ 2))
      rw [sum_div]
      exact sum_le_sum fun ρ hρ ↦ by rw [(mem_filter.mp hρ).2]
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (Real.sum_range_log_div_add_sq_le hT hN n)
        (by positivity : 0 ≤ 2 * B)).trans_eq (by ring)

/-- Inverse square weights at scale `T` for the zeros of a primitive Dirichlet L-function.
The constant is uniform in the character, its conductor and the finite subset of the strip. -/
theorem exists_sum_analyticOrderNatAt_LFunction_div_add_abs_im_sq_le :
    ∃ C > (0 : ℝ), ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ {T : ℝ}, 2 ≤ T → ∀ (S : Finset ℂ), (∀ ρ ∈ S, ρ.re ∈ Set.Icc 0 1) →
        ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) / (T + |ρ.im|) ^ 2 ≤
          C * ((1 + Real.log (N * T)) / T) := by
  obtain ⟨A, hA, ha⟩ := exists_sum_analyticOrderNatAt_LFunction_le_mul_log
  refine ⟨4 * A, by positivity, fun {N} _ χ hχ {T} hT S hS ↦ ?_⟩
  refine sum_div_add_abs_im_sq_le_of_band_le _ hT (Nat.one_le_cast.mpr NeZero.one_le)
    hA.le (fun _ _ ↦ Nat.cast_nonneg _) fun t V hV h ↦ ?_
  exact ha χ hχ t V fun ρ hρ ↦ ⟨hS ρ (hV hρ), h ρ hρ⟩

end TauCeti
