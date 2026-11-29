/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.PrimeSum
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WeightBounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Bounds

/-!
# Capped prime sums for admissible data

`AdmissibleData.placeWeight` names the two cap weights used in the level window.
`AdmissibleData.placePrimeSum_mem_Icc` applies the capped Riesz bound
`sum_prime_weight_mul_max_mem_Icc` to the translated weight at each summation index.

This follows `New.Data.primeSum_mem_Icc` in `grh/src/New/Reduction/Data/AdmissibleData.lean`
of [grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- The cap weight at `σ` is `b` on the sparse places of `D` and `x * b / x₁` elsewhere. -/
noncomputable def placeWeight (D : AdmissibleData P vacuumBound x)
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℕ :=
  if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁

/-- Compute `placeWeight` by testing membership in the sparse set `D.bPlaces`. -/
@[simp] theorem placeWeight_def (D : AdmissibleData P vacuumBound x)
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    D.placeWeight σ = (if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁) :=
  (rfl)

/-- At any place `σ` of admissible data `D`, the capped prime sum at order
`0 ≤ y ≤ x * b` lies in `[0, 4 * y * log x₁]`, whose upper endpoint is at most
`y * log b`. -/
theorem placePrimeSum_mem_Icc (D : AdmissibleData P vacuumBound x) {y : ℝ}
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) (hy : y ∈ Set.Icc 0 (↑(x * D.b) : ℝ)) :
    P.placePrimeSum (22 * D.e) (x * D.b) (fun τ ↦ (D.placeWeight τ : ℝ)) y σ ∈
      Set.Icc 0 (4 * y * Real.log D.x₁) ∧ 4 * y * Real.log D.x₁ ≤ y * Real.log D.b := by
  have hxx₁ : x ≤ D.x₁ :=
    (Nat.le_self_pow (by norm_num : (10 : ℕ) ^ 6 ≠ 0) x).trans D.pow_x_le_x₁
  have hdvd : D.x₁ ∣ x * D.b :=
    ((dvd_mul_left D.x₁ (P.q₁ (22 * D.e))).trans D.order_mul_dvd_b).trans (dvd_mul_left _ _)
  have hcap (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : x * D.b ≤ D.x₁ * D.placeWeight τ := by
    have hτ : x * D.b / D.x₁ ≤ D.placeWeight τ := by
      simpa only [placeWeight_def] using
        (dvd_and_cutoffWeight_mem_Icc (τ ∈ D.bPlaces) hxx₁ D.order_mul_dvd_b).2.1
    simpa only [Nat.mul_div_cancel' hdvd] using Nat.mul_le_mul_left D.x₁ hτ
  have hx₁ : (1 : ℝ) ≤ D.x₁ := by exact_mod_cast D.x₁_pos
  refine ⟨?_, ?_⟩
  · have hinterval : Finset.Icc 1 (x * D.b) = Finset.Ioc 0 (x * D.b) := by
      simpa only [zero_add] using Finset.Icc_add_one_left_eq_Ioc (a := 0) (b := x * D.b)
    rw [P.placePrimeSum_def, hinterval]
    exact sum_prime_weight_mul_max_mem_Icc hy.1 hx₁
      (fun n _ ↦ ⟨primeWeight_nonneg P.d 1 n, primeWeight_le_two_mul_vonMangoldt P.d 1 n⟩)
      (fun n _ ↦ hy.2.trans (by exact_mod_cast hcap (P.placeOfInt (22 * D.e) (-(n : ℤ)) * σ)))
  · have hpow : (D.x₁ : ℝ) ^ (10 ^ 6 : ℕ) ≤ D.b := by exact_mod_cast D.pow_x₁_le_b
    have hlog : (↑(10 ^ 6 : ℕ) : ℝ) * Real.log D.x₁ ≤ Real.log D.b := by
      simpa only [Real.log_pow] using
        Real.log_le_log (by positivity : 0 < (D.x₁ : ℝ) ^ (10 ^ 6 : ℕ)) hpow
    have hlog₄ : 4 * Real.log D.x₁ ≤ Real.log D.b :=
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.log_nonneg hx₁)).trans hlog
    rw [mul_right_comm, mul_comm y]
    exact mul_le_mul_of_nonneg_right hlog₄ hy.1

end TauCeti.OneSidedBound.AdmissibleData
