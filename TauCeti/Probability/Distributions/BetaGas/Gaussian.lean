/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Vandermonde
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Gaussian beta-gas density near a collision

The Vandermonde factor gives a power of the gap between two coordinates. A product Gaussian
density with slower decay controls the remaining factors uniformly in the configuration.
-/

public section

open ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- Where `|x i - x j| ≤ ε`, the Gaussian beta-gas density is at most a constant times `ε ^ β`
times the density of the centred product Gaussian law of variance `1 / c`. -/
theorem exists_gaussianBetaGas_density_le_mul_prod_gaussianPDF
    {M β : ℕ} {c : ℝ≥0} (hc : c ≠ 0) {i j : Fin M} (hij : i ≠ j)
    (Z : ℝ) : ∃ D : ℝ≥0, ∀ (ε : ℝ≥0) (x : Fin M → ℝ), |x i - x j| ≤ ε →
      ENNReal.ofReal (Z * Real.exp (-c * ∑ k, x k ^ 2) *
        ∏ k, ∏ l ∈ Finset.Ioi k, |x k - x l| ^ (β : ℝ)) ≤
          D * (ε : ℝ≥0∞) ^ β * ∏ k, gaussianPDF 0 c⁻¹ (x k) := by
  have hL := exp_mul_exp_le_mul_prod_gaussianPDFReal (ι := Fin M) hc (β * (M * M))
  generalize hD : (Real.exp ((β * (M * M) : ℝ) ^ 2 / (2 * c)) *
    √(2 * Real.pi * (c⁻¹ : ℝ≥0))) ^ Fintype.card (Fin M) = D at hL
  have hD0 : 0 ≤ D := hD ▸ by positivity
  refine ⟨(|Z| * D).toNNReal, fun ε x hx ↦ ?_⟩
  have hprod : ∏ k, gaussianPDF 0 c⁻¹ (x k) =
      ENNReal.ofReal (∏ k, gaussianPDFReal 0 c⁻¹ (x k)) := by
    simp_rw [gaussianPDF_def]
    exact (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _).symm
  rw [hprod, ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_pow ε.coe_nonneg, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ |Z| * Real.exp (-c * ∑ k, x k ^ 2) *
        ((ε : ℝ) ^ β * Real.exp (β * (M * M) * ∑ k, |x k|)) := by
        gcongr
        · exact le_abs_self Z
        · refine (prod_prod_abs_sub_rpow_le_mul_exp (Nat.cast_nonneg β) hij x).trans ?_
          rw [Real.rpow_natCast]
          gcongr
    _ = |Z| * (ε : ℝ) ^ β *
        (Real.exp (-c * ∑ k, x k ^ 2) * Real.exp (β * (M * M) * ∑ k, |x k|)) := by ring
    _ ≤ |Z| * (ε : ℝ) ^ β * (D * ∏ k, gaussianPDFReal 0 c⁻¹ (x k)) :=
        mul_le_mul_of_nonneg_left (hL x) (by positivity)
    _ = _ := by ring

end TauCeti.Probability
