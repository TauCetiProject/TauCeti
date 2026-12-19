/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import TauCeti.Analysis.VectorCoefficients.VectorMatrixTransport
/-!
# Whole matrix error envelopes of the SAME full coefficient dictionary

Every error bound controls the entire original coefficient remainder. Complex
leading terms may cancel to a real grouped main term. Integrality and the exact
finite prefix remain independent obligations; arbitrary complex gauges do not
supply positivity. Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
-/
@[expose] public section
open scoped BigOperators
namespace TauCeti.VectorCoefficients

/-- The entire matrix-amplified remainder envelope at EVERY integer index. -/
noncomputable def matrixWholeError {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (E : ι → ℤ → ℝ) : κ → ℤ → ℝ := fun j n ↦ ∑ i, ‖A j i‖ * E i n

/-- The transformed coefficient minus its entire grouped main is EXACTLY all transformed
remainders. -/
theorem matrix_remainder_identity {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c m : ι → ℤ → ℂ) (j : κ) (n : ℤ) :
    matrixCoefficients A c j n - matrixCoefficients A m j n =
      ∑ i, A j i * (c i n - m i n) := by
  simp only [matrixCoefficients, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]

/-- Every nonzero entry contributes its WHOLE original remainder, including all cancellation
groups. -/
theorem matrix_whole_error_bound {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c m : ι → ℤ → ℂ) (E : ι → ℤ → ℝ) (j : κ) (n : ℤ)
    (he : ∀ i, A j i ≠ 0 → ‖c i n - m i n‖ ≤ E i n) :
    ‖matrixCoefficients A c j n - matrixCoefficients A m j n‖ ≤ matrixWholeError A E j n := by
  rw [matrix_remainder_identity]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases hz : A j i = 0
  · simp [hz]
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (he i hz) (norm_nonneg _)

/-- Exact reality of the grouped main preserves the SAME complete error bound. -/
theorem matrix_real_grouped_error_bound {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c m : ι → ℤ → ℂ) (E : ι → ℤ → ℝ) (j : κ) (n : ℤ) (R : ℝ)
    (hm : matrixCoefficients A m j n = (R : ℂ))
    (he : ∀ i, A j i ≠ 0 → ‖c i n - m i n‖ ≤ E i n) :
    ‖matrixCoefficients A c j n - (R : ℂ)‖ ≤ matrixWholeError A E j n := by
  rw [← hm]
  exact matrix_whole_error_bound A c m E j n he

/-- Exact coefficient integrality, the WHOLE grouped error and dominance give a natural witness. -/
theorem matrix_coefficient_natural_of_whole_error {ι κ : Type*} [Fintype ι]
    (A : Matrix κ ι ℂ) (c m : ι → ℤ → ℂ) (E : ι → ℤ → ℝ)
    (j : κ) (n : ℤ) (R : ℝ)
    (hi : ∃ z : ℤ, matrixCoefficients A c j n = (z : ℂ))
    (hm : matrixCoefficients A m j n = (R : ℂ))
    (he : ∀ i, A j i ≠ 0 → ‖c i n - m i n‖ ≤ E i n)
    (hd : matrixWholeError A E j n ≤ R) :
    ∃ a : ℕ, matrixCoefficients A c j n = (a : ℂ) :=
  coefficient_natural_of_integral_error _ R _ hi
    (matrix_real_grouped_error_bound A c m E j n R hm he) hd

/-- Zero grouped main and zero WHOLE error force exact cancellation of the transformed
coefficient. -/
theorem matrix_coefficient_zero_of_whole_error {ι κ : Type*} [Fintype ι]
    (A : Matrix κ ι ℂ) (c m : ι → ℤ → ℂ) (E : ι → ℤ → ℝ) (j : κ) (n : ℤ)
    (hm : matrixCoefficients A m j n = 0) (hE : matrixWholeError A E j n = 0)
    (he : ∀ i, A j i ≠ 0 → ‖c i n - m i n‖ ≤ E i n) :
    matrixCoefficients A c j n = 0 := by
  apply coefficient_eq_zero_of_zero_error
  have h := matrix_whole_error_bound A c m E j n he
  simpa only [hm, hE] using h

/-- All support, exact finite prefix, independent integer tail and whole remainders form ONE
certificate. -/
noncomputable def matrixWholeTailCertificate {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c m : ι → ℤ → ℂ) (E : ι → ℤ → ℝ) (L B : κ → ℤ) (R : κ → ℤ → ℝ)
    (hl : ∀ j i n, A j i ≠ 0 → n < L j → c i n = 0)
    (hp : ∀ j n, L j ≤ n → n ≤ B j → ∃ a : ℕ, matrixCoefficients A c j n = (a : ℂ))
    (hi : ∀ j n, B j < n → ∃ z : ℤ, matrixCoefficients A c j n = (z : ℂ))
    (hm : ∀ j n, B j < n → matrixCoefficients A m j n = (R j n : ℂ))
    (he : ∀ j i n, B j < n → A j i ≠ 0 → ‖c i n - m i n‖ ≤ E i n)
    (hd : ∀ j n, B j < n → matrixWholeError A E j n ≤ R j n) :
    VectorTailCertificate (matrixCoefficients A c) where
  lower := L
  cutoff := B
  main := R
  error := matrixWholeError A E
  below := by
    intro j n hn
    change (∑ i, A j i * c i n) = 0
    apply Finset.sum_eq_zero
    intro i _
    by_cases hz : A j i = 0
    · simp [hz]
    · rw [hl j i n hz hn, mul_zero]
  finitePrefix := hp
  tailIntegral := hi
  tailError := by
    intro j n hn
    exact matrix_real_grouped_error_bound A c m E j n (R j n) (hm j n hn)
      (fun i hz ↦ he j i n hn hz)
  tailDominance := hd

/-- The quantified WHOLE matrix envelope proves natural coefficients of the SAME transformed
FULL expansion. -/
theorem FixedVectorExpansion.matrixTransport_natural_of_whole_certificate
    {X ι κ : Type*} [Fintype ι] {F : X → ι → ℂ} {wave : ℂ → X → ℂ}
    (s : FixedVectorExpansion F wave) (A : Matrix κ ι ℂ) (beta : κ → ℂ)
    (hcompat : ∀ j i, A j i ≠ 0 → s.exponent i = beta j)
    (m : ι → ℤ → ℂ) (E : ι → ℤ → ℝ) (L B : κ → ℤ) (R : κ → ℤ → ℝ)
    (hl : ∀ j i n, A j i ≠ 0 → n < L j → s.coeff i n = 0)
    (hp : ∀ j n, L j ≤ n → n ≤ B j →
      ∃ a : ℕ, matrixCoefficients A s.coeff j n = (a : ℂ))
    (hi : ∀ j n, B j < n → ∃ z : ℤ, matrixCoefficients A s.coeff j n = (z : ℂ))
    (hm : ∀ j n, B j < n → matrixCoefficients A m j n = (R j n : ℂ))
    (he : ∀ j i n, B j < n → A j i ≠ 0 → ‖s.coeff i n - m i n‖ ≤ E i n)
    (hd : ∀ j n, B j < n → matrixWholeError A E j n ≤ R j n) :
    ∀ j n, ∃ a : ℕ, (s.matrixTransport A beta hcompat).coeff j n = (a : ℂ) :=
  (matrixWholeTailCertificate A s.coeff m E L B R hl hp hi hm he hd).all_natural

/-- An explicitly integer-valued matrix supplies the independent integral tail from ALL original
integers. -/
theorem matrix_integral_tail_of_integer_matrix {ι κ : Type*} [Fintype ι]
    (A : Matrix κ ι ℂ) (c : ι → ℤ → ℂ) (B : κ → ℤ)
    (hA : ∀ j i, ∃ z : ℤ, A j i = (z : ℂ))
    (hc : ∀ i n, ∃ z : ℤ, c i n = (z : ℂ)) :
    ∀ j n, B j < n → ∃ z : ℤ, matrixCoefficients A c j n = (z : ℂ) := by
  intro j n _
  exact matrixCoefficients_all_integral A c hA hc j n

end TauCeti.VectorCoefficients
