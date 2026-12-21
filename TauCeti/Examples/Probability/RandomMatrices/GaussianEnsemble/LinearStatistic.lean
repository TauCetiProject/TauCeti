/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LinearStatistic.CentralLimit
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Examples: fluctuations of the first linear statistics of the GOE and GUE

Checks for `TauCeti.Probability.gaussianEnsemble_linear_statistic_clt`, for the Gaussian ensembles
`Hₙ` of dimension `n + 1` with `β ∈ {1, 2}`.

* For `f(x) = x` the limiting variance is `2 / β`, which is the variance of `tr Hₙ` for every `n`:
  `f(2 cos θ) = 2 cos θ`.
* For `f(x) = x²` the limiting variance is `4 / β`: `f(2 cos θ) = 2 + 2 cos 2θ`.
* For a constant `f` the centred statistic vanishes identically, and the limiting variance is `0`.
-/

open Filter MeasureTheory Polynomial ProbabilityTheory Real TauCeti TauCeti.Probability

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {G : ∀ n : ℕ, Ω n → Fin (n + 1) × Fin (n + 1) → ℝ}

/-- The centred trace converges in distribution to the centred normal law of variance `2 / β`. -/
example (β : ℕ) (hβ : β = 1 ∨ β = 2)
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) :
    TendstoInDistribution
      (fun n ω ↦ ∑ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i -
        ∫ ω', ∑ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω')).eigenvalues i ∂P n)
      atTop id P (gaussianReal 0 (2 / β : ℝ).toNNReal) := by
  have h := gaussianEnsemble_linear_statistic_clt β hβ X P G hG
  have hI : ∫ θ in (0 : ℝ)..π, 2 * cos θ * cos θ = π := by
    have h1 := integral_cos_int_mul_sq (k := 1) one_ne_zero
    simp only [Int.cast_one, one_mul] at h1
    simp only [mul_assoc, ← sq, intervalIntegral.integral_const_mul, h1]
    ring
  simp only [eval_X, natDegree_X, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul,
    hI, div_mul_cancel₀ _ pi_ne_zero] at h
  convert h using 3
  ring

/-- The centred trace of the square converges in distribution to the centred normal law of variance
`4 / β`. -/
example (β : ℕ) (hβ : β = 1 ∨ β = 2)
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) :
    TendstoInDistribution
      (fun n ω ↦ ∑ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i ^ 2 -
        ∫ ω', ∑ i, (isHermitian_gaussianEnsemble β (n + 1) (G n ω')).eigenvalues i ^ 2 ∂P n)
      atTop id P (gaussianReal 0 (4 / β : ℝ).toNNReal) := by
  have h := gaussianEnsemble_linear_statistic_clt β hβ (X ^ 2) P G hG
  have hcos (k : ℤ) := integral_cos_int_mul k
  have hI1 : ∫ θ in (0 : ℝ)..π, (2 * cos θ) ^ 2 * cos (1 * θ) = 0 := by
    have h (θ : ℝ) : (2 * cos θ) ^ 2 * cos (1 * θ) =
        3 * cos ((1 : ℤ) * θ) + cos ((3 : ℤ) * θ) := by
      push_cast
      rw [cos_three_mul, one_mul]
      ring
    simp only [h]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      hcos, hcos]
    simp
  have hI2 : ∫ θ in (0 : ℝ)..π, (2 * cos θ) ^ 2 * cos (2 * θ) = π := by
    have h (θ : ℝ) : (2 * cos θ) ^ 2 * cos (2 * θ) =
        2 * cos ((2 : ℤ) * θ) + 2 * cos ((2 : ℤ) * θ) ^ 2 := by
      push_cast
      rw [cos_two_mul]
      ring
    simp only [h]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hcos, integral_cos_int_mul_sq two_ne_zero,
      ite_eq_right two_ne_zero]
    ring
  simp only [eval_pow, eval_X, natDegree_X_pow, Finset.sum_Icc_succ_top one_le_two,
    Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat, hI1,
    hI2, div_mul_cancel₀ _ pi_ne_zero] at h
  convert h using 3
  ring

/-- For a constant polynomial the centred statistic vanishes identically. -/
example (β : ℕ) (c : ℝ) (n : ℕ) (ω : Ω n) :
    ∑ i, (C c).eval ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i) -
      ∫ ω', ∑ i, (C c).eval
        ((isHermitian_gaussianEnsemble β (n + 1) (G n ω')).eigenvalues i) ∂P n = 0 := by
  simp

/-- For a constant polynomial the limiting law is the Dirac mass at `0`. -/
example (β : ℕ) (hβ : β = 1 ∨ β = 2) (c : ℝ)
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) :
    TendstoInDistribution
      (fun n ω ↦
        ∑ i, (C c).eval ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues i) -
          ∫ ω', ∑ i, (C c).eval
            ((isHermitian_gaussianEnsemble β (n + 1) (G n ω')).eigenvalues i) ∂P n)
      atTop id P (gaussianReal 0 0) := by
  simpa only [natDegree_C, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, mul_zero,
    toNNReal_zero] using gaussianEnsemble_linear_statistic_clt β hβ (C c) P G hG
