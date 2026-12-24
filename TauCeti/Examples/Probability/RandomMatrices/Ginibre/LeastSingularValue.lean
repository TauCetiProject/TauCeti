/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.Ginibre.LeastSingularValue
import TauCeti.Analysis.Matrix.RowMajor.MinimalStretch
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.RandomMatrices.Ginibre.OperatorNorm

/-!
# Examples: the smallest singular value of small and square Gaussian matrices

Checks for the bound `√m - √n ≤ E s_min(G)` for an `m × n` matrix `G` of independent standard
Gaussians, `TauCeti.Probability.sqrt_sub_sqrt_le_integral_minimalStretch`.

* With one column, `s_min(G)` is the length of the column, so `E s_min(G)` is the mean length of a
  standard Gaussian vector of `ℝᵐ`: `√(2/π)` for `m = 1` and `√(π/2)` for `m = 2`.
* With no column the bound fails for `m ≥ 1`.
* With fewer rows than columns, `s_min(G) = 0`.
* For square matrices, `E s_min(G) ≤ E ‖G‖ ≤ 2√n`, and with twice as many rows as columns
  `E s_min(G) ≥ (√2 - 1)√n`.

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Section 7.3.
-/

public section

open EuclideanSpace MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.GinibreLeastSingularValue

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The expected smallest singular value of a Gaussian matrix with one column and `m` rows is the
mean length of a standard Gaussian vector of `ℝᵐ`. -/
theorem integral_minimalStretch_toMatrix_of_card_eq_one [DecidableEq n]
    (hn : Fintype.card n = 1) :
    ∫ x, (toMatrix x).toEuclideanLin.minimalStretch ∂stdGaussian (EuclideanSpace ℝ (m × n)) =
      ∫ h, ‖h‖ ∂stdGaussian (EuclideanSpace ℝ m) := by
  obtain ⟨inst⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hn
  simp only [minimalStretch_toMatrix_of_subsingleton, integral_norm_stdGaussian,
    finrank_euclideanSpace, Fintype.card_prod, hn, mul_one]

/-- For `m = n = 1`, `E s_min(G) = √(2/π)`. -/
example : ∫ x, (toMatrix x).toEuclideanLin.minimalStretch
    ∂stdGaussian (EuclideanSpace ℝ (Fin 1 × Fin 1)) = √(2 / Real.pi) := by
  have hΓ : Real.Gamma 2⁻¹ = √Real.pi := by simpa only [one_div] using Real.Gamma_one_half_eq
  rw [integral_minimalStretch_toMatrix_of_card_eq_one (by simp), integral_norm_stdGaussian]
  simp [hΓ]

/-- For `m = 2` and `n = 1`, `E s_min(G) = √(π/2)`. -/
example : ∫ x, (toMatrix x).toEuclideanLin.minimalStretch
    ∂stdGaussian (EuclideanSpace ℝ (Fin 2 × Fin 1)) = √(Real.pi / 2) := by
  have hΓ : Real.Gamma ((2 + 1) / 2) = √Real.pi / 2 := by
    rw [show (2 : ℝ) + 1 = 3 by norm_num, Real.Gamma_three_halves]
  have h2 : √2 * (√Real.pi / 2) = √Real.pi / √2 := by
    rw [mul_div_left_comm, Real.sqrt_div_self', mul_one_div]
  rw [integral_minimalStretch_toMatrix_of_card_eq_one (by simp), integral_norm_stdGaussian]
  simp [hΓ, h2]

/-- The hypothesis `n ≥ 1` is needed: without columns the bound fails as soon as `m ≥ 1`. -/
example [IsEmpty n] [Nonempty m] :
    ∫ x, (toMatrix x).toEuclideanLin.minimalStretch ∂stdGaussian (EuclideanSpace ℝ (m × n)) <
      √(Fintype.card m) - √(Fintype.card n) := by
  simp [Fintype.card_pos]

/-- A real or complex matrix with fewer rows than columns has smallest singular value `0`. -/
example {𝕜 : Type*} [RCLike 𝕜] [DecidableEq n] (h : Fintype.card m < Fintype.card n)
    (A : Matrix m n 𝕜) : A.toEuclideanLin.minimalStretch = 0 := by
  rw [LinearMap.minimalStretch_def, finrank_euclideanSpace]
  exact LinearMap.singularValues_of_finrank_le_right _
    (by simpa using Nat.le_sub_one_of_lt h)

open scoped Matrix.Norms.L2Operator in
/-- For an `n × n` Gaussian matrix, `E s_min(G) ≤ E ‖G‖ ≤ 2√n`. -/
example [DecidableEq n] :
    ∫ x, (toMatrix x).toEuclideanLin.minimalStretch ∂stdGaussian (EuclideanSpace ℝ (n × n)) ≤
        ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (n × n)) ∧
      ∫ x, ‖toMatrix x‖ ∂stdGaussian (EuclideanSpace ℝ (n × n)) ≤ 2 * √(Fintype.card n) := by
  refine ⟨integral_mono integrable_minimalStretch_toMatrix integrable_l2_opNorm_toMatrix
    fun x ↦ ?_, integral_l2_opNorm_toMatrix_le.trans_eq (two_mul _).symm⟩
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
  exact LinearMap.minimalStretch_le_norm _

/-- For a `2n × n` Gaussian matrix, `E s_min(G) ≥ (√2 - 1)√n`, also for `n = 0`. -/
example [DecidableEq n] :
    (√2 - 1) * √(Fintype.card n) ≤ ∫ x, (toMatrix x).toEuclideanLin.minimalStretch
      ∂stdGaussian (EuclideanSpace ℝ ((Fin 2 × n) × n)) := by
  cases isEmpty_or_nonempty n
  · simp
  · simpa [sub_mul] using sqrt_sub_sqrt_le_integral_minimalStretch (m := Fin 2 × n) (n := n)

end TauCeti.Examples.GinibreLeastSingularValue
