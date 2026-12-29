/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Matrix.Invariance
public import TauCeti.Probability.MarkovChain.AsymptoticCovariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Example: an asymptotic covariance matrix

The chain on three states with transition matrix
`(1/2, 3/10, 1/5; 3/10, 1/2, 1/5; 1/10, 1/10, 4/5)` has the stationary law `(1/4, 1/4, 1/2)`. For
the function `f` whose coordinates are the indicator of the first state and the numbering `0, 1, 2`
of the states, the asymptotic covariance matrix is `(7/16, -15/16; -15/16, 39/16)`. The two
coordinates are negatively correlated along the chain.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

namespace TauCeti.Examples.AsymptoticCovariance

/-- The transition matrix of the example. -/
def matrix : Matrix (Fin 3) (Fin 3) ℝ≥0 :=
  !![1 / 2, 3 / 10, 1 / 5; 3 / 10, 1 / 2, 1 / 5; 1 / 10, 1 / 10, 4 / 5]

/-- The matrix is row-stochastic. -/
theorem matrix_mem_rowStochastic : matrix ∈ Matrix.rowStochastic ℝ≥0 (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ => by simp, fun i => ?_⟩
  fin_cases i <;> simp [matrix, Fin.sum_univ_three] <;> norm_num

/-- The Markov kernel with transition matrix `matrix`. -/
def chain : Kernel (Fin 3) (Fin 3) :=
  Matrix.rowStochastic.toKernel ⟨matrix, matrix_mem_rowStochastic⟩

/-- The kernel `chain` is Markov, since its matrix is row-stochastic. -/
instance : IsMarkovKernel chain := by
  unfold chain; infer_instance

/-- The transition probabilities of `chain` are the entries of `matrix`. -/
@[simp]
theorem chain_real (i j : Fin 3) : (chain i).real {j} = matrix i j := by
  simp [chain, measureReal_def]

/-- The stationary weights of `chain`. -/
def weights : Fin 3 → ℝ≥0 := ![1 / 4, 1 / 4, 1 / 2]

/-- The stationary weights sum to one. -/
theorem sum_weights : ∑ i, (weights i : ℝ≥0∞) = 1 := by
  norm_cast
  simp [weights, Fin.sum_univ_three]
  norm_num

/-- The stationary law of `chain`. -/
def stationary : Measure (Fin 3) :=
  (PMF.ofFintype (fun i => (weights i : ℝ≥0∞)) sum_weights).toMeasure

/-- The measure `stationary` has mass one, since the weights sum to one. -/
instance : IsProbabilityMeasure stationary := by
  unfold stationary; infer_instance

/-- The masses of `stationary` are the weights `weights`. -/
@[simp]
theorem stationary_real (i : Fin 3) : stationary.real {i} = weights i := by
  simp [stationary, measureReal_def, PMF.ofFintype_apply]

/-- The law `stationary` is invariant for `chain`. -/
theorem chain_invariant : chain.Invariant stationary := by
  rw [chain, stationary, Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  simp only [PMF.ofFintype_apply, ENNReal.toNNReal_coe]
  funext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, matrix, weights] <;>
    norm_num

/-- The matrix `1 - P + Π` is invertible. -/
theorem isUnit_one_sub_transitionMatrix_chain_add_stationaryMatrix :
    IsUnit (1 - chain.transitionMatrix + stationary.stationaryMatrix) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_three]
  simp [matrix, weights]
  norm_num

/-- An asymptotic variance of `chain`, from a solution `(a, b, 0)` of the Poisson equation. -/
theorem asymptoticVariance_chain {f : Fin 3 → ℝ} {a b : ℝ}
    (h₀ : a / 2 - 3 / 10 * b = f 0 - (f 0 / 4 + f 1 / 4 + f 2 / 2))
    (h₁ : b / 2 - 3 / 10 * a = f 1 - (f 0 / 4 + f 1 / 4 + f 2 / 2)) :
    chain.asymptoticVariance stationary f = (a ^ 2 - (a / 2 + 3 / 10 * b) ^ 2) / 4 +
      (b ^ 2 - (3 / 10 * a + b / 2) ^ 2) / 4 - ((a + b) / 10) ^ 2 / 2 := by
  have hg : ![a, b, 0] - chain.transitionMatrix *ᵥ ![a, b, 0] =
      f - fun _ => ∫ x, f x ∂stationary := by
    rw [integral_fintype Integrable.of_finite]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matrix, weights] <;>
      linarith
  rw [Kernel.asymptoticVariance_eq_of_sub_transitionMatrix_mulVec_eq chain_invariant
    isUnit_one_sub_transitionMatrix_chain_add_stationaryMatrix hg]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matrix, weights]
  ring

example : chain.asymptoticCovariance stationary
      (fun x => !₂[![(1 : ℝ), 0, 0] x, ![(0 : ℝ), 1, 2] x]) =
    !![7 / 16, -15 / 16; -15 / 16, 39 / 16] := by
  have h₁ : chain.asymptoticVariance stationary ![1, 0, 0] = 7 / 16 := by
    rw [asymptoticVariance_chain (a := 15 / 8) (b := 5 / 8)] <;> norm_num
  have h₂ : chain.asymptoticVariance stationary ![0, 1, 2] = 39 / 16 := by
    rw [asymptoticVariance_chain (a := -35 / 8) (b := -25 / 8)] <;> norm_num
  have h₁₂ : chain.asymptoticVariance stationary
      (fun x => ![(1 : ℝ), 0, 0] x + ![(0 : ℝ), 1, 2] x) = 1 := by
    rw [asymptoticVariance_chain (a := -5 / 2) (b := -5 / 2)] <;> norm_num
  have h : chain.asymptoticCovariance stationary
      (fun x => !₂[![(1 : ℝ), 0, 0] x, ![(0 : ℝ), 1, 2] x]) 0 1 = -15 / 16 := by
    simp only [Kernel.asymptoticCovariance_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [h₁₂, h₁, h₂]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using h₁
  · simpa using h
  · simpa using ((chain.isSymm_asymptoticCovariance stationary _).apply 0 1).trans h
  · simpa using h₂

end TauCeti.Examples.AsymptoticCovariance
