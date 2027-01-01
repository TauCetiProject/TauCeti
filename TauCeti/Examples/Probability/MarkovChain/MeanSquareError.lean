/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.Kernel.Matrix.Invariance
public import TauCeti.Probability.MarkovChain.PoissonEquation.MeanSquareError
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.PoissonEquation.Mixing

/-!
# Examples: the mean-square error of ergodic averages after a burn-in

* The bound `ProbabilityTheory.Kernel.Invariant.integral_sum_sub_sq_le` with the Poisson solution
  `Z f`, whose oscillation is at most `2 T c` when `f` has oscillation at most `c`: no solution of
  the Poisson equation appears in the statement.
* The hypothesis `t_mix(1/4) ≤ T` cannot be dropped, not even at `T = 0`. On the states `0, 1, 2`
  let `0` move to `1` or `2` with probability `1/2` each, and let `1` and `2` exchange. The law
  `(0, 1/2, 1/2)` is stationary, `g = (1/2, 1/2, -1/2)` solves the Poisson equation for
  `f = (1/2, 1, -1)` with `E_π f = 0` and has oscillation `1`, and `σ²(f) = 0`. Started at `0`, the
  sum of the first two terms has second moment `5/4`, above the value `1` of the bound at `T = 0`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix NNReal ENNReal

namespace TauCeti.Examples.MeanSquareError

-- The mean-square error for a function of oscillation at most `c`, through the solution `Z f`.
example {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] {π ν : Measure S} [IsProbabilityMeasure π]
    [IsProbabilityMeasure ν] (hπ : κ.Invariant π) {T : ℕ} (hT : κ.mixingTime π (1 / 4) ≤ T)
    {f : S → ℝ} {c : ℝ} (hf : ∀ x y, |f x - f y| ≤ c) (B n : ℕ) :
    ∫ ω, (∑ j ∈ range n, (f (ω (B + j)) - ∫ y, f y ∂π)) ^ 2 ∂markovChainLaw ν κ ≤
      (√(n * κ.asymptoticVariance π f + T * (2 * T * c) ^ 2 / (2 * 2 ^ (B / T))) +
        2 * T * c) ^ 2 := by
  obtain ⟨-, -, hg, -, hc, -⟩ := κ.fundamentalMatrix_of_mixingTime_le π hπ hT f hf
  exact hπ.integral_sum_sub_sq_le hT ν hg hc B n

/-! ### The hypothesis on the mixing time -/

/-- The transition matrix of the chain that leaves `0` for `1` or `2` and then exchanges these. -/
def exitMatrix : Matrix (Fin 3) (Fin 3) ℝ≥0 := !![0, 1 / 2, 1 / 2; 0, 0, 1; 0, 1, 0]

/-- The entries of `exitMatrix`. -/
theorem exitMatrix_apply (i j : Fin 3) :
    exitMatrix i j = !![0, 1 / 2, 1 / 2; 0, 0, 1; 0, 1, 0] i j := (rfl)

/-- The matrix `exitMatrix` is row-stochastic. -/
theorem exitMatrix_mem_rowStochastic : exitMatrix ∈ Matrix.rowStochastic ℝ≥0 (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ => by simp, fun i => ?_⟩
  fin_cases i <;> simp [exitMatrix, Fin.sum_univ_three]
  norm_num

/-- The Markov kernel with transition matrix `exitMatrix`. -/
def exitChain : Kernel (Fin 3) (Fin 3) :=
  Matrix.rowStochastic.toKernel ⟨exitMatrix, exitMatrix_mem_rowStochastic⟩

/-- The kernel `exitChain` is Markov, since `exitMatrix` is row-stochastic. -/
instance : IsMarkovKernel exitChain := by
  unfold exitChain; infer_instance

/-- The transition probabilities of `exitChain` are the entries of `exitMatrix`. -/
@[simp]
theorem exitChain_real (i j : Fin 3) : (exitChain i).real {j} = exitMatrix i j := by
  simp [exitChain, measureReal_def]

/-- The row `exitChain 0`, the uniform law on `{1, 2}`, is invariant for `exitChain`. -/
theorem exitChain_invariant : exitChain.Invariant (exitChain 0) := by
  rw [Kernel.invariant_iff_vecMul_transitionMatrix]
  funext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, exitMatrix]

/-- Although the chain is periodic on `{1, 2}`, the matrix `1 - P + Π` is invertible. -/
theorem isUnit_one_sub_transitionMatrix_exitChain_add_stationaryMatrix :
    IsUnit (1 - exitChain.transitionMatrix + (exitChain 0).stationaryMatrix) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_three]
  simp [exitMatrix]
  norm_num

/-- The function `f = (1/2, 1, -1)` has mean zero under the law `exitChain 0`. -/
theorem integral_exitChain_zero : ∫ x, ![(1 / 2 : ℝ), 1, -1] x ∂exitChain 0 = 0 := by
  rw [integral_fintype Integrable.of_finite]
  simp [Fin.sum_univ_three, exitMatrix]

/-- The function `g = (1/2, 1/2, -1/2)` solves the Poisson equation for `f = (1/2, 1, -1)`. -/
theorem exitChain_poisson (x : Fin 3) :
    ![(1 / 2 : ℝ), 1 / 2, -1 / 2] x -
        (exitChain.transitionMatrix *ᵥ ![1 / 2, 1 / 2, -1 / 2]) x =
      ![1 / 2, 1, -1] x - ∫ y, ![(1 / 2 : ℝ), 1, -1] y ∂exitChain 0 := by
  rw [integral_exitChain_zero]
  fin_cases x <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, exitMatrix] <;> norm_num

-- All hypotheses of the bound at `T = 0`, `B = 0` and `n = 2` hold except the one on the mixing
-- time, and its conclusion fails: the bound is `1` and the second moment is `5/4`.
example : (∀ x y, |![(1 / 2 : ℝ), 1 / 2, -1 / 2] x - ![1 / 2, 1 / 2, -1 / 2] y| ≤ 1) ∧
    (√((2 : ℕ) * exitChain.asymptoticVariance (exitChain 0) ![1 / 2, 1, -1] +
      (0 : ℕ) * 1 ^ 2 / (2 * 2 ^ (0 / 0))) + 1) ^ 2 = 1 ∧
    ∫ ω, (∑ j ∈ range 2, (![1 / 2, 1, -1] (ω (0 + j)) -
      ∫ y, ![(1 / 2 : ℝ), 1, -1] y ∂exitChain 0)) ^ 2
        ∂markovChainLaw (Measure.dirac 0) exitChain = 5 / 4 := by
  refine ⟨fun x y => ?_, ?_, ?_⟩
  · fin_cases x <;> fin_cases y <;> norm_num [abs_le]
  · rw [Kernel.asymptoticVariance_eq_of_sub_transitionMatrix_mulVec_eq exitChain_invariant
      isUnit_one_sub_transitionMatrix_exitChain_add_stationaryMatrix (funext exitChain_poisson)]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, exitMatrix]
    norm_num
  · simp only [integral_exitChain_zero, sum_range_succ, sum_range_zero, zero_add, sub_zero]
    rw [integral_comp_eval_zero_eval_one_markovChainLaw_dirac exitChain 0
      (F := fun x y => (![(1 / 2 : ℝ), 1, -1] x + ![(1 / 2 : ℝ), 1, -1] y) ^ 2)
      (measurable_of_finite _), integral_fintype Integrable.of_finite]
    simp [Fin.sum_univ_three, exitMatrix]
    norm_num

end TauCeti.Examples.MeanSquareError
