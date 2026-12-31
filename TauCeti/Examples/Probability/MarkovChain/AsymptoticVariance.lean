/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.Kernel.Matrix.Invariance
public import TauCeti.Probability.MarkovChain.Examples.TwoState.AsymptoticVariance
public import TauCeti.Probability.Process.Markov.Chain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Probability.MarkovChain.Primitive
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: asymptotic variances of finite Markov chains

Worked values of the asymptotic variance `ProbabilityTheory.Kernel.asymptoticVariance`, the
variance of the Gaussian limit in Gordin's central limit theorem for an irreducible finite chain,
computed through the Poisson formula `σ²(f) = ∑ₓ π {x} (g x ^ 2 - (P g x) ^ 2)` for a solution `g`
of the Poisson equation `g - P g = f - E_π f`.

* The two-state chain with `a = 1/3`, `b = 1/2` and `f` the indicator of `false` has asymptotic
  variance `a b (2 - a - b) / (a + b) ^ 3 = 42/125`. The Poisson formula gives this value for every
  solution `g + c` of the Poisson equation, not only for the solution `g` with `g true = 0`.
* For the switching chain `a = b = 1` and `f = (1, -1)`, the Poisson solution `g = (1/2, -1/2)` has
  `P g = -g`, and the asymptotic variance of every `f` is `0`. Indeed, from every initial law the
  path alternates almost surely, so the partial sums of `f` along it take only the values `-1`, `0`
  and `1`.
* A chain of period two: on four states `0, 1, 2, 3` with rows `(0, 0, 3/10, 7/10)`,
  `(0, 0, 3/5, 2/5)`, `(1/2, 1/2, 0, 0)` and `(1/5, 4/5, 0, 0)`, the sign vector `(1, 1, -1, -1)` is
  an eigenvector of `P` for the eigenvalue `-1`. The stationary law is
  `(19/109, 71/218, 27/109, 55/218)`, the matrix `1 - P + Π` is invertible nonetheless, and
  `f = (1, -2, 1/2, 3)` has `E_π f = 44/109`, Poisson solution
  `(0, -375/109, -177/109, -17/109)` and asymptotic variance `7552899/5180116 ≈ 1.458`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval
open scoped Matrix NNReal ENNReal

namespace TauCeti.Examples.AsymptoticVariance

/-! ### The two-state chain with `a = 1/3` and `b = 1/2` -/

/-- The switching probability `1/3`. -/
def third : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩

/-- The value of `third`. -/
theorem coe_third : (third : ℝ) = 1 / 3 := (rfl)

/-- For switching probabilities `1/3` and `1/2`, the asymptotic variance of the indicator of
`false` is `42/125`. -/
theorem twoStateChain_third_half_asymptoticVariance :
    (twoStateChain third half).asymptoticVariance (twoStateEquilibrium third half)
      (fun x => bif x then 0 else 1) = 42 / 125 := by
  rw [twoStateChain_asymptoticVariance, coe_third, coe_half]
  norm_num

-- The Poisson solution with `g true = 0` is `g = (6/5, 0)`. Every `g + c` solves the Poisson
-- equation too, and the Poisson formula `∑ₓ π {x} (g x ^ 2 - (P g x) ^ 2)` gives `42/125` for
-- each of them: the terms in `c` cancel because `g - P g` has `π`-mean zero.
example (c : ℝ) : ∑ x, (twoStateEquilibrium third half).real {x} *
    ((bif x then c else 6 / 5 + c) ^ 2 -
      ((twoStateChain third half).transitionMatrix *ᵥ fun y => bif y then c else 6 / 5 + c) x ^ 2) =
        42 / 125 := by
  simp [twoStateEquilibrium_real_false_of_add_ne_zero third half
    (by rw [coe_third, coe_half]; norm_num), coe_third, coe_half]
  ring

/-! ### The switching chain `a = b = 1` -/

-- For `f = (1, -1)`, the Poisson solution `g = (1/2, -1/2)` satisfies `P g = -g`, and
-- `g - P g = 2 g = f - E_π f` with `E_π f = 0`.
example : (twoStateChain 1 1).transitionMatrix *ᵥ (fun x => bif x then (-1 / 2 : ℝ) else 1 / 2) =
      -(fun x => bif x then -1 / 2 else 1 / 2) ∧
    ((fun x => bif x then (-1 / 2 : ℝ) else 1 / 2) -
        (twoStateChain 1 1).transitionMatrix *ᵥ fun x => bif x then -1 / 2 else 1 / 2) =
      (fun x => bif x then -1 else 1) -
        fun _ => ∫ x, (bif x then (-1 : ℝ) else 1) ∂twoStateEquilibrium 1 1 := by
  refine ⟨funext fun x => ?_, ?_⟩
  · cases x <;> norm_num
  · rw [integral_fintype Integrable.of_finite]
    funext x
    cases x <;> norm_num

-- The switching chain has asymptotic variance `0` for every `f`.
example (f : Bool → ℝ) :
    (twoStateChain 1 1).asymptoticVariance (twoStateEquilibrium 1 1) f = 0 := by
  rw [twoStateChain_asymptoticVariance]
  norm_num

-- From every initial law the switching chain alternates almost surely, so the partial sums of
-- `f = (1, -1)` along the path take only the values `-1`, `0` and `1`.
example (ν : Measure Bool) :
    ∀ᵐ ω ∂markovChainLaw ν (twoStateChain 1 1), ∀ n,
      ∑ j ∈ Finset.range n, (bif ω j then (-1 : ℝ) else 1) ∈ ({-1, 0, 1} : Set ℝ) := by
  -- The switching chain is the deterministic chain of `not`, whose path is the orbit of `ω 0`.
  have hκ : twoStateChain 1 1 = Kernel.deterministic (!·) (measurable_of_countable _) :=
    Kernel.ext fun x => by cases x <;> simp [bernoulliMeasure_def, Kernel.deterministic_apply]
  -- Along an orbit the sum is `0` at even times and `f (ω 0)` at odd times.
  have horbit (x : Bool) (n : ℕ) :
      ∑ j ∈ Finset.range n, (bif (!·)^[j] x then (-1 : ℝ) else 1) =
        if Even n then 0 else bif x then -1 else 1 := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [Function.iterate_succ_apply, ih, Function.iterate_zero, id, Nat.even_add_one]
      cases x <;> split_ifs <;> norm_num
  have hp : MeasurableSet {ω : ℕ → Bool |
      ∀ n, ∑ j ∈ Finset.range n, (bif ω j then (-1 : ℝ) else 1) ∈ ({-1, 0, 1} : Set ℝ)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => (Finset.measurable_sum _ fun j _ =>
      (measurable_of_countable fun b : Bool => bif b then (-1 : ℝ) else 1).comp
        (measurable_pi_apply j)) (Set.toFinite _).measurableSet
  simp only [hκ, Measure.markovChainLaw_deterministic]
  refine (ae_map_iff (measurable_of_countable (fun a n => (!·)^[n] a)).aemeasurable hp).2
    (ae_of_all _ fun x n => ?_)
  rw [horbit]
  cases x <;> split_ifs <;> simp

/-! ### A chain of period two on four states -/

/-- The transition matrix of a chain of period two on `Fin 4`: the states `0, 1` move only to
`2, 3` and back. -/
def periodicMatrix : Matrix (Fin 4) (Fin 4) ℝ≥0 :=
  !![0, 0, 3 / 10, 7 / 10; 0, 0, 3 / 5, 2 / 5; 1 / 2, 1 / 2, 0, 0; 1 / 5, 4 / 5, 0, 0]

/-- The matrix `periodicMatrix` is row-stochastic. -/
theorem periodicMatrix_mem_rowStochastic : periodicMatrix ∈ Matrix.rowStochastic ℝ≥0 (Fin 4) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ => by simp, fun i => ?_⟩
  fin_cases i <;> simp [periodicMatrix, Fin.sum_univ_four] <;> norm_num

/-- The Markov kernel with transition matrix `periodicMatrix`. -/
def periodicChain : Kernel (Fin 4) (Fin 4) :=
  Matrix.rowStochastic.toKernel ⟨periodicMatrix, periodicMatrix_mem_rowStochastic⟩

instance : IsMarkovKernel periodicChain := by
  unfold periodicChain; infer_instance

/-- The transition probabilities of `periodicChain` are the entries of `periodicMatrix`. -/
@[simp]
theorem periodicChain_real (i j : Fin 4) : (periodicChain i).real {j} = periodicMatrix i j := by
  simp [periodicChain, measureReal_def]

/-- The stationary weights of `periodicChain`. -/
def periodicWeights : Fin 4 → ℝ≥0 := ![19 / 109, 71 / 218, 27 / 109, 55 / 218]

/-- The stationary weights sum to one. -/
theorem sum_periodicWeights : ∑ i, (periodicWeights i : ℝ≥0∞) = 1 := by
  norm_cast
  simp [periodicWeights, Fin.sum_univ_four]
  norm_num

/-- The stationary law of `periodicChain`. -/
def periodicStationary : Measure (Fin 4) :=
  (PMF.ofFintype (fun i => (periodicWeights i : ℝ≥0∞)) sum_periodicWeights).toMeasure

instance : IsProbabilityMeasure periodicStationary := by
  unfold periodicStationary; infer_instance

/-- The masses of `periodicStationary` are the weights `periodicWeights`. -/
@[simp]
theorem periodicStationary_real (i : Fin 4) : periodicStationary.real {i} = periodicWeights i := by
  simp [periodicStationary, measureReal_def, PMF.ofFintype_apply]

/-- The law `periodicStationary` is invariant for `periodicChain`. -/
theorem periodicChain_invariant : periodicChain.Invariant periodicStationary := by
  rw [periodicChain, periodicStationary,
    Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  simp only [PMF.ofFintype_apply, ENNReal.toNNReal_coe]
  funext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, periodicMatrix,
    periodicWeights] <;> norm_num

-- The chain has period two: the sign vector `(1, 1, -1, -1)` of the two halves is an eigenvector
-- of the transition matrix for the eigenvalue `-1`.
example : periodicChain.transitionMatrix *ᵥ ![1, 1, -1, -1] = -![1, 1, -1, -1] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, periodicMatrix] <;> norm_num

/-- The chain of period two on four states is irreducible. -/
instance : Kernel.IsIrreducible Measure.count periodicChain := by
  -- Two states of the same half are joined in two steps, two states of different halves in one.
  refine Kernel.isIrreducible_count_iff_forall_reaches.2 fun i j ↦ (Kernel.reaches_def i j).2
    ⟨if (i < 2 ↔ j < 2) then 2 else 1, ?_⟩
  rw [← Kernel.transitionMatrix_pow_apply_pos_iff]
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_four, periodicMatrix] <;>
    norm_num

/-- Although the chain is periodic, the matrix `1 - P + Π` is invertible. -/
theorem isUnit_one_sub_transitionMatrix_periodicChain_add_stationaryMatrix :
    IsUnit (1 - periodicChain.transitionMatrix + periodicStationary.stationaryMatrix) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, periodicMatrix, periodicWeights,
    Matrix.one_apply, Fin.succAbove]
  norm_num

/-- The asymptotic variance of `f = (1, -2, 1/2, 3)` for the chain of period two is
`7552899/5180116`, which lies between `1.458` and `1.459`. -/
theorem periodicChain_asymptoticVariance :
    periodicChain.asymptoticVariance periodicStationary ![1, -2, 1 / 2, 3] =
      7552899 / 5180116 ∧
    7552899 / 5180116 ∈ Set.Ioo (1.458 : ℝ) 1.459 := by
  -- `E_π f = 44/109`, and `g = (0, -375/109, -177/109, -17/109)` solves the Poisson equation.
  have hg : ![0, -375 / 109, -177 / 109, -17 / 109] -
        periodicChain.transitionMatrix *ᵥ ![0, -375 / 109, -177 / 109, -17 / 109] =
      ![1, -2, 1 / 2, 3] - fun _ => ∫ x, ![(1 : ℝ), -2, 1 / 2, 3] x ∂periodicStationary := by
    rw [integral_fintype Integrable.of_finite]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, periodicMatrix,
      periodicWeights] <;> norm_num
  refine ⟨?_, by norm_num⟩
  rw [Kernel.asymptoticVariance_eq_of_sub_transitionMatrix_mulVec_eq periodicChain_invariant
    isUnit_one_sub_transitionMatrix_periodicChain_add_stationaryMatrix hg]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, periodicMatrix, periodicWeights]
  norm_num

end TauCeti.Examples.AsymptoticVariance
