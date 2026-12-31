/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Matrix.Invariance
public import TauCeti.Probability.MarkovChain.Examples.Cycle
public import TauCeti.Probability.MarkovChain.RegenerativeVariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Probability.MarkovChain.Primitive

/-!
# Examples: when the regenerative variance vanishes

The regenerative variance of a function `f` vanishes exactly when `f - ∫ f ∂π` is a coboundary along
the transitions: `f y - ∫ f ∂π = u y - u z` whenever the chain can step from `y` to `z`
(`ProbabilityTheory.Kernel.Invariant.regenerativeVariance_eq_zero_iff`). Two finite chains
illustrate this.

* The chain on `{0, 1, 2}` with steps `0 → 1 → 2` and from `2` to `0` or `1` with probability `1/2`
  each is irreducible and aperiodic, with invariant law `(1/5, 2/5, 2/5)`. For every `f` the
  regenerative variance is `2 (2 f 0 - f 1 - f 2) ^ 2 / 125`
  (`regenerativeVariance_coboundaryChain`). It is `8/125` for the indicator of `0`, and it vanishes
  for `f = (0, 1, -1)`, which is not constant. For that `f` the function `u = (0, 0, -1)` is the
  first-entrance solution of the Poisson equation at `0`
  (`poissonSolution_coboundaryChain_zero`), and almost surely
  `∑_{k < n} f (X k) = u (X 0) - u (X n)` for all `n` (`ae_sum_range_coboundaryChain`), so the sums
  stay bounded.
* For the deterministic cycle on `n` states every `f` has regenerative variance `0`
  (`regenerativeVariance_cycleKernel`): the only excursion is the whole cycle.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Exercise 5.6.6, for the variance of the sums over excursions.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix NNReal ENNReal

namespace TauCeti.Examples.CoboundaryChain

/-! ### The chain -/

/-- The transition matrix with steps `0 → 1 → 2` and a fair choice between `0` and `1` from `2`. -/
def coboundaryMatrix : Matrix (Fin 3) (Fin 3) ℝ≥0 :=
  !![0, 1, 0; 0, 0, 1; 1 / 2, 1 / 2, 0]

/-- The matrix `coboundaryMatrix` is row-stochastic. -/
theorem coboundaryMatrix_mem_rowStochastic :
    coboundaryMatrix ∈ Matrix.rowStochastic ℝ≥0 (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ => by simp, fun i => ?_⟩
  fin_cases i <;> simp [coboundaryMatrix, Fin.sum_univ_three, ← two_mul]

/-- The chain on `{0, 1, 2}` with transition matrix `coboundaryMatrix`. -/
def coboundaryChain : Kernel (Fin 3) (Fin 3) :=
  Matrix.rowStochastic.toKernel ⟨coboundaryMatrix, coboundaryMatrix_mem_rowStochastic⟩

instance : IsMarkovKernel coboundaryChain := by
  unfold coboundaryChain; infer_instance

/-- The real transition probabilities of `coboundaryChain` are the entries of
`coboundaryMatrix`. -/
@[simp]
theorem coboundaryChain_real_singleton (i j : Fin 3) :
    (coboundaryChain i).real {j} = coboundaryMatrix i j := by
  simp [coboundaryChain, measureReal_def]

/-- The stationary weights `(1/5, 2/5, 2/5)`. -/
def coboundaryWeights : Fin 3 → ℝ≥0 := ![1 / 5, 2 / 5, 2 / 5]

/-- The stationary weights sum to one. -/
theorem sum_coboundaryWeights : ∑ i, (coboundaryWeights i : ℝ≥0∞) = 1 := by
  norm_cast
  simp [coboundaryWeights, Fin.sum_univ_three]
  norm_num

/-- The stationary law `(1/5, 2/5, 2/5)` of `coboundaryChain`. -/
def coboundaryStationary : Measure (Fin 3) :=
  (PMF.ofFintype (fun i => (coboundaryWeights i : ℝ≥0∞)) sum_coboundaryWeights).toMeasure

instance : IsProbabilityMeasure coboundaryStationary := by
  unfold coboundaryStationary; infer_instance

/-- The masses of `coboundaryStationary` are the weights `coboundaryWeights`. -/
@[simp]
theorem coboundaryStationary_real_singleton (i : Fin 3) :
    coboundaryStationary.real {i} = coboundaryWeights i := by
  simp [coboundaryStationary, measureReal_def, PMF.ofFintype_apply]

/-- The law `coboundaryStationary` is invariant for `coboundaryChain`. -/
theorem invariant_coboundaryChain : coboundaryChain.Invariant coboundaryStationary := by
  rw [coboundaryChain, coboundaryStationary,
    Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  simp only [PMF.ofFintype_apply, ENNReal.toNNReal_coe]
  funext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, coboundaryMatrix,
    coboundaryWeights] <;> norm_num

/-- Integrals against a row of `coboundaryChain`. -/
theorem integral_coboundaryChain (f : Fin 3 → ℝ) (i : Fin 3) :
    ∫ j, f j ∂coboundaryChain i = ![f 1, f 2, (f 0 + f 1) / 2] i := by
  rw [integral_fintype .of_finite]
  fin_cases i <;> simp [Fin.sum_univ_three, coboundaryMatrix]
  ring

/-- Integrals against the stationary law of `coboundaryChain`. -/
theorem integral_coboundaryStationary (f : Fin 3 → ℝ) :
    ∫ i, f i ∂coboundaryStationary = (f 0 + 2 * f 1 + 2 * f 2) / 5 := by
  rw [integral_fintype .of_finite]
  simp [Fin.sum_univ_three, coboundaryWeights]
  ring

/-- The chain `coboundaryChain` is irreducible. -/
instance : Kernel.IsIrreducible Measure.count coboundaryChain := by
  -- Every state reaches every state in one, two or three steps.
  refine Kernel.isIrreducible_count_iff_forall_reaches.2 fun i j => (Kernel.reaches_def i j).2
    ⟨!![3, 1, 2; 2, 2, 1; 1, 1, 2] i j, ?_⟩
  rw [← Kernel.transitionMatrix_pow_apply_pos_iff]
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, coboundaryMatrix]

/-- The chain `coboundaryChain` is aperiodic: it can return to `1` in two steps and in three. -/
theorem isAperiodic_coboundaryChain : coboundaryChain.IsAperiodic := by
  have h2 : 0 < (coboundaryChain ^ 2) 1 {1} := by
    rw [← Kernel.transitionMatrix_pow_apply_pos_iff]
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, coboundaryMatrix]
  have h3 : 0 < (coboundaryChain ^ 3) 1 {1} := by
    rw [← Kernel.transitionMatrix_pow_apply_pos_iff]
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, coboundaryMatrix]
  have hd2 := Kernel.period_dvd_of_mem_returnLengths (Kernel.mem_returnLengths.2 ⟨two_pos, h2⟩)
  have hd3 := Kernel.period_dvd_of_mem_returnLengths (Kernel.mem_returnLengths.2 ⟨three_pos, h3⟩)
  exact (Kernel.isAperiodic_iff_period_eq_one 1).2
    (Nat.dvd_one.1 ((Nat.dvd_add_right hd2).1 hd3))

/-! ### The Poisson equation and the regenerative variance -/

/-- **The first-entrance solution of the Poisson equation of `coboundaryChain`.** At the reference
state `x` its value at `y` is `h y - h x`, where `h` is the solution that vanishes at `0`. -/
theorem poissonSolution_coboundaryChain (f : Fin 3 → ℝ) (x y : Fin 3) :
    coboundaryChain.poissonSolution coboundaryStationary f x y =
      (![0, 2 * (f 1 + f 2 - 2 * f 0), 4 * f 2 - 3 * f 0 - f 1] y -
        ![0, 2 * (f 1 + f 2 - 2 * f 0), 4 * f 2 - 3 * f 0 - f 1] x) / 5 := by
  -- The solution vanishes at `x`, and the Poisson equation gives its other two values.
  have hx := coboundaryChain.poissonSolution_self coboundaryStationary f x
  have h := invariant_coboundaryChain.poissonSolution_sub_integral (f := f) .of_finite x
  generalize coboundaryChain.poissonSolution coboundaryStationary f x = s at hx h ⊢
  have h0 := h 0
  have h1 := h 1
  simp [integral_coboundaryChain, integral_coboundaryStationary] at h0 h1
  suffices s y - s x = _ by rwa [hx, sub_zero] at this
  fin_cases x <;> fin_cases y <;> simp <;> linarith only [h0, h1]

/-- **The regenerative variance of `coboundaryChain`.** For every `f`, and from each of the three
reference states, it is `2 (2 f 0 - f 1 - f 2) ^ 2 / 125`. -/
theorem regenerativeVariance_coboundaryChain (f : Fin 3 → ℝ) (x : Fin 3) :
    coboundaryChain.regenerativeVariance coboundaryStationary f x =
      2 * (2 * f 0 - f 1 - f 2) ^ 2 / 125 := by
  rw [invariant_coboundaryChain.regenerativeVariance_eq_integral_sq_sub_sq
    ((coboundaryChain.isRecurrent_of_finite x).memLp_two_cycleSum_of_finite_support
      (Set.toFinite _))]
  simp only [integral_coboundaryStationary, integral_coboundaryChain,
    poissonSolution_coboundaryChain]
  fin_cases x <;> simp <;> ring

-- The indicator of `0` has regenerative variance `8/125`.
example (x : Fin 3) :
    coboundaryChain.regenerativeVariance coboundaryStationary (({0} : Set (Fin 3)).indicator 1) x =
      8 / 125 := by
  simp [regenerativeVariance_coboundaryChain]
  norm_num

/-- The regenerative variance of `(0, 1, -1)` vanishes, although this function is not constant. -/
theorem regenerativeVariance_coboundaryChain_eq_zero (x : Fin 3) :
    coboundaryChain.regenerativeVariance coboundaryStationary ![0, 1, -1] x = 0 := by
  simp [regenerativeVariance_coboundaryChain]

/-- For `f = (0, 1, -1)` the first-entrance solution at `0` is `u = (0, 0, -1)`. -/
theorem poissonSolution_coboundaryChain_zero :
    coboundaryChain.poissonSolution coboundaryStationary (![0, 1, -1] : Fin 3 → ℝ) 0 =
      ![0, 0, -1] := by
  funext y
  rw [poissonSolution_coboundaryChain]
  fin_cases y <;> simp
  norm_num

/-- **Sums that stay bounded.** From every initial measure, almost surely, for all `n`, the sum of
`f = (0, 1, -1)` over the first `n` states is `u (X 0) - u (X n)` for `u = (0, 0, -1)`. -/
theorem ae_sum_range_coboundaryChain (ν : Measure (Fin 3)) :
    ∀ᵐ w ∂markovChainLaw ν coboundaryChain, ∀ n,
      ∑ k ∈ Finset.range n, (![0, 1, -1] : Fin 3 → ℝ) (w k) =
        (![0, 0, -1] : Fin 3 → ℝ) (w 0) - (![0, 0, -1] : Fin 3 → ℝ) (w n) := by
  have h := invariant_coboundaryChain.ae_sum_range_sub_eq_of_regenerativeVariance_eq_zero
    ((coboundaryChain.isRecurrent_of_finite 0).memLp_two_cycleSum_of_finite_support
      (Set.toFinite _)) (regenerativeVariance_coboundaryChain_eq_zero 0) ν
  simpa [poissonSolution_coboundaryChain_zero, integral_coboundaryStationary] using h

/-! ### The deterministic cycle -/

/-- **On a deterministic cycle every regenerative variance vanishes.** For the chain
`0 → 1 → ⋯ → n - 1 → 0`, every `f` and every reference state. -/
theorem regenerativeVariance_cycleKernel {n : ℕ} [NeZero n] (f : Fin n → ℝ) (x : Fin n) :
    (cycleKernel n).regenerativeVariance (uniformOn Set.univ) f x = 0 := by
  have hπ := cycleKernel_invariant_uniformOn n
  rw [hπ.regenerativeVariance_eq_integral_sq_sub_sq
    (((cycleKernel n).isRecurrent_of_finite x).memLp_two_cycleSum_of_finite_support
      (Set.toFinite _)), integral_sub .of_finite .of_finite, sub_eq_zero]
  -- Averaging over a row is evaluation at the next state, so it commutes with squaring.
  rw [← hπ.integral_integral .of_finite]
  simp

end TauCeti.Examples.CoboundaryChain
