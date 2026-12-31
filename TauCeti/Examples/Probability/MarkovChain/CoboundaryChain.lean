/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.MarkovChain.WeakLumpability
public import TauCeti.Probability.Kernel.Matrix.Invariance
public import TauCeti.Probability.MarkovChain.RegenerativeVariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Probability.MarkovChain.Primitive

/-!
# Example: a nonconstant function with regenerative variance zero

The regenerative variance of a function `f` vanishes exactly when `f - ∫ f ∂π` is a coboundary along
the transitions: `f y - ∫ f ∂π = u y - u z` whenever the chain can step from `y` to `z`
(`ProbabilityTheory.Kernel.Invariant.regenerativeVariance_eq_zero_iff`). The chain on `{0, 1, 2}`
with steps `0 → 1 → 2`, and from `2` to `0` or `1` with probability `1/2` each, illustrates this. It
is irreducible and aperiodic, with invariant law `(1/5, 2/5, 2/5)`, which is also the law
`TauCeti.Examples.WeakLumpability.irreversibleLaw` of another example, reused here.

* For every `f` the regenerative variance is `2 (2 f 0 - f 1 - f 2) ^ 2 / 125`
  (`regenerativeVariance_coboundaryChain`), which is `8/125` for the indicator of `0`.
* It vanishes for `f = (0, 1, -1)`, which is not constant. For that `f` the function
  `u = (0, 0, -1)` is the first-entrance solution of the Poisson equation at `0`
  (`poissonSolution_coboundaryChain_zero`), and almost surely
  `∑_{k < n} f (X k) = u (X 0) - u (X n)` for all `n` (`ae_sum_range_coboundaryChain`), so the sums
  stay bounded.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Exercise 5.6.6, for the variance of the sums over excursions.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix NNReal

namespace TauCeti.Examples.CoboundaryChain

open WeakLumpability (irreversibleLaw irreversibleLaw_singleton irreversibleWeights_apply
  integral_irreversibleLaw)

/-! ### The chain -/

/-- The transition matrix with steps `0 → 1 → 2` and a fair choice between `0` and `1` from `2`. -/
def coboundaryMatrix : Matrix (Fin 3) (Fin 3) ℝ≥0 :=
  !![0, 1, 0; 0, 0, 1; 1 / 2, 1 / 2, 0]

/-- The entries of `coboundaryMatrix`. -/
theorem coboundaryMatrix_apply (i j : Fin 3) :
    coboundaryMatrix i j = !![0, 1, 0; 0, 0, 1; 1 / 2, 1 / 2, 0] i j :=
  (rfl)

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

/-- The law `(1/5, 2/5, 2/5)`, which is also the stationary law of the chain
`TauCeti.Examples.WeakLumpability.irreversibleChain`, is invariant for `coboundaryChain`. -/
theorem invariant_coboundaryChain : coboundaryChain.Invariant irreversibleLaw := by
  rw [coboundaryChain, Matrix.rowStochastic.invariant_toKernel_iff_vecMul]
  simp only [irreversibleLaw_singleton, ENNReal.toNNReal_coe]
  funext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, coboundaryMatrix,
    irreversibleWeights_apply] <;> norm_num

/-- Integrals against a row of `coboundaryChain`. -/
theorem integral_coboundaryChain (f : Fin 3 → ℝ) (i : Fin 3) :
    ∫ j, f j ∂coboundaryChain i = ![f 1, f 2, (f 0 + f 1) / 2] i := by
  rw [integral_fintype .of_finite]
  fin_cases i <;> simp [Fin.sum_univ_three, coboundaryMatrix]
  ring

/-- From every state `coboundaryChain` can be at every state after five steps. -/
private theorem isPrimitive_transitionMatrix_coboundaryChain :
    coboundaryChain.transitionMatrix.IsPrimitive := by
  refine Kernel.isPrimitive_transitionMatrix_iff_exists_pos_pow.2 ⟨5, by norm_num, fun i j => ?_⟩
  rw [← Kernel.transitionMatrix_pow_apply_pos_iff]
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, coboundaryMatrix]

/-- The chain `coboundaryChain` is irreducible. -/
instance : Kernel.IsIrreducible Measure.count coboundaryChain :=
  (Kernel.isPrimitive_transitionMatrix_iff.1 isPrimitive_transitionMatrix_coboundaryChain).1

/-- The chain `coboundaryChain` is aperiodic. -/
theorem isAperiodic_coboundaryChain : coboundaryChain.IsAperiodic :=
  (Kernel.isPrimitive_transitionMatrix_iff.1 isPrimitive_transitionMatrix_coboundaryChain).2

/-! ### The Poisson equation and the regenerative variance -/

/-- **The first-entrance solution of the Poisson equation of `coboundaryChain`.** At the reference
state `x` its value at `y` is `h y - h x`, where `h` is the solution that vanishes at `0`. -/
theorem poissonSolution_coboundaryChain (f : Fin 3 → ℝ) (x y : Fin 3) :
    coboundaryChain.poissonSolution irreversibleLaw f x y =
      (![0, 2 * (f 1 + f 2 - 2 * f 0), 4 * f 2 - 3 * f 0 - f 1] y -
        ![0, 2 * (f 1 + f 2 - 2 * f 0), 4 * f 2 - 3 * f 0 - f 1] x) / 5 := by
  rw [sub_div]
  refine invariant_coboundaryChain.poissonSolution_eq_sub (h := fun z =>
    ![0, 2 * (f 1 + f 2 - 2 * f 0), 4 * f 2 - 3 * f 0 - f 1] z / 5) .of_finite (fun z => ?_) x y
  -- It remains to check the Poisson equation for `h` at the three states.
  rw [integral_coboundaryChain, integral_irreversibleLaw]
  fin_cases z <;> simp <;> ring

/-- **The regenerative variance of `coboundaryChain`.** For every `f`, and from each of the three
reference states, it is `2 (2 f 0 - f 1 - f 2) ^ 2 / 125`. -/
theorem regenerativeVariance_coboundaryChain (f : Fin 3 → ℝ) (x : Fin 3) :
    coboundaryChain.regenerativeVariance irreversibleLaw f x =
      2 * (2 * f 0 - f 1 - f 2) ^ 2 / 125 := by
  rw [invariant_coboundaryChain.regenerativeVariance_eq_integral_sq_sub_sq
    ((coboundaryChain.isRecurrent_of_finite x).memLp_two_cycleSum_of_finite_support
      (Set.toFinite _))]
  simp only [integral_irreversibleLaw, integral_coboundaryChain, poissonSolution_coboundaryChain]
  fin_cases x <;> simp <;> ring

-- The indicator of `0` has regenerative variance `8/125`.
example (x : Fin 3) :
    coboundaryChain.regenerativeVariance irreversibleLaw (({0} : Set (Fin 3)).indicator 1) x =
      8 / 125 := by
  simp [regenerativeVariance_coboundaryChain]
  norm_num

/-- The regenerative variance of `(0, 1, -1)` vanishes, although this function is not constant. -/
theorem regenerativeVariance_coboundaryChain_eq_zero (x : Fin 3) :
    coboundaryChain.regenerativeVariance irreversibleLaw ![0, 1, -1] x = 0 := by
  simp [regenerativeVariance_coboundaryChain]

/-- For `f = (0, 1, -1)` the first-entrance solution at `0` is `u = (0, 0, -1)`. -/
theorem poissonSolution_coboundaryChain_zero :
    coboundaryChain.poissonSolution irreversibleLaw (![0, 1, -1] : Fin 3 → ℝ) 0 =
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
  simpa [poissonSolution_coboundaryChain_zero, integral_irreversibleLaw] using h

end TauCeti.Examples.CoboundaryChain
