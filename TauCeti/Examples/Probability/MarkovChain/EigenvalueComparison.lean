/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.MarkovChain.Dobrushin
public import TauCeti.Probability.MarkovChain.EigenvalueComparison
import Mathlib.Tactic.NormNum
import TauCeti.Data.Multiset.Sort
import TauCeti.MeasureTheory.Measure.Real

/-!
# Examples: comparing the eigenvalues of two chains

Worked cases of the comparison `ProbabilityTheory.Kernel.one_sub_transitionEigenvalues_le` of
the `k`-th largest eigenvalues `λ_k`, `λ'_k` of two reversible chains from a comparison
`E' ≤ a E` of their Dirichlet forms,
`1 - λ'_k ≤ (max_x π(x) / π'(x)) · a · (1 - λ_k)`, and of its hypotheses.

* *Two states.* The chain `κ` moving from `false` to `true` with probability `3/10` and back with
  probability `1/10`, with its reversible law `π = (1/4, 3/4)`, has eigenvalues `[1, 3/5]`. The
  chain `κ'` that redraws from the uniform law `π'` has eigenvalues `[1, 0]`, and the chain that
  always switches has `[1, -1]`. The Dirichlet forms satisfy `E' = (10/3) E` and the largest mass
  ratio is `3/2`, so at `k = 0` both sides of the comparison vanish and at `k = 1` it reads
  `1 ≤ (3/2) (10/3) (2/5) = 2`.
* *Positivity of the laws is needed.* On `Fin 4`, the chain fixing `0` and permuting `1, 2, 3`
  cyclically is reversible for the point mass at `0`. Its characteristic polynomial
  `(X - 1) (X³ - 1)` has two non-real roots, so its list of eigenvalues is `[1, 1]`, with `2 < 4`
  entries.
* *The chains must be Markov.* For the zero kernel `κ`, the identity `κ'`, the uniform law on two
  states for both, and `a = -1`, both Dirichlet forms vanish, so `E' ≤ a E` holds, and both kernels
  are reversible. But `λ'_0 = 1` and `λ_0 = 0`, and at `k = 0` the comparison would read
  `0 ≤ -1`.
* *The lazy chain.* The lazy version `(I + P) / 2` of the two-state chain has eigenvalues
  `[1, 4/5]`, by `ProbabilityTheory.Kernel.transitionEigenvalues_lazyKernel`: `1 - λ_1` halves,
  from `2/5` to `1/5`, as does its Dirichlet form.

## References

* D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on Graphs*, 2002,
  Chapter 8, (8.18), (8.22) and Corollary 8.4.
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, American
  Mathematical Society, 2017, Section 12.1 (the spectral representation of a reversible
  chain).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial TauCeti.Probability unitInterval
open TauCeti.Examples.Dobrushin

namespace TauCeti.Examples.EigenvalueComparison

/-! ### The two-state chain against the uniform redrawing chain -/

/-- The reversible law of the two-state chain with `a = 3/10` and `b = 1/10` charges `false` with
`1/4`. -/
theorem twoStateEquilibrium_threeTenths_oneTenth_real_false :
    (twoStateEquilibrium threeTenths oneTenth).real {false} = 1 / 4 := by
  rw [twoStateEquilibrium_real_false]
  norm_num

/-- The reversible law of the two-state chain with `a = 3/10` and `b = 1/10` charges `true` with
`3/4`. -/
theorem twoStateEquilibrium_threeTenths_oneTenth_real_true :
    (twoStateEquilibrium threeTenths oneTenth).real {true} = 3 / 4 := by
  rw [twoStateEquilibrium_real_true]
  norm_num

/-- The uniform law on `Bool` charges each state with `1/2`. -/
theorem twoStateEquilibrium_half_half_real (x : Bool) :
    (twoStateEquilibrium half half).real {x} = 1 / 2 := by
  cases x <;> simp <;> norm_num

/-- The two-state chain with `a = 3/10` and `b = 1/10` has eigenvalues `1` and `3/5`. -/
theorem transitionEigenvalues_twoStateChain_threeTenths_oneTenth :
    (twoStateChain threeTenths oneTenth).transitionEigenvalues = [1, 3 / 5] := by
  rw [Kernel.transitionEigenvalues_bool, twoStateChain_false_real_true,
    twoStateChain_true_real_false]
  norm_num

/-- The chain that redraws from the uniform law has eigenvalues `1` and `0`. -/
theorem transitionEigenvalues_twoStateChain_half_half :
    (twoStateChain half half).transitionEigenvalues = [1, 0] := by
  rw [Kernel.transitionEigenvalues_bool, twoStateChain_false_real_true,
    twoStateChain_true_real_false]
  norm_num

-- The chain that always switches has eigenvalues `1` and `-1`.
example : (twoStateChain 1 1).transitionEigenvalues = [1, -1] := by
  rw [Kernel.transitionEigenvalues_bool, twoStateChain_false_real_true,
    twoStateChain_true_real_false]
  norm_num

/-- The Dirichlet form of the uniform redrawing chain is `10/3` times that of the two-state chain
with `a = 3/10` and `b = 1/10`: `(1/4) (f(false) - f(true))² = (10/3) (3/40) (f(false) - f(true))²`.
-/
theorem dirichletForm_half_half_eq_mul_threeTenths_oneTenth (f : Bool → ℝ) :
    (twoStateChain half half).dirichletForm (twoStateEquilibrium half half) f =
      10 / 3 * (twoStateChain threeTenths oneTenth).dirichletForm
        (twoStateEquilibrium threeTenths oneTenth) f := by
  rw [Kernel.dirichletForm_bool, Kernel.dirichletForm_bool,
    twoStateEquilibrium_threeTenths_oneTenth_real_false,
    twoStateEquilibrium_threeTenths_oneTenth_real_true, twoStateEquilibrium_half_half_real,
    twoStateEquilibrium_half_half_real]
  simp only [twoStateChain_false_real_true, twoStateChain_true_real_false, coe_half]
  norm_num
  ring

/-- The largest mass ratio `π(x) / π'(x)` of `π = (1/4, 3/4)` against the uniform law is `3/2`. -/
theorem iSup_measureReal_div_threeTenths_oneTenth_half_half :
    ⨆ x, (twoStateEquilibrium threeTenths oneTenth).real {x} /
      (twoStateEquilibrium half half).real {x} = 3 / 2 := by
  refine le_antisymm (ciSup_le fun x => ?_) (le_ciSup_of_le (Set.finite_range _).bddAbove true ?_)
  · cases x <;>
    simp only [twoStateEquilibrium_threeTenths_oneTenth_real_false,
      twoStateEquilibrium_threeTenths_oneTenth_real_true, twoStateEquilibrium_half_half_real] <;>
    norm_num
  · rw [twoStateEquilibrium_threeTenths_oneTenth_real_true, twoStateEquilibrium_half_half_real]
    norm_num

/-- The law `(1/4, 3/4)` charges every state. -/
theorem twoStateEquilibrium_threeTenths_oneTenth_pos (x : Bool) :
    0 < twoStateEquilibrium threeTenths oneTenth {x} := by
  refine (measureReal_pos_iff).1 ?_
  cases x
  · rw [twoStateEquilibrium_threeTenths_oneTenth_real_false]; norm_num
  · rw [twoStateEquilibrium_threeTenths_oneTenth_real_true]; norm_num

/-- The uniform law on `Bool` charges every state. -/
theorem twoStateEquilibrium_half_half_pos (x : Bool) : 0 < twoStateEquilibrium half half {x} :=
  (measureReal_pos_iff).1 (by rw [twoStateEquilibrium_half_half_real]; norm_num)

-- The comparison at `k = 1` for the two-state pair, from `E' ≤ (10/3) E`.
example :
    (1 : ℝ) - (twoStateChain half half).transitionEigenvalues[1]'(by
        simp [transitionEigenvalues_twoStateChain_half_half]) ≤
      (⨆ x, (twoStateEquilibrium threeTenths oneTenth).real {x} /
          (twoStateEquilibrium half half).real {x}) * (10 / 3 : ℝ) *
        ((1 : ℝ) - (twoStateChain threeTenths oneTenth).transitionEigenvalues[1]'(by
          simp [transitionEigenvalues_twoStateChain_threeTenths_oneTenth])) :=
  Kernel.one_sub_transitionEigenvalues_le (twoStateChain_isReversible_twoStateEquilibrium _ _)
    twoStateEquilibrium_threeTenths_oneTenth_pos
    (twoStateChain_isReversible_twoStateEquilibrium _ _) twoStateEquilibrium_half_half_pos
    (fun f => (dirichletForm_half_half_eq_mul_threeTenths_oneTenth f).le) (k := 1) (by simp)

-- At `k = 1` the two sides of the comparison are `1` and `(3/2) (10/3) (2/5) = 2`.
example :
    (1 : ℝ) - (twoStateChain half half).transitionEigenvalues[1]'(by
        simp [transitionEigenvalues_twoStateChain_half_half]) = 1 ∧
      (⨆ x, (twoStateEquilibrium threeTenths oneTenth).real {x} /
          (twoStateEquilibrium half half).real {x}) * (10 / 3 : ℝ) *
        ((1 : ℝ) - (twoStateChain threeTenths oneTenth).transitionEigenvalues[1]'(by
          simp [transitionEigenvalues_twoStateChain_threeTenths_oneTenth])) = 2 := by
  simp only [transitionEigenvalues_twoStateChain_half_half,
    transitionEigenvalues_twoStateChain_threeTenths_oneTenth,
    iSup_measureReal_div_threeTenths_oneTenth_half_half]
  norm_num

-- At `k = 0` both sides vanish: `λ_0 = λ'_0 = 1`.
example :
    (1 : ℝ) - (twoStateChain half half).transitionEigenvalues[0]'(by
        simp [transitionEigenvalues_twoStateChain_half_half]) = 0 ∧
      (1 : ℝ) - (twoStateChain threeTenths oneTenth).transitionEigenvalues[0]'(by
        simp [transitionEigenvalues_twoStateChain_threeTenths_oneTenth]) = 0 := by
  simp [transitionEigenvalues_twoStateChain_half_half,
    transitionEigenvalues_twoStateChain_threeTenths_oneTenth]

/-! ### Positivity of the laws is needed -/

/-- The permutation of `Fin 4` that fixes `0` and moves `1 ↦ 2 ↦ 3 ↦ 1`. -/
private def fixZeroCycle : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3

/-- The chain on `Fin 4` that fixes `0` and permutes `1, 2, 3` cyclically. -/
def fixZeroCycleChain : Kernel (Fin 4) (Fin 4) :=
  Kernel.deterministic fixZeroCycle (measurable_of_finite _)

instance : IsMarkovKernel fixZeroCycleChain := by
  unfold fixZeroCycleChain
  infer_instance

/-- The chain fixing `0` and cycling the other states is reversible for the point mass at `0`:
the only flow under this law is the one from `0` to itself. -/
theorem fixZeroCycleChain_isReversible : fixZeroCycleChain.IsReversible (Measure.dirac 0) := by
  refine Kernel.isReversible_iff_singleton.2 fun x y => ?_
  simp only [fixZeroCycleChain, Kernel.deterministic_apply, Measure.dirac_apply,
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  fin_cases x <;> fin_cases y <;> simp [fixZeroCycle, Equiv.swap_apply_def]

/-- The transition matrix of the chain fixing `0` and cycling the other states. -/
theorem transitionMatrix_fixZeroCycleChain :
    fixZeroCycleChain.transitionMatrix = !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0] := by
  ext i j
  rw [Kernel.transitionMatrix_apply, fixZeroCycleChain, Kernel.deterministic_apply,
    measureReal_def, Measure.dirac_apply]
  fin_cases i <;> fin_cases j <;> simp [fixZeroCycle, Equiv.swap_apply_def]

/-- The characteristic polynomial of the chain fixing `0` and cycling the other states is
`(X - 1) (X³ - 1) = (X - 1)² (X² + X + 1)`. -/
theorem charpoly_transitionMatrix_fixZeroCycleChain :
    fixZeroCycleChain.transitionMatrix.charpoly = (X - C 1) ^ 2 * (X ^ 2 + X + 1) := by
  rw [transitionMatrix_fixZeroCycleChain, Matrix.charpoly, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.charmatrix_apply, Matrix.submatrix,
    -mul_eq_mul_left_iff]
  ring

/-- The chain fixing `0` and cycling the other states has only two real eigenvalues, both `1`:
the other two roots of its characteristic polynomial are not real. -/
theorem transitionEigenvalues_fixZeroCycleChain :
    fixZeroCycleChain.transitionEigenvalues = [1, 1] := by
  have hne : (X ^ 2 + X + 1 : ℝ[X]) ≠ 0 := fun h => by simpa using congrArg (eval 0) h
  have hq : (X ^ 2 + X + 1 : ℝ[X]).roots = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
    have hx' := (mem_roots hne).1 hx
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx'
    nlinarith [sq_nonneg (x + 1 / 2)]
  rw [Kernel.transitionEigenvalues_def, charpoly_transitionMatrix_fixZeroCycleChain,
    roots_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hne), roots_pow, roots_X_sub_C, hq,
    add_zero, Multiset.nsmul_singleton, Multiset.sort_replicate]
  rfl

-- With a law that does not charge every state, a reversible chain may have fewer real
-- eigenvalues than states.
example : fixZeroCycleChain.transitionEigenvalues.length < Fintype.card (Fin 4) := by
  simp [transitionEigenvalues_fixZeroCycleChain]

/-! ### The chains must be Markov -/

-- Apart from being Markov, the zero kernel and the identity satisfy the hypotheses of the
-- comparison: both are reversible for the uniform law, which charges every state.
example : (0 : Kernel Bool Bool).IsReversible (twoStateEquilibrium half half) ∧
    (Kernel.id : Kernel Bool Bool).IsReversible (twoStateEquilibrium half half) ∧
    ∀ x, 0 < twoStateEquilibrium half half {x} :=
  ⟨Kernel.isReversible_zero _, Kernel.isReversible_id _, twoStateEquilibrium_half_half_pos⟩

-- For the zero kernel against the identity, with the uniform law for both, `E' ≤ -E` holds,
-- since both forms vanish.
example (f : Bool → ℝ) :
    (Kernel.id : Kernel Bool Bool).dirichletForm (twoStateEquilibrium half half) f ≤
      -1 * (0 : Kernel Bool Bool).dirichletForm (twoStateEquilibrium half half) f := by
  simp [Kernel.dirichletForm_bool, Kernel.id_apply, measureReal_def]

-- The comparison fails at `k = 0`: it would read `1 - 1 ≤ 1 · (-1) · (1 - 0)`.
example :
    ¬ (1 : ℝ) - (Kernel.id : Kernel Bool Bool).transitionEigenvalues[0]'(by simp) ≤
      (⨆ x, (twoStateEquilibrium half half).real {x} / (twoStateEquilibrium half half).real {x}) *
        (-1 : ℝ) * ((1 : ℝ) - (0 : Kernel Bool Bool).transitionEigenvalues[0]'(by simp)) := by
  have hc : ⨆ x, (twoStateEquilibrium half half).real {x} /
      (twoStateEquilibrium half half).real {x} = 1 := by
    simp only [twoStateEquilibrium_half_half_real]
    norm_num
  simp only [Kernel.transitionEigenvalues_id, Kernel.transitionEigenvalues_zero, hc]
  norm_num

/-! ### The lazy chain -/

/-- The lazy version of the two-state chain with `a = 3/10` and `b = 1/10` has eigenvalues `1`
and `4/5`. -/
theorem transitionEigenvalues_lazyKernel_twoStateChain_threeTenths_oneTenth :
    (Kernel.lazyKernel (twoStateChain threeTenths oneTenth)).transitionEigenvalues =
      [1, 4 / 5] := by
  rw [Kernel.transitionEigenvalues_lazyKernel,
    transitionEigenvalues_twoStateChain_threeTenths_oneTenth]
  norm_num

-- Laziness halves `1 - λ_1`, from `2/5` to `1/5`.
example :
    (1 : ℝ) - (Kernel.lazyKernel (twoStateChain threeTenths oneTenth)).transitionEigenvalues[1]'(by
        simp [transitionEigenvalues_twoStateChain_threeTenths_oneTenth]) = 1 / 5 ∧
      ((1 : ℝ) - (twoStateChain threeTenths oneTenth).transitionEigenvalues[1]'(by
        simp [transitionEigenvalues_twoStateChain_threeTenths_oneTenth])) / 2 = 1 / 5 := by
  simp only [transitionEigenvalues_lazyKernel_twoStateChain_threeTenths_oneTenth,
    transitionEigenvalues_twoStateChain_threeTenths_oneTenth]
  norm_num

end TauCeti.Examples.EigenvalueComparison
