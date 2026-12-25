/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.Probability.Kernel.Reversibility
import TauCeti.Probability.MarkovChain.Examples.Cycle
import TauCeti.Probability.MarkovChain.Examples.LazyCycle
public import TauCeti.Probability.Distributions.Gibbs.Metropolis
public import TauCeti.Probability.MarkovChain.Examples.TwoState
public import TauCeti.Probability.MarkovChain.TimeReversal

/-!
# Time reversal on two and three states

Start a chain on `Bool` from the uniform law and let its first step have rows `(1/2, 1/2)` from
`false` and `(1/4, 3/4)` from `true`. Its law at time `1` is `(3/8, 5/8)`
(`chainMarginal_bayesStep_one_real`), and Bayes' formula gives the reversed step the rows
`(2/3, 1/3)` at `false` and `(2/5, 3/5)` at `true` (`reversedKernel_bayesStep_real`). By the
reverse Markov property the reversed pair of states then has masses `1/4`, `1/8`, `1/4` and
`3/8`, which are the forward masses with the coordinates swapped. Taking the law at time `1` as
the prior instead, an index shift, gives the row `(6/11, 5/11)` at `false` and the wrong
mass `9/44` at `(false, false)`.

Multiplying the transition matrix by the uniform initial law as a column leaves both masses
at `1/2`. At `false`, dividing by the initial mass `1/2` instead of the time-`1` mass `3/8`
in Bayes' formula gives the row `(1/2, 1/4)` with total mass `3/4`.

The identity chain started at `false` never reaches `true`, so the posterior at `true` is not
determined by Bayes' formula, whose right-hand side vanishes there. It does not matter: every
Markov kernel that agrees with the posterior at `false` runs the reversed chain, and all of them
give the constant path.

Under the uniform law, the deterministic three-cycle runs backwards
(`posterior_cycleKernel_apply`), and the biased walk exchanges its forward and
backward probabilities (`posterior_cycleStep`). For a two-state chain in equilibrium,
the paths `(0, 0, 1)` and `(1, 0, 0)` each have mass `2/27` when the jump from `0` to `1`
has probability `1/3` and the jump back has probability `1/6`.

The three-cycle at time zero and the two-cycle started at zero show why the path
criterion for reversibility needs a positive horizon and an invariant initial law.

The Metropolis chain for the target law `(1/2, 1/3, 1/6)` on three states, with the uniform
proposal, has the rows `(2/3, 2/9, 1/9)`, `(1/3, 1/2, 1/6)` and `(1/3, 1/3, 1/3)`
(`metropolisMatrix_metropolisEnergy`). It is its own posterior under the target law, so the
stationary chain run backwards is the same chain. At every inverse temperature `β ≥ 0` the
Metropolis chain of the same energy is likewise its own posterior under its Gibbs law.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, §1.6,
  Example 1.22, for the biased walk on a cycle.
* N. Metropolis, A. W. Rosenbluth, M. N. Rosenbluth, A. H. Teller and E. Teller, *Equation of
  state calculations by fast computing machines*, J. Chem. Phys. 21 (1953), 1087–1092, for the
  Metropolis chain.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval

namespace TauCeti.Examples.TimeReversal

/-! ### Bayes reversal of one step of a two-state chain -/

/-- The kernel on `Bool` with rows `(1/2, 1/2)` from `false` and `(1/4, 3/4)` from `true`. -/
noncomputable abbrev bayesStep : Kernel Bool Bool :=
  twoStateChain ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 4, by norm_num, by norm_num⟩

/-- The uniform initial law `(1/2, 1/2)` on `Bool`. -/
noncomputable abbrev bayesPrior : Measure Bool := uniformOn Set.univ

/-- Both states have initial mass `1/2`. -/
theorem bayesPrior_real (x : Bool) : bayesPrior.real {x} = 1 / 2 := by
  rw [measureReal_def, uniformOn_univ]
  simp

/-- The law at time `1` is `(3/8, 5/8)`. -/
theorem chainMarginal_bayesStep_one_real (x : Bool) :
    (chainMarginal bayesPrior (fun _ ↦ bayesStep) 1).real {x} = if x then 5 / 8 else 3 / 8 := by
  rw [chainMarginal_succ, chainMarginal_zero]
  cases x
  · rw [twoStateChain_comp_real_false, bayesPrior_real, bayesPrior_real]
    norm_num
  · rw [twoStateChain_comp_real_true, bayesPrior_real, bayesPrior_real]
    norm_num

-- Multiplying the transition matrix by the prior as a column preserves the uniform vector.
-- The actual law at time 1 differs in both coordinates.
example (x : Bool) :
    ∑ y, (bayesStep x).real {y} * bayesPrior.real {y} = 1 / 2 ∧
      (chainMarginal bayesPrior (fun _ ↦ bayesStep) 1).real {x} ≠ 1 / 2 := by
  constructor
  · simpa only [bayesPrior_real, Kernel.transitionMatrix_mulVec_apply] using
      congrFun (bayesStep.transitionMatrix_mulVec_const (1 / 2)) x
  · rw [chainMarginal_bayesStep_one_real]
    cases x <;> norm_num

/-- Both states have positive mass at time `1`. -/
theorem chainMarginal_bayesStep_one_ne_zero (x : Bool) :
    chainMarginal bayesPrior (fun _ ↦ bayesStep) 1 {x} ≠ 0 := by
  rw [← measureReal_ne_zero_iff, chainMarginal_bayesStep_one_real]
  cases x <;> norm_num

/-- The reversed step from time `1` to time `0` has rows `(2/3, 1/3)` at `false` and
`(2/5, 3/5)` at `true`. -/
theorem reversedKernel_bayesStep_real (x y : Bool) :
    ((reversedKernel bayesPrior (fun _ ↦ bayesStep) 1 0) x).real {y} =
      if x then (if y then 3 / 5 else 2 / 5) else (if y then 1 / 3 else 2 / 3) := by
  rw [measureReal_def, reversedKernel_apply_singleton_eq_div _ _ zero_lt_one
    (chainMarginal_bayesStep_one_ne_zero x), ENNReal.toReal_div, ENNReal.toReal_mul]
  simp only [← measureReal_def, Nat.sub_zero, Nat.sub_self, chainMarginal_zero, bayesPrior_real,
    chainMarginal_bayesStep_one_real]
  cases x <;> cases y <;> norm_num

/-- The reversed path starts from the law at time `1` and steps by the reversed kernel, so the
reversed pair of states has mass `q {x} * R x {y}` at `(x, y)`. -/
theorem chainPath_bayesStep_map_reverseIndex_pair_real (x y : Bool) :
    (((chainPath bayesPrior (fun _ ↦ bayesStep) 1).map (reverseIndex 1)).map
        (fun z ↦ (pathEval 0 zero_le_one z, pathEval 1 le_rfl z))).real {(x, y)} =
      (chainMarginal bayesPrior (fun _ ↦ bayesStep) 1).real {x} *
        ((reversedKernel bayesPrior (fun _ ↦ bayesStep) 1 0) x).real {y} := by
  rw [chainPath_map_reverseIndex_eq_chainPath_reversedKernel,
    chainPath_map_pair_succ _ _ zero_lt_one, chainMarginal_zero, ← Set.singleton_prod_singleton,
    measureReal_def, Measure.compProd_apply_prod (measurableSet_singleton x)
      (measurableSet_singleton y), lintegral_singleton, ENNReal.toReal_mul, mul_comm]
  simp only [measureReal_def]

-- The reversed pair puts mass 1/4, 1/8, 1/4, 3/8 on (0, 0), (0, 1), (1, 0), (1, 1). These are
-- the forward masses 1/4, 1/4, 1/8, 3/8 of the same pairs with the coordinates swapped.
example :
    let ν := ((chainPath bayesPrior (fun _ ↦ bayesStep) 1).map (reverseIndex 1)).map
      (fun z ↦ (pathEval 0 zero_le_one z, pathEval 1 le_rfl z))
    ν.real {(false, false)} = 1 / 4 ∧ ν.real {(false, true)} = 1 / 8 ∧
      ν.real {(true, false)} = 1 / 4 ∧ ν.real {(true, true)} = 3 / 8 := by
  simp only [chainPath_bayesStep_map_reverseIndex_pair_real, chainMarginal_bayesStep_one_real,
    reversedKernel_bayesStep_real]
  norm_num

-- Using the law at time 1 as the prior shifts the index: the row at 0 becomes (6/11, 5/11), and
-- the reversed pair would get the wrong mass 9/44 at (0, 0) instead of 1/4.
example :
    let q := chainMarginal bayesPrior (fun _ ↦ bayesStep) 1
    ((bayesStep†q) false).real {false} = 6 / 11 ∧
      q.real {false} * ((bayesStep†q) false).real {false} = 9 / 44 := by
  intro q
  have hq : (bayesStep ∘ₘ q).real {false} = 11 / 32 := by
    rw [twoStateChain_comp_real_false, chainMarginal_bayesStep_one_real,
      chainMarginal_bayesStep_one_real]
    norm_num
  have h : ((bayesStep†q) false).real {false} = 6 / 11 := by
    rw [measureReal_def, posterior_apply_singleton_eq_div (by
      rw [← measureReal_ne_zero_iff, hq]; norm_num), ENNReal.toReal_div, ENNReal.toReal_mul]
    simp only [← measureReal_def, hq, q, chainMarginal_bayesStep_one_real,
      twoStateChain_false_real_false]
    norm_num
  refine ⟨h, ?_⟩
  rw [h, chainMarginal_bayesStep_one_real]
  norm_num

-- Dividing by the prior mass at false gives a row of total mass 3/4.
example :
    let r := fun y ↦ bayesPrior.real {y} * (bayesStep y).real {false} / bayesPrior.real {false}
    r false = 1 / 2 ∧ r true = 1 / 4 ∧ r false + r true ≠ 1 := by
  norm_num [bayesPrior_real]

/-! ### The identity chain started at a point -/

-- The law at time 1 is the point mass at 0, and the reversed path is the constant path. Every
-- Markov kernel that agrees with the posterior at 0, whatever it does at the null point 1, runs
-- the reversed chain and gives the same constant path.
example :
    chainMarginal (Measure.dirac false) (fun _ ↦ Kernel.id) 1 = Measure.dirac false ∧
      (chainPath (Measure.dirac false) (fun _ ↦ Kernel.id) 1).map (reverseIndex 1) =
        Measure.dirac (fun _ ↦ false) ∧
      ∀ (R : Kernel Bool Bool) [IsMarkovKernel R], R false = Measure.dirac false →
        chainPath (Measure.dirac false) (fun _ ↦ R) 1 = Measure.dirac (fun _ ↦ false) := by
  have h1 : chainMarginal (Measure.dirac false) (fun _ ↦ Kernel.id) 1 = Measure.dirac false := by
    simp [chainMarginal_succ]
  have h2 : (chainPath (Measure.dirac false) (fun _ ↦ Kernel.id) 1).map (reverseIndex 1) =
      Measure.dirac (fun _ ↦ false) := by
    rw [Kernel.id, chainPath_const, markovChainLaw_dirac_deterministic,
      Measure.map_dirac' (Preorder.measurable_frestrictLe 1),
      Measure.map_dirac' (reverseIndex 1).measurable]
    congr 1
    funext i
    simp only [reverseIndex_apply, Preorder.frestrictLe_apply, Function.iterate_id, id_eq]
  refine ⟨h1, h2, fun R _ hR ↦ ?_⟩
  rw [← h2, chainPath_map_reverseIndex_of_ae_eq_posterior _ _ (fun _ ↦ R) fun t ht ht' ↦ ?_, h1]
  obtain rfl : t = 1 := by omega
  simp only [h1, Nat.sub_self, chainMarginal_zero]
  -- `R` agrees with the identity kernel at `false`, and Mathlib's `posterior_id` identifies the
  -- posterior of the identity kernel with the identity kernel almost everywhere.
  refine (show R =ᵐ[Measure.dirac false] Kernel.id by
    rw [Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure, hR, Kernel.id_apply]).trans
    (posterior_id _).symm

-- Bayes' formula needs the observation to have positive mass: at the null point 1 its right-hand
-- side is 0 for every state, while the posterior at 1 is a probability measure.
example : ¬ ∀ ω, ((Kernel.id : Kernel Bool Bool)†(Measure.dirac false)) true {ω} =
    Measure.dirac false {ω} * (Kernel.id : Kernel Bool Bool) ω {true} /
      ((Kernel.id : Kernel Bool Bool) ∘ₘ Measure.dirac false) {true} := by
  intro h
  refine IsProbabilityMeasure.ne_zero (((Kernel.id : Kernel Bool Bool)†(Measure.dirac false)) true)
    (Measure.ext_of_singleton fun ω ↦ ?_)
  rw [h]
  cases ω <;> simp [Kernel.id_apply]

/-! ### The three-cycle -/

-- Under the uniform law the reversed three-cycle takes each state to its predecessor.
example (x : Fin 3) : ((cycleKernel 3)†(uniformOn Set.univ)) x = Measure.dirac (x - 1) :=
  posterior_cycleKernel_apply 3 x

-- The reversed kernel takes 0 to 2, while the original takes 0 to 1.
example : (cycleKernel 3)†(uniformOn Set.univ) ≠ cycleKernel 3 := by
  intro h
  have h0 := posterior_cycleKernel_apply 3 0
  rw [h, cycleKernel_apply, dirac_eq_dirac_iff] at h0
  exact absurd h0 (by decide)

-- The horizon-zero path is symmetric even though the kernel is not reversible.
example :
    let π := uniformOn (Set.univ : Set (Fin 3))
    ¬ (cycleKernel 3).IsReversible π ∧
      (chainPath π (fun _ ↦ cycleKernel 3) 0).map (reverseIndex 0) =
        chainPath π (fun _ ↦ cycleKernel 3) 0 := by
  intro π
  refine ⟨by simp [π], ?_⟩
  rw [chainPath_map_reverseIndex π _ (fun _ ↦ cycleKernel 3) (by simp), chainMarginal_zero]

-- The non-lazy walk with forward probability 2/3 reverses to one with probability 1/3.
example :
    let p : I := ⟨2 / 3, by norm_num, by norm_num⟩
    let q : I := ⟨1 / 3, by norm_num, by norm_num⟩
    let π := uniformOn (Set.univ : Set (ZMod 3))
    (cycleStep 3 p).Invariant π ∧ (cycleStep 3 p)†π = cycleStep 3 q := by
  intro p q π
  refine ⟨cycleStep_invariant_uniformOn p, ?_⟩
  have hq : σ p = q := by
    ext
    norm_num [p, q, coe_symm_eq]
  rw [posterior_cycleStep, hq]

/-! ### The two-cycle started at zero -/

-- The reversed path starts at 1. Every chain started at the original point mass starts at 0.
example :
    (chainPath (Measure.dirac 0) (fun _ ↦ cycleKernel 2) 1).map (reverseIndex 1) =
        Measure.dirac (fun i ↦ if i.val = 0 then 1 else 0) ∧
      ∀ (P : ℕ → Kernel (Fin 2) (Fin 2)) [IsMarkovKernel (P 0)],
        (chainPath (Measure.dirac 0) P 1).map (pathEval 0 (by decide)) = Measure.dirac 0 := by
  constructor
  · simp only [chainPath_dirac_cycleKernel, zero_add, Measure.map_dirac,
      dirac_eq_dirac_iff, funext_iff, reverseIndex_apply]
    decide
  · intro P _
    rw [chainPath_congr _ (Q := fun _ ↦ P 0) (fun t ht ↦ congrArg P (by omega))]
    simp

-- The path (0, 1, 0) is its own reversal, although the initial law fails detailed balance.
example :
    let μ := chainPath (Measure.dirac 0) (fun _ ↦ cycleKernel 2) 2
    μ = Measure.dirac (fun i ↦ if i.val = 1 then 1 else 0) ∧
      μ.map (reverseIndex 2) = μ ∧ ¬ (cycleKernel 2).IsReversible (Measure.dirac 0) := by
  intro μ
  have h : μ = Measure.dirac (fun i ↦ if i.val = 1 then 1 else 0) := by
    simp only [μ, chainPath_dirac_cycleKernel, zero_add, dirac_eq_dirac_iff, funext_iff]
    decide
  refine ⟨h, ?_, ?_⟩
  · simp only [h, Measure.map_dirac, dirac_eq_dirac_iff, funext_iff, reverseIndex_apply]
    decide
  · intro hr
    have he := (cycleKernel_invariant_iff 2 _).mp hr.invariant 0
    simp at he

/-! ### A reversible two-state chain -/

-- Write false for 0 and true for 1. Index the three successive states by Fin 3.
example :
    let a : I := ⟨1 / 3, by norm_num, by norm_num⟩
    let b : I := ⟨1 / 6, by norm_num, by norm_num⟩
    let κ := twoStateChain a b
    let π := twoStateEquilibrium a b
    let μ := (chainPath π (fun _ ↦ κ) 2).map
      (fun x (i : Fin 3) ↦ pathEval i.val (Nat.le_of_lt_succ i.isLt) x)
    π.real {false} = 1 / 3 ∧ π.real {true} = 2 / 3 ∧
      κ.IsReversible π ∧ κ†π = κ ∧
      μ.real {![false, false, true]} = 2 / 27 ∧ μ.real {![true, false, false]} = 2 / 27 := by
  intro a b κ π μ
  have h₀ : π.real {false} = 1 / 3 := by norm_num [π, a, b]
  have h₁ : π.real {true} = 2 / 3 := by norm_num [π, a, b]
  have hr := twoStateChain_isReversible_twoStateEquilibrium a b
  refine ⟨h₀, h₁, hr, ?_, ?_⟩
  · refine hr.posterior_eq fun x ↦ ?_
    rw [← measureReal_ne_zero_iff]
    cases x <;> norm_num [h₀, h₁]
  · dsimp only [μ]
    rw [chainPath_const, Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, pathEval_apply, Preorder.frestrictLe_apply]
    constructor <;>
      rw [measureReal_def, markovChainLaw_map_prefix_apply_singleton π κ 2, Fin.prod_univ_two] <;>
      norm_num [ENNReal.toReal_mul, ← measureReal_def, h₀, h₁, κ, a, b]

/-! ### Metropolis chains on three states -/

/-- The target law `(1/2, 1/3, 1/6)` on three states, as a vector of masses. -/
noncomputable abbrev metropolisTarget : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]

/-- The energy `-log` of the target masses. Its Gibbs law at inverse temperature `1` is the
target law (`gibbs_metropolisEnergy_real`). -/
noncomputable abbrev metropolisEnergy (x : Fin 3) : ℝ := -Real.log (metropolisTarget x)

/-- The uniform proposal on three states, which proposes each state with probability `1/3`. -/
noncomputable abbrev metropolisProposal : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1 / 3

/-- At inverse temperature `1` the Gibbs weight of each state is its target mass. -/
theorem exp_neg_metropolisEnergy (x : Fin 3) :
    Real.exp (-(1 * metropolisEnergy x)) = metropolisTarget x := by
  rw [one_mul, neg_neg, Real.exp_log]
  fin_cases x <;> norm_num

/-- The Gibbs law of the energy at inverse temperature `1` is the target law. -/
theorem gibbs_metropolisEnergy_real (x : Fin 3) :
    (gibbs metropolisEnergy 1).real {x} = metropolisTarget x := by
  rw [gibbs_real_singleton]
  simp only [exp_neg_metropolisEnergy, Fin.sum_univ_three]
  norm_num

/-- The transition matrix of the Metropolis chain for the target law: a proposed move to a state
of smaller target mass is accepted with the ratio of the masses, and the rejected mass stays. -/
theorem metropolisMatrix_metropolisEnergy :
    metropolisMatrix metropolisProposal metropolisEnergy 1 =
      !![2 / 3, 2 / 9, 1 / 9; 1 / 3, 1 / 2, 1 / 6; 1 / 3, 1 / 3, 1 / 3] := by
  rw [metropolisMatrix_eq_metropolisHastingsMatrix _ (fun _ _ ↦ rfl) zero_le_one]
  simp_rw [exp_neg_metropolisEnergy]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [acceptRejectMatrix_apply, metropolisAcceptance_def, Fin.sum_univ_three]

/-- The Metropolis chain for the target law is a Markov kernel. -/
instance : IsMarkovKernel (metropolis metropolisProposal metropolisEnergy 1) :=
  isMarkovKernel_metropolis _ (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num [Fin.sum_univ_three])
    zero_le_one

/-- The transition probabilities of the Metropolis chain for the target law. -/
theorem metropolis_metropolisEnergy_real (x y : Fin 3) :
    (metropolis metropolisProposal metropolisEnergy 1 x).real {y} =
      !![2 / 3, 2 / 9, 1 / 9; 1 / 3, 1 / 2, 1 / 6; 1 / 3, 1 / 3, 1 / 3] x y := by
  rw [metropolis_real_singleton _ (fun _ ↦ by norm_num) (by norm_num [Fin.sum_univ_three])
    zero_le_one, metropolisMatrix_metropolisEnergy]

-- The Metropolis chain is its own posterior under the target law: the stationary chain run
-- backwards is the same chain, and reversing time preserves its path law at every horizon.
example :
    let κ := metropolis metropolisProposal metropolisEnergy 1
    let π := gibbs metropolisEnergy 1
    κ†π = κ ∧ ∀ T, (chainPath π (fun _ ↦ κ) T).map (reverseIndex T) = chainPath π (fun _ ↦ κ) T :=
  ⟨posterior_metropolis _ _ fun _ _ ↦ rfl,
    (isReversible_metropolis _ _ fun _ _ ↦ rfl).chainPath_map_reverseIndex⟩

-- Bayes' formula confirms it at each pair of states: from 0, the reversed step to 1 has mass
-- π{1} κ(1, {0}) / π{0} = (1/3 · 1/3) / (1/2) = 2/9, the forward mass from 0 to 1.
example (x y : Fin 3) :
    let κ := metropolis metropolisProposal metropolisEnergy 1
    let π := gibbs metropolisEnergy 1
    π.real {y} * (κ y).real {x} / π.real {x} = (κ x).real {y} := by
  simp only [gibbs_metropolisEnergy_real, metropolis_metropolisEnergy_real]
  fin_cases x <;> fin_cases y <;> norm_num

-- At every inverse temperature β ≥ 0, the Metropolis chain of the same energy and proposal,
-- whose Gibbs law has masses proportional to (1/2)^β, (1/3)^β and (1/6)^β, is its own
-- posterior under its Gibbs law.
example {β : ℝ} (hβ : 0 ≤ β) :
    (metropolis metropolisProposal metropolisEnergy β)†(gibbs metropolisEnergy β) =
      metropolis metropolisProposal metropolisEnergy β :=
  haveI := isMarkovKernel_metropolis metropolisEnergy (q := metropolisProposal)
    (fun _ _ ↦ by norm_num) (fun _ ↦ by norm_num [Fin.sum_univ_three]) hβ
  posterior_metropolis _ _ fun _ _ ↦ rfl

end TauCeti.Examples.TimeReversal
