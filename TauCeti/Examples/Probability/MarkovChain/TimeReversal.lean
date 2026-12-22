/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Kernel.Reversibility
import TauCeti.Probability.MarkovChain.Examples.Cycle
import TauCeti.Probability.MarkovChain.Examples.LazyCycle
public import TauCeti.Probability.MarkovChain.Examples.TwoState
public import TauCeti.Probability.MarkovChain.TimeReversal

/-!
# Time reversal on two and three states

Start a chain on `Bool` from the uniform law and let its first step have rows `(1/2, 1/2)` from
`false` and `(1/4, 3/4)` from `true`. Its law at time `1` is `(3/8, 5/8)`
(`chainMarginal_one_real`), and Bayes' formula gives the reversed step the rows `(2/3, 1/3)` at
`false` and `(2/5, 3/5)` at `true` (`reversedKernel_real`). By the reverse Markov property the
reversed pair of states then has masses `1/4`, `1/8`, `1/4` and `3/8`, which are the forward
masses with the coordinates swapped. Taking the law at time `1` as the prior instead, an index
shift, gives the row `(6/11, 5/11)` at `false` and the wrong mass `9/44` at `(false, false)`.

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

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, §1.6,
  Example 1.22, for the biased walk on a cycle.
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
theorem chainMarginal_one_real (x : Bool) :
    (chainMarginal bayesPrior (fun _ ↦ bayesStep) 1).real {x} = if x then 5 / 8 else 3 / 8 := by
  rw [chainMarginal_succ, chainMarginal_zero]
  cases x
  · rw [twoStateChain_comp_real_false, bayesPrior_real, bayesPrior_real]
    norm_num
  · rw [twoStateChain_comp_real_true, bayesPrior_real, bayesPrior_real]
    norm_num

/-- Both states have positive mass at time `1`. -/
theorem chainMarginal_one_ne_zero (x : Bool) :
    chainMarginal bayesPrior (fun _ ↦ bayesStep) 1 {x} ≠ 0 := by
  rw [← measureReal_ne_zero_iff, chainMarginal_one_real]
  cases x <;> norm_num

/-- The reversed step from time `1` to time `0` has rows `(2/3, 1/3)` at `false` and
`(2/5, 3/5)` at `true`. -/
theorem reversedKernel_real (x y : Bool) :
    ((reversedKernel bayesPrior (fun _ ↦ bayesStep) 1 0) x).real {y} =
      if x then (if y then 3 / 5 else 2 / 5) else (if y then 1 / 3 else 2 / 3) := by
  rw [measureReal_def, reversedKernel_apply_singleton_eq_div _ _ zero_lt_one
    (chainMarginal_one_ne_zero x), ENNReal.toReal_div, ENNReal.toReal_mul]
  simp only [← measureReal_def, Nat.sub_zero, Nat.sub_self, chainMarginal_zero, bayesPrior_real,
    chainMarginal_one_real]
  cases x <;> cases y <;> norm_num

/-- The reversed path starts from the law at time `1` and steps by the reversed kernel, so the
reversed pair of states has mass `q {x} * R x {y}` at `(x, y)`. -/
theorem map_reverseIndex_pair_real (x y : Bool) :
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
  simp only [map_reverseIndex_pair_real, chainMarginal_one_real, reversedKernel_real]
  norm_num

-- Using the law at time 1 as the prior shifts the index: the row at 0 becomes (6/11, 5/11), and
-- the reversed pair would get the wrong mass 9/44 at (0, 0) instead of 1/4.
example :
    let q := chainMarginal bayesPrior (fun _ ↦ bayesStep) 1
    ((bayesStep†q) false).real {false} = 6 / 11 ∧
      q.real {false} * ((bayesStep†q) false).real {false} = 9 / 44 := by
  intro q
  have hq : (bayesStep ∘ₘ q).real {false} = 11 / 32 := by
    rw [twoStateChain_comp_real_false, chainMarginal_one_real, chainMarginal_one_real]
    norm_num
  have h : ((bayesStep†q) false).real {false} = 6 / 11 := by
    rw [measureReal_def, posterior_apply_singleton_eq_div (by
      rw [← measureReal_ne_zero_iff, hq]; norm_num), ENNReal.toReal_div, ENNReal.toReal_mul]
    simp only [← measureReal_def, hq, q, chainMarginal_one_real, twoStateChain_false_real_false]
    norm_num
  refine ⟨h, ?_⟩
  rw [h, chainMarginal_one_real]
  norm_num

/-! ### The identity chain started at a point -/

/-- Under the point mass at `false`, the posterior of the identity kernel at `false` is the point
mass at `false`. -/
theorem posterior_id_dirac_false :
    ((Kernel.id : Kernel Bool Bool)†(Measure.dirac false)) false = Measure.dirac false := by
  refine Measure.ext_of_singleton fun ω ↦ ?_
  rw [posterior_apply_singleton_eq_div (by simp)]
  cases ω <;> simp [Kernel.id_apply]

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
    have hid : (Kernel.id : Kernel Bool Bool) = Kernel.deterministic id measurable_id :=
      Kernel.ext fun x ↦ by rw [Kernel.id_apply, Kernel.deterministic_apply, id_eq]
    rw [hid, chainPath_const, markovChainLaw_dirac_deterministic,
      Measure.map_dirac' (Preorder.measurable_frestrictLe 1),
      Measure.map_dirac' (reverseIndex 1).measurable]
    congr 1
    funext i
    simp only [reverseIndex_apply, Preorder.frestrictLe_apply, Function.iterate_id, id_eq]
  refine ⟨h1, h2, fun R _ hR ↦ ?_⟩
  rw [← h2, chainPath_map_reverseIndex_of_ae_eq_posterior _ _ (fun _ ↦ R) fun t ht ht' ↦ ?_, h1]
  obtain rfl : t = 1 := by omega
  rw [Filter.EventuallyEq, h1, ae_dirac_eq, Filter.eventually_pure, hR]
  simpa only [Nat.sub_self, chainMarginal_zero] using posterior_id_dirac_false.symm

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
  · have he := (Kernel.isReversible_iff_invariant_and_ae_eq_posterior.mp hr).2
    refine Kernel.ext fun x ↦ ae_iff_of_countable.mp he x ?_
    rw [← measureReal_ne_zero_iff]
    cases x <;> norm_num [h₀, h₁]
  · dsimp only [μ]
    rw [chainPath_const, Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, pathEval_apply, Preorder.frestrictLe_apply]
    constructor <;>
      rw [measureReal_def, markovChainLaw_map_prefix_apply_singleton π κ 2, Fin.prod_univ_two] <;>
      norm_num [ENNReal.toReal_mul, ← measureReal_def, h₀, h₁, κ, a, b]

end TauCeti.Examples.TimeReversal
