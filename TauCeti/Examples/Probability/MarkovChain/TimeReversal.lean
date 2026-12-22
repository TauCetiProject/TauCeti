/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Kernel.Reversibility
import TauCeti.Probability.MarkovChain.Examples.Cycle
import TauCeti.Probability.MarkovChain.Examples.LazyCycle
import TauCeti.Probability.MarkovChain.Examples.TwoState

/-!
# Time reversal on two and three states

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
