/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.MarkovChain.ChainPath

import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Kernel.IonescuTulcea.Maps

/-!
# Relative entropy between laws of Markov chain paths

Let `chainPath μ P T` and `chainPath ν Q T` be the laws of two time-inhomogeneous Markov chains on
paths through time `T`, started from `μ` and `ν` and moving from time `t` to time `t + 1` by the
Markov kernels `P t` and `Q t`. Their relative entropy splits into the relative entropy of the
initial laws and, for each step, the relative entropy of the one-step transitions averaged over
the law `chainMarginal μ P t` of the first chain at time `t`:

`klDiv (chainPath μ P T) (chainPath ν Q T) =
  klDiv μ ν + ∑ t < T, klDiv (chainMarginal μ P t ⊗ₘ P t) (chainMarginal μ P t ⊗ₘ Q t)`.

This is the chain rule for relative entropy applied one step at a time along the path, the
Markov property reducing each conditional term to the transition out of the current state. Read
backwards in time, it is the decomposition of the path divergence of a diffusion model into a
divergence of priors and a sum of divergences of reverse transitions.

## Main results

* `TauCeti.Probability.klDiv_compProd_chainStep`: one step of the chain rule, the relative entropy
  of the first chain's path law extended by either chain's step `T` is that of `P T` and `Q T`
  averaged over the first chain's law at time `T`.
* `TauCeti.Probability.klDiv_chainPath`: the chain rule for the relative entropy of two Markov
  chain path laws.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Theorem 2.5.3, for the chain rule for relative entropy, and Section 4.4 for its use along
  Markov chains.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Finset

namespace TauCeti.Probability

variable {E : Type*} [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E]
  {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {P Q : ℕ → Kernel E E} [∀ n, IsMarkovKernel (P n)] [∀ n, IsMarkovKernel (Q n)]

/-- One step of the chain rule along a Markov chain: extending the path law of the first chain by
the step `T` of either chain, the relative entropy of the two extensions is that of the transitions
`P T` and `Q T` averaged over the law of the first chain at time `T`, since both steps read only
the current state. -/
theorem klDiv_compProd_chainStep (T : ℕ) :
    klDiv (chainPath μ P T ⊗ₘ chainStep P T) (chainPath μ P T ⊗ₘ chainStep Q T) =
      klDiv (chainMarginal μ P T ⊗ₘ P T) (chainMarginal μ P T ⊗ₘ Q T) := by
  rw [chainStep_def, chainStep_def, klDiv_compProd_comap, chainPath_map_pathEval]

/-- **Chain rule along a Markov chain.** The relative entropy of two Markov chain path laws through
time `T` is the relative entropy of their initial laws plus, for each step `t < T`, the relative
entropy of the transitions `P t` and `Q t` averaged over the law of the first chain at time `t`. -/
theorem klDiv_chainPath (T : ℕ) :
    klDiv (chainPath μ P T) (chainPath ν Q T) =
      klDiv μ ν +
        ∑ t ∈ range T, klDiv (chainMarginal μ P t ⊗ₘ P t) (chainMarginal μ P t ⊗ₘ Q t) := by
  induction T with
  | zero =>
    -- A path through time `0` is its initial state, read through `MeasurableEquiv.piUnique`.
    have hconst : (fun x (_ : Iic 0) ↦ x) =
        ⇑(MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ E)).symm := by
      funext x
      apply (MeasurableEquiv.piUnique _).injective
      simp only [MeasurableEquiv.apply_symm_apply, MeasurableEquiv.piUnique_apply]
    rw [chainPath_zero, chainPath_zero, hconst, Measure.klDiv_map_measurableEquiv, range_zero,
      sum_empty, add_zero]
  | succ T ih =>
    -- Split a path through time `T + 1` into its prefix through time `T` and its last state.
    have hsplit : ⇑(MeasurableEquiv.IicProdSucc (X := fun _ ↦ E) T).symm =
        fun x ↦ (Preorder.frestrictLe₂ (π := fun _ ↦ E) T.le_succ x,
          pathEval (T + 1) le_rfl x) := by
      rw [MeasurableEquiv.coe_IicProdSucc_symm]
      simp only [pathEval_apply]
    rw [← Measure.klDiv_map_measurableEquiv (chainPath μ P (T + 1)) (chainPath ν Q (T + 1))
      (MeasurableEquiv.IicProdSucc (X := fun _ ↦ E) T).symm, hsplit,
      chainPath_map_prefix_succ, chainPath_map_prefix_succ, klDiv_compProd_eq_add]
    -- The prefix contributes the chain rule through time `T`, the last step its transition term.
    rw [ih, klDiv_compProd_chainStep, sum_range_succ, add_assoc]

end TauCeti.Probability
