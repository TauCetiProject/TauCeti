/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Examples.Probability.RandomWalk.Group.FundamentalInequality
public import TauCeti.Probability.MarkovChain.Harmonic
public import TauCeti.Probability.MarkovChain.RandomWalk
import TauCeti.Algebra.Group.TypeTags.Countable
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import TauCeti.Probability.MarkovChain.TailInvariants
import TauCeti.Probability.RandomWalk.Group.Irreducible
import TauCeti.Probability.RandomWalk.Group.TailEntropy

/-!
# Speed and bounded harmonic functions without symmetry or irreducibility

For a symmetric irreducible random walk with finite first moment on a finitely generated group,
positive speed, positive Avez entropy, a nontrivial tail and the failure of the Liouville property
are equivalent (`Group.Generators.tfae_walkSpeed_pos_of_symmetric`). This file shows that neither
symmetry nor irreducibility can be dropped.

* Every irreducible random walk on `ℤ` with finite first moment has the Liouville property
  (`TauCeti.Examples.RandomWalk.hasLiouvilleProperty_of_integrable_abs`), because its entropy is
  `0`, but its speed is at least `|∫ n dμ(n)|`
  (`TauCeti.Examples.RandomWalk.abs_integral_toAdd_le_walkSpeed`). The nearest-neighbour walk that
  steps to the right with probability `p` has mean step `2p - 1`, so for `0 < p < 1`, `p ≠ 1 / 2` it
  is irreducible, has the Liouville property and has positive speed
  (`TauCeti.Examples.RandomWalk.isIrreducible_hasLiouvilleProperty_and_walkSpeed_pos_biasedStep`).
  So zero speed is sufficient for the Liouville property, but not necessary.
* The walk that never moves, whose step law is the point mass at `1`, is symmetric and has speed
  `0` for every word length, but on a nontrivial group it does not have the Liouville property
  (`TauCeti.Examples.RandomWalk.walkSpeed_dirac_one_eq_zero_and_not_hasLiouvilleProperty`).

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 14.1, p. 470, Theorem 14.20, p. 481, and Proposition 14.22, pp. 482–483.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory unitInterval

namespace TauCeti.Examples.RandomWalk

section Integers

variable (μ : Measure (Multiplicative ℤ)) [IsProbabilityMeasure μ]

/-- **Irreducible random walks on `ℤ` with finite first moment have the Liouville property**,
including walks with drift. -/
theorem hasLiouvilleProperty_of_integrable_abs [(multiplicativeWalk μ).IsIrreducible count]
    (hint : Integrable (fun g ↦ |(g.toAdd : ℝ)|) μ) :
    (multiplicativeWalk μ).HasLiouvilleProperty :=
  Kernel.hasLiouvilleProperty_of_pathTail_trivial 1 fun _ hA ↦
    markovChainLaw_eq_zero_or_one_of_avezEntropy_eq_zero μ 1
      (avezEntropy_eq_zero_of_integrable_abs μ hint) hA

/-- **Drift gives speed.** The speed of a random walk on `ℤ` with finite first moment is at least
the absolute value of the mean of its step. -/
theorem abs_integral_toAdd_le_walkSpeed (hint : Integrable (fun g ↦ |(g.toAdd : ℝ)|) μ) :
    |∫ g, (g.toAdd : ℝ) ∂μ| ≤ μ.walkSpeed fun g ↦ |(g.toAdd : ℝ)| :=
  abs_integral_le_walkSpeed .of_discrete (fun x y ↦ by simpa using abs_add_le _ _) hint
    .of_discrete (fun x y ↦ by simp) fun _ ↦ le_rfl

end Integers

/-- The step law of the nearest-neighbour walk on `ℤ`, written multiplicatively: `1` with
probability `p` and `-1` with probability `1 - p`. -/
noncomputable def biasedStep (p : I) : Measure (Multiplicative ℤ) :=
  bernoulliMeasure (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (-1)) p

instance (p : I) : IsProbabilityMeasure (biasedStep p) := by
  unfold biasedStep
  infer_instance

/-- The mean step of the nearest-neighbour walk is `2p - 1`. -/
theorem integral_toAdd_biasedStep (p : I) :
    ∫ g, (g.toAdd : ℝ) ∂biasedStep p = 2 * p - 1 := by
  rw [biasedStep, integral_bernoulliMeasure]
  simp
  ring

/-- If both steps have positive probability, the nearest-neighbour walk on `ℤ` is irreducible. -/
theorem isIrreducible_count_multiplicativeWalk_biasedStep {p : I} (h0 : (0 : ℝ) < p)
    (h1 : (p : ℝ) < 1) : (multiplicativeWalk (biasedStep p)).IsIrreducible count := by
  have hne : Multiplicative.ofAdd (-1 : ℤ) ≠ Multiplicative.ofAdd 1 := by decide
  refine isIrreducible_count_multiplicativeWalk_of_closure_eq_top _
    (T := {Multiplicative.ofAdd (1 : ℤ)}) Int.closure_ofAdd_one ?_
  rintro _ rfl
  rw [biasedStep, ← ofAdd_neg,
    bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl hne,
    bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton _) hne.symm rfl]
  constructor
  · simpa [← NNReal.coe_eq_zero] using h0.ne'
  · simpa [← NNReal.coe_eq_zero, sub_eq_zero] using h1.ne'

/-- **Symmetry cannot be dropped.** For `0 < p < 1` and `p ≠ 1 / 2`, the nearest-neighbour walk on
`ℤ` that steps to the right with probability `p` is irreducible and has the Liouville property, but
its speed for the word length `|·|` is positive. -/
theorem isIrreducible_hasLiouvilleProperty_and_walkSpeed_pos_biasedStep {p : I}
    (h0 : (0 : ℝ) < p) (h1 : (p : ℝ) < 1) (hp : (p : ℝ) ≠ 1 / 2) :
    (multiplicativeWalk (biasedStep p)).IsIrreducible count ∧
      (multiplicativeWalk (biasedStep p)).HasLiouvilleProperty ∧
      0 < (biasedStep p).walkSpeed fun g ↦ |(g.toAdd : ℝ)| := by
  have hirr := isIrreducible_count_multiplicativeWalk_biasedStep h0 h1
  have hint : Integrable (fun g ↦ |(g.toAdd : ℝ)|) (biasedStep p) :=
    integrable_bernoulliMeasure _ _ _ _
  refine ⟨hirr, hasLiouvilleProperty_of_integrable_abs _ hint,
    lt_of_lt_of_le ?_ (abs_integral_toAdd_le_walkSpeed _ hint)⟩
  rw [integral_toAdd_biasedStep, abs_pos]
  exact fun h ↦ hp (by linarith)

/-- **Irreducibility cannot be dropped.** The walk that never moves, with step law the point mass at
`1`, has speed `0` for the word length of any generating family, but on a nontrivial group it does
not have the Liouville property. -/
theorem walkSpeed_dirac_one_eq_zero_and_not_hasLiouvilleProperty {G ι : Type*} [Group G]
    [Nontrivial G] [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableMul₂ G]
    (P : Group.Generators G ι) :
    (dirac (1 : G)).walkSpeed (fun g ↦ (P.wordLength g : ℝ)) = 0 ∧
      ¬ (multiplicativeWalk (dirac (1 : G))).HasLiouvilleProperty := by
  refine ⟨?_, multiplicativeWalk_dirac_one (α := G) ▸ Kernel.not_hasLiouvilleProperty_id⟩
  simp [walkSpeed_def, mconvolutionPower_dirac]

end TauCeti.Examples.RandomWalk
