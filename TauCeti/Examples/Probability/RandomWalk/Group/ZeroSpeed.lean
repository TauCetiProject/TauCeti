/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.RandomWalk.Group.FundamentalInequality
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic
public import TauCeti.Probability.MarkovChain.Harmonic
public import TauCeti.Probability.MarkovChain.RandomWalk
import TauCeti.Algebra.Group.TypeTags.Countable
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Communication
import TauCeti.Probability.RandomWalk.Group.Liouville
import TauCeti.Probability.RandomWalk.RateOfEscape

/-!
# Speed and bounded harmonic functions without symmetry or irreducibility

For a symmetric irreducible random walk with finite first moment on a finitely generated group,
positive speed, positive Avez entropy, a nontrivial tail and the failure of the Liouville property
are equivalent (`Group.Generators.tfae_walkSpeed_pos_of_symmetric`). This file shows that neither
symmetry nor irreducibility can be dropped.

* Every irreducible random walk on `ℤ` with finite first moment has the Liouville property
  (`TauCeti.Examples.RandomWalk.hasLiouvilleProperty_of_integrable_abs`), because its entropy is
  `0`, but its speed for the word length `|·|` is `|∫ n dμ(n)|`
  (`TauCeti.Examples.RandomWalk.walkSpeed_abs_toAdd`). The nearest-neighbour walk that steps to the
  right with probability `p` has speed `|2p - 1|`
  (`TauCeti.Examples.RandomWalk.walkSpeed_biasedStep`), so for `0 < p < 1`, `p ≠ 1 / 2` it is
  irreducible, has the Liouville property and has positive speed
  (`TauCeti.Examples.RandomWalk.isIrreducible_hasLiouvilleProperty_and_walkSpeed_pos_biasedStep`).
  So zero speed is sufficient for the Liouville property, but not necessary.
  Its kernel is `TauCeti.Probability.integerWalk p`
  (`TauCeti.Examples.RandomWalk.multiplicativeWalk_biasedStep`).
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
  hasLiouvilleProperty_multiplicativeWalk_of_avezEntropy_eq_zero μ
    (avezEntropy_eq_zero_of_integrable_abs μ hint)

/-- **The speed on `ℤ` is the drift.** The speed of a random walk on `ℤ`, for the word length `|·|`,
is the absolute value of the mean of its step. If the step has no finite first moment, both sides
are `0` by convention. -/
theorem walkSpeed_abs_toAdd :
    μ.walkSpeed (fun g ↦ |(g.toAdd : ℝ)|) = |∫ g, (g.toAdd : ℝ) ∂μ| := by
  simpa only [Real.norm_eq_abs] using walkSpeed_norm_eq_norm_integral (μ := μ)
    (φ := fun g ↦ (g.toAdd : ℝ)) .of_discrete fun x y ↦ by simp

end Integers

/-- The step law of the nearest-neighbour walk on `ℤ`, written multiplicatively: `1` with
probability `p` and `-1` with probability `1 - p`. -/
noncomputable def biasedStep (p : I) : Measure (Multiplicative ℤ) :=
  bernoulliMeasure (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (-1)) p

/-- The step law of the nearest-neighbour walk is the two-point law on `1` and `-1`. -/
theorem biasedStep_def (p : I) : biasedStep p =
    bernoulliMeasure (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1)) p :=
  (rfl)

instance (p : I) : IsProbabilityMeasure (biasedStep p) := by
  rw [biasedStep_def]
  infer_instance

/-- The mean step of the nearest-neighbour walk is `2p - 1`. -/
@[simp]
theorem integral_toAdd_biasedStep (p : I) :
    ∫ g, (g.toAdd : ℝ) ∂biasedStep p = 2 * p - 1 := by
  rw [biasedStep_def, integral_bernoulliMeasure]
  simp
  ring

/-- The nearest-neighbour walk has speed `|2p - 1|` for the word length `|·|`. -/
@[simp]
theorem walkSpeed_biasedStep (p : I) :
    (biasedStep p).walkSpeed (fun g ↦ |(g.toAdd : ℝ)|) = |2 * (p : ℝ) - 1| := by
  rw [walkSpeed_abs_toAdd, integral_toAdd_biasedStep]

/-- The random walk with step law `biasedStep p` is the nearest-neighbour walk
`TauCeti.Probability.integerWalk p` on `ℤ`. The equation reads a kernel on `Multiplicative ℤ` as a
kernel on `ℤ`: the two types, and their σ-algebras, agree by definition. -/
theorem multiplicativeWalk_biasedStep (p : I) :
    multiplicativeWalk (biasedStep p) = TauCeti.Probability.integerWalk p := by
  refine Kernel.ext fun x ↦ ?_
  have hright : x * Multiplicative.ofAdd 1 = Multiplicative.ofAdd (x.toAdd + 1) := by
    rw [ofAdd_add, ofAdd_toAdd]
  have hleft : x * Multiplicative.ofAdd (-1) = Multiplicative.ofAdd (x.toAdd - 1) := by
    rw [sub_eq_add_neg, ofAdd_add, ofAdd_toAdd]
  rw [multiplicativeWalk_apply, biasedStep_def, map_bernoulliMeasure' _ _ .of_discrete, hright,
    hleft]
  -- What is left is the row of `integerWalk` at `x.toAdd`, read on `Multiplicative ℤ`.
  exact (TauCeti.Probability.integerWalk_apply p x.toAdd).symm

/-- If both steps have positive probability, the nearest-neighbour walk on `ℤ` is irreducible. -/
theorem isIrreducible_count_multiplicativeWalk_biasedStep {p : I} (h0 : (0 : ℝ) < p)
    (h1 : (p : ℝ) < 1) : (multiplicativeWalk (biasedStep p)).IsIrreducible count := by
  rw [multiplicativeWalk_biasedStep]
  exact (TauCeti.Probability.integerWalk_isIrreducible_iff p).2 ⟨h0, h1⟩

/-- **Symmetry cannot be dropped.** For `0 < p < 1` and `p ≠ 1 / 2`, the nearest-neighbour walk on
`ℤ` that steps to the right with probability `p` is irreducible and has the Liouville property, but
its speed for the word length `|·|` is positive. -/
theorem isIrreducible_hasLiouvilleProperty_and_walkSpeed_pos_biasedStep {p : I}
    (h0 : (0 : ℝ) < p) (h1 : (p : ℝ) < 1) (hp : (p : ℝ) ≠ 1 / 2) :
    (multiplicativeWalk (biasedStep p)).IsIrreducible count ∧
      (multiplicativeWalk (biasedStep p)).HasLiouvilleProperty ∧
      0 < (biasedStep p).walkSpeed fun g ↦ |(g.toAdd : ℝ)| := by
  have hirr := isIrreducible_count_multiplicativeWalk_biasedStep h0 h1
  refine ⟨hirr, hasLiouvilleProperty_of_integrable_abs _ (integrable_bernoulliMeasure _ _ _ _), ?_⟩
  rw [walkSpeed_biasedStep, abs_pos]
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
