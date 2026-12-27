/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.MarkovChain.Harmonic
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.RandomWalk.Group.AvezEntropy
public import TauCeti.Probability.RandomWalk.Group.Speed
import TauCeti.Algebra.Group.TypeTags.Countable
import TauCeti.Examples.Probability.RandomWalk.Group.FundamentalInequality
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import TauCeti.Probability.RandomWalk.Group.Commutative
import TauCeti.Probability.RandomWalk.Group.Drift
import TauCeti.Probability.RandomWalk.Group.Irreducible

/-!
# Random walks on the integers with drift

For the length `|·|`, the speed of a random walk on `ℤ` is the absolute value of the mean of its
step (`TauCeti.Examples.RandomWalk.walkSpeed_abs_eq_abs_integral`). The nearest-neighbour walk,
which steps to the right with probability `p` and to the left with probability `1 - p`, therefore
has speed `|2p - 1|`. It has Avez entropy `0` and the Liouville property for every `p`, so neither
of these two properties forces the speed to be `0`. In particular the theorem that a symmetric walk
with the Liouville property has speed `0`
(`MeasureTheory.Measure.walkSpeed_eq_zero_of_hasLiouvilleProperty`) fails without symmetry.

By the theorem of Karlsson and Ledrappier (`MeasureTheory.Measure.exists_hom_integral_eq_walkSpeed`)
the speed of a walk with the Liouville property is the mean of an additive function bounded by the
length. Here that function is `n ↦ n` for `p ≥ 1 / 2`, as the mean of the step is then the speed,
and `n ↦ -n` for `p ≤ 1 / 2`.

The Liouville property does not need irreducibility: the walk that always steps to the right has it
but never moves to the left. The walk that never moves has entropy `0` as well, but not the
Liouville property.

The group `ℤ` is written multiplicatively, as `Multiplicative ℤ`, since random walks are defined on
multiplicative monoids.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  p. 475 (the speed, before Theorem 14.9), Theorem 14.20, p. 481, and Proposition 14.22,
  pp. 482–483.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval

namespace TauCeti.Examples.RandomWalk

/-- **The speed of a random walk on `ℤ` is its drift**: for the length `|·|` it is the absolute
value of the mean of the step. If the step is not integrable, both sides are `0`. -/
theorem walkSpeed_abs_eq_abs_integral (μ : Measure (Multiplicative ℤ)) [IsProbabilityMeasure μ] :
    μ.walkSpeed (fun g ↦ |(g.toAdd : ℝ)|) = |∫ g, (g.toAdd : ℝ) ∂μ| := by
  simpa only [Real.norm_eq_abs] using
    walkSpeed_norm_eq_norm_integral μ (φ := fun g : Multiplicative ℤ ↦ (g.toAdd : ℝ))
      .of_discrete fun x y ↦ by simp

section NearestNeighbour

variable (p : I)

/-- The mean step of the nearest-neighbour walk on `ℤ` is `2p - 1`. -/
theorem integral_toAdd_bernoulliMeasure_ofAdd_one :
    ∫ g, (g.toAdd : ℝ) ∂bernoulliMeasure (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1))
      p = 2 * p - 1 := by
  rw [integral_bernoulliMeasure]
  simp only [toAdd_ofAdd, Int.cast_one, Int.cast_neg, smul_eq_mul]
  ring

/-- **The speed of the nearest-neighbour walk on `ℤ`** is `|2p - 1|`. -/
theorem walkSpeed_bernoulliMeasure_ofAdd_one :
    (bernoulliMeasure (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1)) p).walkSpeed
      (fun g ↦ |(g.toAdd : ℝ)|) = |2 * (p : ℝ) - 1| := by
  rw [walkSpeed_abs_eq_abs_integral, integral_toAdd_bernoulliMeasure_ofAdd_one]

/-- The nearest-neighbour walk on `ℤ` has Avez entropy `0`, with or without drift. -/
theorem avezEntropy_bernoulliMeasure_ofAdd_one :
    (bernoulliMeasure (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1)) p).avezEntropy =
      0 :=
  avezEntropy_eq_zero_of_integrable_abs _ (integrable_bernoulliMeasure _ _ _ _)

/-- The nearest-neighbour walk on `ℤ` has the Liouville property, with or without drift. -/
theorem hasLiouvilleProperty_bernoulliMeasure_ofAdd_one :
    (multiplicativeWalk (bernoulliMeasure (Multiplicative.ofAdd (1 : ℤ))
      (Multiplicative.ofAdd (-1)) p)).HasLiouvilleProperty := by
  have hne : Multiplicative.ofAdd (1 : ℤ) ≠ Multiplicative.ofAdd (-1) := by decide
  rw [hasLiouvilleProperty_multiplicativeWalk_iff_closure_eq_top, eq_top_iff,
    ← Int.closure_ofAdd_one, Subgroup.closure_le, Set.singleton_subset_iff, SetLike.mem_coe]
  -- One of the two steps `±1` has positive probability, and each generates `ℤ`.
  rcases eq_or_ne p 0 with rfl | hp
  · rw [← inv_mem_iff]
    exact Subgroup.subset_closure (by simp [← ofAdd_neg])
  · refine Subgroup.subset_closure ?_
    rw [Set.mem_ofPred_eq, bernoulliMeasure_apply_singleton_left p hne]
    simpa [← NNReal.coe_eq_zero] using hp

end NearestNeighbour

/-- The walk on `ℤ` that always steps to the right has the Liouville property but is not
irreducible, as it never moves to the left. -/
theorem hasLiouvilleProperty_and_not_isIrreducible_dirac_ofAdd_one :
    (multiplicativeWalk (dirac (Multiplicative.ofAdd (1 : ℤ)))).HasLiouvilleProperty ∧
      ¬ (multiplicativeWalk (dirac (Multiplicative.ofAdd (1 : ℤ)))).IsIrreducible count := by
  refine ⟨by simpa using hasLiouvilleProperty_bernoulliMeasure_ofAdd_one 1, fun h ↦ ?_⟩
  rw [isIrreducible_count_multiplicativeWalk_iff] at h
  -- The points charged by the step law lie in the submonoid of nonnegative integers.
  have hle : Submonoid.closure {g | dirac (Multiplicative.ofAdd (1 : ℤ)) {g} ≠ 0} ≤
      AddSubmonoid.toSubmonoid (AddSubmonoid.nonneg ℤ) := by
    refine (Submonoid.closure_le).2 fun g hg ↦ ?_
    obtain rfl : Multiplicative.ofAdd (1 : ℤ) = g := by
      by_contra hne
      exact hg (by simp [hne])
    exact zero_le_one (α := ℤ)
  have : (0 : ℤ) ≤ -1 := hle (h ▸ Submonoid.mem_top (Multiplicative.ofAdd (-1 : ℤ)))
  omega

/-- The walk on `ℤ` that never moves has Avez entropy `0` but not the Liouville property. -/
theorem avezEntropy_eq_zero_and_not_hasLiouvilleProperty_dirac_one :
    (dirac (1 : Multiplicative ℤ)).avezEntropy = 0 ∧
      ¬ (multiplicativeWalk (dirac (1 : Multiplicative ℤ))).HasLiouvilleProperty := by
  refine ⟨avezEntropy_eq_zero_of_integrable_abs _ (integrable_dirac (by simp)), ?_⟩
  rw [multiplicativeWalk_dirac_one]
  exact Kernel.not_hasLiouvilleProperty_id

end TauCeti.Examples.RandomWalk
