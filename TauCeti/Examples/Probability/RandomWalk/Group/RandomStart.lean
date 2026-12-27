/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.Process.Tail.Basic
import TauCeti.Algebra.Group.TypeTags.Countable
import TauCeti.Examples.Probability.RandomWalk.Group.FundamentalInequality
import TauCeti.MeasureTheory.MeasurableSpace.TypeTags
import TauCeti.Probability.RandomWalk.Group.Coset
import TauCeti.Probability.RandomWalk.Group.TailEntropy

/-!
# A nontrivial tail for the simple random walk on `ℤ` with a random start

A random walk on a countable group whose step law has zero Avez entropy has a trivial tail
σ-algebra when it is started at a point
(`MeasureTheory.Measure.markovChainLaw_eq_zero_or_one_of_avezEntropy_eq_zero`). This file shows that
the point start cannot be replaced by a random one.

The nearest-neighbour walk `X` on `ℤ`, written multiplicatively, has entropy zero, so from every
point its tail is trivial. Each step is odd, so `X n - n` always has the parity of `X 0`. Hence the
tail event that `X n - n` is even for all large `n` is the event that `X 0` is even, up to a null
set. When the walk starts from `0` or `1` with probability `1 / 2` each, this event has probability
`1 / 2`.

## Main results

* `TauCeti.Examples.RandomWalk.markovChainLaw_setOf_eventually_even_sub`: for a walk on `ℤ` with odd
  steps, `X n - n` is eventually even with the probability that `X 0` is even.
* `TauCeti.Examples.RandomWalk.markovChainLaw_dirac_bernoulliMeasure_eq_zero_or_one`: the
  nearest-neighbour walk has a trivial tail from every point.
* `TauCeti.Examples.RandomWalk.markovChainLaw_bernoulliMeasure_setOf_eventually_even_sub`: started
  from `0` or `1` with probability `1 / 2` each, it has a tail event of probability `1 / 2`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 14.7, p. 474.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.RandomWalk

/-- The event that `X n - n` is even for all large `n` is a tail event. -/
theorem measurableSet_pathTail_setOf_eventually_even_sub :
    MeasurableSet[pathTail (Multiplicative ℤ)]
      {ω | ∀ᶠ n : ℕ in atTop, Even ((ω n).toAdd - n)} :=
  measurableSet_tailProcess_setOf_eventually_mem _ fun n ↦
    MeasurableSet.of_discrete (s := {x : Multiplicative ℤ | Even (x.toAdd - n)})

/-- **Odd steps remember the parity of the start.** For a random walk `X` on `ℤ` with odd steps and
initial law `ν`, the probability that `X n - n` is even for all large `n` is the probability that
`X 0` is even. -/
theorem markovChainLaw_setOf_eventually_even_sub (ν : Measure (Multiplicative ℤ))
    {μ : Measure (Multiplicative ℤ)} [IsProbabilityMeasure μ] (hμ : ∀ᵐ g ∂μ, Odd g.toAdd) :
    markovChainLaw ν μ.multiplicativeWalk {ω | ∀ᶠ n : ℕ in atTop, Even ((ω n).toAdd - n)} =
      ν {x | Even x.toAdd} := by
  -- The parity, as a homomorphism to `ℤ / 2ℤ`, takes the value `1` at every step.
  let φ : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))
  have hφ (x : Multiplicative ℤ) : φ x = Multiplicative.ofAdd (x.toAdd : ZMod 2) := rfl
  have key (x : Multiplicative ℤ) (n : ℕ) :
      φ x * (Multiplicative.ofAdd 1 ^ n)⁻¹ ∈ ({1} : Set _) ↔ Even (x.toAdd - n) := by
    rw [← ZMod.intCast_eq_zero_iff_even, Set.mem_singleton_iff, mul_inv_eq_one, hφ, ← ofAdd_nsmul,
      Multiplicative.ofAdd.injective.eq_iff, Int.cast_sub, sub_eq_zero]
    simp
  have h := markovChainLaw_multiplicativeWalk_setOf_eventually_map_mul_inv_mem ν (φ := φ)
    (c := Multiplicative.ofAdd 1) .of_discrete
    (hμ.mono fun g hg ↦ by rw [hφ, hg.intCast_zmod_two]) (measurableSet_singleton 1)
  simp only [key] at h
  rw [h]
  congr 1
  ext x
  simpa using key x 0

/-- The step law of the nearest-neighbour walk on `ℤ` is carried by the odd integers. -/
private theorem ae_odd_toAdd_bernoulliMeasure (p : unitInterval) :
    ∀ᵐ g ∂bernoulliMeasure (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1)) p,
      Odd g.toAdd := by
  rw [bernoulliMeasure_def, ae_add_measure_iff]
  exact ⟨ae_smul_measure (by simp) _, ae_smul_measure (by simp) _⟩

/-- **From a point, the tail is trivial.** The nearest-neighbour walk on `ℤ` that steps to the right
with probability `p`, started at any point, gives every tail event probability `0` or `1`. For
`p = 1 / 2` it is the simple random walk. -/
theorem markovChainLaw_dirac_bernoulliMeasure_eq_zero_or_one (p : unitInterval)
    (x : Multiplicative ℤ) {A : Set (ℕ → Multiplicative ℤ)}
    (hA : MeasurableSet[pathTail (Multiplicative ℤ)] A) :
    let μ := bernoulliMeasure (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1)) p
    markovChainLaw (dirac x) μ.multiplicativeWalk A = 0 ∨
      markovChainLaw (dirac x) μ.multiplicativeWalk A = 1 :=
  markovChainLaw_eq_zero_or_one_of_avezEntropy_eq_zero _ x
    (avezEntropy_eq_zero_of_integrable_abs _ (integrable_bernoulliMeasure _ _ _ _)) hA

/-- **From a random start, the tail need not be trivial.** Let `X` be the nearest-neighbour walk on
`ℤ` that steps to the right with probability `p`, started from `0` or `1` with probability `1 / 2`
each. The tail event that `X n - n` is even for all large `n` has probability `1 / 2`. -/
theorem markovChainLaw_bernoulliMeasure_setOf_eventually_even_sub (p : unitInterval) :
    let ν := (2 : ℝ≥0∞)⁻¹ • (dirac (Multiplicative.ofAdd (0 : ℤ)) + dirac (Multiplicative.ofAdd 1))
    let μ := bernoulliMeasure (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1)) p
    markovChainLaw ν μ.multiplicativeWalk
      {ω | ∀ᶠ n : ℕ in atTop, Even ((ω n).toAdd - n)} = 2⁻¹ := by
  intro ν μ
  rw [markovChainLaw_setOf_eventually_even_sub ν (ae_odd_toAdd_bernoulliMeasure p)]
  simp [ν]

end TauCeti.Examples.RandomWalk
