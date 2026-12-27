/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TotalProgeny
import TauCeti.Combinatorics.SimpleGraph.Enumeration
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Connected
import TauCeti.Probability.Distributions.Binomial.ConvolutionPower
import TauCeti.Probability.GaltonWatson.BorelTail
import TauCeti.Probability.GaltonWatson.PoissonExtinction

/-!
# Regression examples: components of `G(n, p)` and total progenies

* The bounds on the component of a vertex of `G(n, p)` hold with the offspring laws `Bin(n, p)`
  above and `Bin(n - k, p)` below, for every `k`, including `k = 0` and `k > n`.
* At `k = 2` both bounds apply with the offspring law `Bin(n - 1, p)`, so they are an equality.
* In `G(3, 1/2)` a component has all three vertices with probability `1/2`, between the progeny
  tails `0` for `Bin(0, 1/2)` and `53/64` for `Bin(3, 1/2)`.
* In `G(4, 1/2)` a component has all four vertices with probability `19/32`. The progeny tail is
  `103/128` for `Bin(3, 1/2)` and only `35/64` for `Bin(2, 1/2)`: the upper bound fails with
  `n - 2` trials.
* For Poisson offspring of mean `r ≤ 1` the total progeny has the tail `e^(-t (r - 1 - log r))`,
  the counterpart of the exponential tail of a component of a subcritical graph.
-/

public section

open MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.Examples.BinomialRandomGraph

example (n : ℕ) (p : I) (v : Fin n) (k : ℕ) :
    G(Fin n, p) {G | k ≤ G.componentSize v} ≤
      markovChainLaw (dirac 1) (gwKernel Bin(n, p)) {x | (k : ℕ∞) ≤ totalProgeny x} :=
  binomialRandom_le_componentSize_le p v (by simp) k

example (n : ℕ) (p : I) (v : Fin n) (k : ℕ) :
    markovChainLaw (dirac 1) (gwKernel Bin(n - k, p)) {x | (k : ℕ∞) ≤ totalProgeny x} ≤
      G(Fin n, p) {G | k ≤ G.componentSize v} :=
  le_binomialRandom_le_componentSize p v (by rw [Fintype.card_fin]; omega)

/-- A vertex is not isolated with exactly the probability that a branching process with offspring
law `Bin(n - 1, p)` has at least two individuals. -/
example (n : ℕ) (p : I) (v : Fin n) :
    G(Fin n, p) {G | 2 ≤ G.componentSize v} =
      markovChainLaw (dirac 1) (gwKernel Bin(n - 1, p)) {x | (2 : ℕ∞) ≤ totalProgeny x} :=
  le_antisymm (binomialRandom_le_componentSize_le p v (by simp) 2)
    (le_binomialRandom_le_componentSize p v (k := 2) (by rw [Fintype.card_fin]; omega))

/-! ### All vertices in one component -/

/-- The tail of the total progeny for binomial offspring, as a finite sum of binomial masses. -/
theorem real_le_totalProgeny_binomial (m : ℕ) (p : I) (k : ℕ) :
    (markovChainLaw (dirac 1) (gwKernel Bin(m, p))).real {x | (k : ℕ∞) ≤ totalProgeny x} =
      1 - ∑ j ∈ Finset.Ico 1 k, ((j * m).choose (j - 1) : ℝ) * (p : ℝ) ^ (j - 1) *
        (1 - p : ℝ) ^ (j * m - (j - 1)) / j := by
  simpa [binomial_convolutionPower, binomial_real_singleton] using
    isGaltonWatson_coord.measureReal_le_totalProgeny_eq_one_sub_sum (ν := Bin(m, p)) k

variable {p : I}

/-- Three vertices: the component of a vertex of `G(3, 1/2)` has all of them with probability
`1/2`. -/
example (hp : (p : ℝ) = 1 / 2) (v : Fin 3) :
    G(Fin 3, p).real {G | 3 ≤ G.componentSize v} = 1 / 2 := by
  have h := binomialRandom_real_card_le_componentSize p v
  rw [Fintype.card_fin, binomialRandom_real_setOf_connected_fin_three, hp] at h
  exact h.trans (by norm_num)

/-- Three vertices: the lower bound at `k = 3` has the offspring law `Bin(0, 1/2)`, and is `0`. -/
example : (markovChainLaw (dirac 1) (gwKernel Bin(0, p))).real
    {x | ((3 : ℕ) : ℕ∞) ≤ totalProgeny x} = 0 := by
  rw [real_le_totalProgeny_binomial]
  norm_num [Finset.sum_Ico_succ_top]

/-- Three vertices: the upper bound at `k = 3` with the offspring law `Bin(3, 1/2)` is `53/64`. -/
example (hp : (p : ℝ) = 1 / 2) : (markovChainLaw (dirac 1) (gwKernel Bin(3, p))).real
    {x | ((3 : ℕ) : ℕ∞) ≤ totalProgeny x} = 53 / 64 := by
  rw [real_le_totalProgeny_binomial, hp]
  norm_num [Finset.sum_Ico_succ_top, Nat.choose]

/-- Four vertices: the component of a vertex of `G(4, 1/2)` has all of them with probability
`19/32`. -/
private theorem real_four_le_componentSize (hp : (p : ℝ) = 1 / 2) (v : Fin 4) :
    G(Fin 4, p).real {G | 4 ≤ G.componentSize v} = 19 / 32 := by
  have h := binomialRandom_real_card_le_componentSize p v
  rw [Fintype.card_fin, binomialRandom_real_setOf_connected_fin_four, hp] at h
  exact h.trans (by norm_num)

/-- `19/32` is the proportion of connected graphs among the `2 ^ 6` graphs on four vertices. -/
example (hp : (p : ℝ) = 1 / 2) :
    G(Fin 4, p).real {G | G.Connected} = connectedGraphCount 4 / 2 ^ Nat.choose 4 2 := by
  rw [binomialRandom_real_setOf_connected_fin_four, connectedGraphCount_four, hp]
  norm_num [Nat.choose]

/-- Four vertices: the upper bound at `k = 4` with the offspring law `Bin(3, 1/2)` is `103/128`. -/
example (hp : (p : ℝ) = 1 / 2) : (markovChainLaw (dirac 1) (gwKernel Bin(3, p))).real
    {x | ((4 : ℕ) : ℕ∞) ≤ totalProgeny x} = 103 / 128 := by
  rw [real_le_totalProgeny_binomial, hp]
  norm_num [Finset.sum_Ico_succ_top, Nat.choose]

/-- Four vertices: the tail at `k = 4` with the offspring law `Bin(2, 1/2)` is `35/64`. -/
private theorem real_four_le_totalProgeny_two (hp : (p : ℝ) = 1 / 2) :
    (markovChainLaw (dirac 1) (gwKernel Bin(2, p))).real {x | ((4 : ℕ) : ℕ∞) ≤ totalProgeny x} =
      35 / 64 := by
  rw [real_le_totalProgeny_binomial, hp]
  norm_num [Finset.sum_Ico_succ_top, Nat.choose]

/-- With `n - 2` trials the upper bound fails, for instance at `k = 4` for `n = 4` and `p = 1/2`. -/
example (hp : (p : ℝ) = 1 / 2) (v : Fin 4) :
    (markovChainLaw (dirac 1) (gwKernel Bin(2, p))).real {x | ((4 : ℕ) : ℕ∞) ≤ totalProgeny x} <
      G(Fin 4, p).real {G | 4 ≤ G.componentSize v} := by
  rw [real_four_le_totalProgeny_two hp, real_four_le_componentSize hp]
  norm_num

/-- For every `0 < p < 1` the least number of trials in the upper bound is `n - 1`. -/
example (n : ℕ) (hp0 : 0 < p) (hp1 : p < 1) (v : Fin n) :
    IsLeast {m : ℕ | ∀ k : ℕ, G(Fin n, p) {G | k ≤ G.componentSize v} ≤
      markovChainLaw (dirac 1) (gwKernel Bin(m, p)) {x | (k : ℕ∞) ≤ totalProgeny x}} (n - 1) := by
  simp_rw [forall_binomialRandom_le_componentSize_le_iff hp0 hp1, Fintype.card_fin]
  exact isLeast_Ici

/-! ### Poisson offspring -/

/-- For Poisson offspring of mean `r ≤ 1` the total progeny exceeds `t` with probability at most
`e^(-t I_r)`, where `I_r = r - 1 - log r`. -/
example {r : ℝ≥0} (hr1 : r ≤ 1) (t : ℕ) :
    (markovChainLaw (dirac 1) (gwKernel (poissonMeasure r))).real {x | (t : ℕ∞) < totalProgeny x} ≤
      Real.exp (-(t * (r - 1 - Real.log r))) := by
  have h := isGaltonWatson_coord.measureReal_lt_totalProgeny_le_of_poissonMeasure (c := r) t
  rw [(extinctionProb_poissonMeasure_eq_one_iff r).2 hr1] at h
  simpa using h

end TauCeti.Examples.BinomialRandomGraph
