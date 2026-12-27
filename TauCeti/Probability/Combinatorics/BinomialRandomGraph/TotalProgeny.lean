/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ComponentSize
public import TauCeti.Probability.GaltonWatson.ProgenyTail
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.GaltonWatson.Extinction
import TauCeti.Probability.GaltonWatson.BinomialPoisson
import TauCeti.Probability.Independence.IdenticallyDistributed

/-!
# Components of a binomial random graph and total progenies of branching processes

The size of the component of a vertex `v` of the binomial random graph `G(V, p)` lies, in
distribution, between the total progenies `T` of two Galton–Watson processes with binomial
offspring laws. At every level `k`,

  `P_{Bin(|V| + 1 - k, p)}(T ≥ k) ≤ P(componentSize G v ≥ k) ≤ P_{Bin(|V| - 1, p)}(T ≥ k)`.

The offspring law of the upper bound does not depend on `k`; that of the lower bound does, because
the vertices already found are no longer available. For `|V| = n`, `p = c / n` and `k` small
compared with `n`, both offspring laws are close to the Poisson law of mean `c`; this is how the
size of a component of a sparse random graph is compared with a single branching process.

Both bounds are stated for a whole range of numbers of trials: any `m ≥ |V| - 1` above and any
`m ≤ |V| + 1 - k` below. In particular they hold with `Bin(n, p)` above and `Bin(n - k, p)` below.

Together with the comparison of binomial and Poisson offspring, they bound the distance between
`P(componentSize G v ≥ k)` and the survival probability of the Galton–Watson process with Poisson
offspring of mean `r > 1`, with an explicit error for every finite `V`, every `p` and every `k ≥ 1`.

## Main results

* `SimpleGraph.binomialRandom_le_componentSize_le`: the upper bound on the tail of the component
  size.
* `SimpleGraph.le_binomialRandom_le_componentSize`: the lower bound on the tail of the component
  size.
* `SimpleGraph.abs_binomialRandom_real_le_componentSize_sub_le`: the tail of the component size
  compared with the survival probability for Poisson offspring.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Theorems 4.2 and 4.3.
-/

public section

open MeasureTheory Measure ProbabilityTheory Real unitInterval TauCeti.Probability
open scoped ENNReal NNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- **Domination of a component by a branching process.** For every vertex `v`, every `k` and every
`m ≥ |V| - 1`, the component of `v` in `G(V, p)` has at least `k` vertices with at most the
probability that a Galton–Watson process with offspring law `Bin(m, p)` has total progeny at least
`k`. -/
theorem binomialRandom_le_componentSize_le (p : I) (v : V) {m : ℕ}
    (hm : Fintype.card V - 1 ≤ m) (k : ℕ) :
    G(V, p) {G | k ≤ G.componentSize v} ≤
      markovChainLaw (dirac 1) (gwKernel Bin(m, p)) {x | (k : ℕ∞) ≤ totalProgeny x} := by
  have hiid := Measure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ) Bin(m, p)
  rw [markovChainLaw_gwKernel_le_totalProgeny_eq hiid.iIndepFun hiid.hasLaw]
  exact binomialRandom_le_componentSize_le_infinitePi_binomial p v hm k

/-- **Domination of a branching process by a component.** For every vertex `v`, every `k` and every
`m ≤ |V| + 1 - k`, the component of `v` in `G(V, p)` has at least `k` vertices with at least the
probability that a Galton–Watson process with offspring law `Bin(m, p)` has total progeny at least
`k`. The subtraction is truncated: for `k > |V|` it forces `m = 0`, and then the total progeny is
`1`. -/
theorem le_binomialRandom_le_componentSize (p : I) (v : V) {m k : ℕ}
    (hm : m ≤ Fintype.card V + 1 - k) :
    markovChainLaw (dirac 1) (gwKernel Bin(m, p)) {x | (k : ℕ∞) ≤ totalProgeny x} ≤
      G(V, p) {G | k ≤ G.componentSize v} := by
  have hiid := Measure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ) Bin(m, p)
  rw [markovChainLaw_gwKernel_le_totalProgeny_eq hiid.iIndepFun hiid.hasLaw]
  exact infinitePi_binomial_le_binomialRandom_le_componentSize p v hm

/-- **The tail of a component size and the Poisson survival probability.** Let `n = |V|`, `r > 1`,
`k ≥ 1` and `I_r = r - 1 - log r`. The probability that the component of a vertex of `G(V, p)` has
at least `k` vertices differs from the survival probability of a Galton–Watson process with Poisson
offspring of mean `r` by at most `(n p² + |n p - r| + k p) k + e^(-k I_r) / (1 - e^(-I_r))`. -/
theorem abs_binomialRandom_real_le_componentSize_sub_le (p : I) (v : V) {r : ℝ≥0} (hr : 1 < r)
    {k : ℕ} (hk : 1 ≤ k) :
    |G(V, p).real {G | k ≤ G.componentSize v} - (1 - (poissonMeasure r).extinctionProb)| ≤
      (Fintype.card V * (p : ℝ) ^ 2 + |Fintype.card V * (p : ℝ) - r| + k * p) * k +
        exp (-(k * (r - 1 - log r))) / (1 - exp (-(r - 1 - log r))) := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp := nonneg p
  have hI : 0 < 1 - exp (-(r - 1 - log r)) := sub_pos.2 <| exp_lt_one_iff.2 <|
    neg_neg_of_pos <| sub_pos.2 (log_lt_sub_one_of_pos (one_pos.trans hr') hr'.ne')
  -- The two offspring laws `Bin(m, p)` that are needed satisfy `|V| - k ≤ m ≤ |V|`.
  have key (m : ℕ) (hm : m ≤ Fintype.card V) (hm' : Fintype.card V ≤ m + k) :
      |(markovChainLaw (dirac 1) (gwKernel Bin(m, p))).real
          {x | (k : ℕ∞) ≤ totalProgeny x} - (1 - (poissonMeasure r).extinctionProb)| ≤
        (Fintype.card V * (p : ℝ) ^ 2 + |Fintype.card V * (p : ℝ) - r| + k * p) * k +
          exp (-(k * (r - 1 - log r))) / (1 - exp (-(r - 1 - log r))) := by
    have hm : (m : ℝ) ≤ Fintype.card V := by exact_mod_cast hm
    have hm' : (Fintype.card V : ℝ) ≤ m + k := by exact_mod_cast hm'
    refine (isGaltonWatson_coord
      |>.abs_measureReal_le_totalProgeny_sub_one_sub_extinctionProb_le_of_binomial
        (one_pos.trans hr) hr.ne' hk).trans ?_
    have hmean : |m * (p : ℝ) - r| ≤ |Fintype.card V * (p : ℝ) - r| + k * p := by
      refine (abs_sub_le _ (Fintype.card V * (p : ℝ)) _).trans ?_
      rw [add_comm, ← sub_mul, abs_mul, abs_of_nonneg hp, abs_sub_comm (m : ℝ),
        abs_of_nonneg (sub_nonneg.2 hm)]
      gcongr
      linarith
    have hsqrt : 1 ≤ √(2 * π * k) := one_le_sqrt.2 (by nlinarith [two_le_pi])
    refine add_le_add ?_ (div_le_div_of_nonneg_left (exp_pos _).le hI
      (le_mul_of_one_le_right hI.le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hr'.le hk') hsqrt)))
    rw [add_assoc]
    gcongr
    linarith
  have hupper := ENNReal.toReal_mono (measure_ne_top _ _)
    (binomialRandom_le_componentSize_le p v (Nat.sub_le _ 1) k)
  have hlower := ENNReal.toReal_mono (measure_ne_top _ _)
    (le_binomialRandom_le_componentSize p v (m := Fintype.card V - k) (k := k) (by omega))
  have h₁ := abs_le.1 (key _ le_rfl (Nat.le_add_right _ _))
  have h₂ := abs_le.1 (key _ (Nat.sub_le _ k) (by omega))
  rw [← measureReal_def, ← measureReal_def] at hupper hlower
  exact abs_le.2 ⟨by linarith, by linarith⟩

end SimpleGraph
