/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Classification
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Invariant
public import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: the nearest-neighbour walk on the integers

Worked values for `TauCeti.Probability.integerWalk p`, which steps from `x` to `x + 1` with
probability `p` and to `x - 1` with probability `q = 1 - p`.

* Two steps return to the starting state with probability `2pq`.
* Counting measure is invariant for the simple symmetric walk, yet the walk has no invariant
  probability and its mean return time is infinite: it is null recurrent. A characterization of
  positive recurrence through nonzero invariant measures, rather than invariant probabilities,
  would wrongly call it positive recurrent. Counting measure is invariant for the biased walks
  too, although they are transient.
* For `p = 2/3` the walk is transient. It returns to its starting state with probability
  `1 - |p - q| = 2/3`, and its diagonal Green function is the central-binomial series
  `∑ C(2n, n) (pq)^n = 1 / √(1 - 4pq) = 3` with `pq = 2/9`, which is `1 / (1 - 2/3)`. Almost
  every realization of this walk visits each integer only finitely often.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §§1.6–1.7.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, third
  edition (1968), Chapter XI, for the return probability `1 - |p - q|`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.Examples.IntegerWalk

-- Two steps return to the starting state with probability `2pq`.
example (p : unitInterval) (x : ℤ) :
    (integerWalk p ^ 2) x {x} = ENNReal.ofReal (2 * p * (1 - p)) := by
  simpa using integerWalk_pow_even_apply_self p 1 x

/-! ### The simple symmetric walk -/

-- Counting measure is invariant, there is no invariant probability, and the mean return time
-- is infinite.
example : (integerWalk unitInterval.half).Invariant Measure.count ∧
    (¬ ∃ π : Measure ℤ, IsProbabilityMeasure π ∧ (integerWalk unitInterval.half).Invariant π) ∧
    (integerWalk unitInterval.half).meanReturnTime 0 = ∞ :=
  ⟨integerWalk_invariant_count _,
    fun ⟨π, _, hπ⟩ => integerWalk_not_invariant_of_isProbabilityMeasure _ π hπ,
    integerWalk_meanReturnTime_eq_top _ 0⟩

-- So the walk is null recurrent, although it has a nonzero invariant measure.
example : (∃ μ : Measure ℤ, μ ≠ 0 ∧ (integerWalk unitInterval.half).Invariant μ) ∧
    (integerWalk unitInterval.half).IsNullRecurrent 0 ∧
    ¬ (integerWalk unitInterval.half).IsPositiveRecurrent 0 :=
  ⟨⟨Measure.count, by simp, integerWalk_invariant_count _⟩, by simp [unitInterval.coe_half],
    integerWalk_not_isPositiveRecurrent _ 0⟩

/-! ### The biased walk with `p = 2/3` -/

section TwoThirds

variable {p : unitInterval} (hp : (p : ℝ) = 2 / 3)
include hp

-- The walk is transient, although counting measure is invariant.
example : (integerWalk p).IsTransient 0 ∧ (integerWalk p).Invariant Measure.count := by
  refine ⟨?_, integerWalk_invariant_count p⟩
  rw [integerWalk_isTransient_iff, hp]
  norm_num

-- The walk returns to its starting state with probability `1 - |p - q| = 2/3`.
example : markovChainLaw (Measure.dirac 0) (integerWalk p)
    {ω | hittingAfter (fun n ω => ω n) {0} 1 ω ≠ ⊤} = 2 / 3 := by
  rw [integerWalk_markovChainLaw_dirac_setOf_hittingAfter_one_ne_top, hp]
  norm_num [ENNReal.ofReal_div_of_pos]

-- The diagonal Green function is the central-binomial series with `pq = 2/9` ...
example : ∑' n : ℕ, (integerWalk p ^ n) 0 {0} =
    ∑' n : ℕ, (n.centralBinom : ℝ≥0∞) * ((2 / 9 : ℝ≥0) : ℝ≥0∞) ^ n := by
  have hpq : unitInterval.toNNReal p * (1 - unitInterval.toNNReal p) = 2 / 9 := by
    have hp1 : unitInterval.toNNReal p ≤ 1 := by exact_mod_cast p.property.2
    apply NNReal.eq
    norm_num [NNReal.coe_sub hp1, hp]
  rw [integerWalk_tsum_pow_apply_self, hpq]

-- ... whose sum is `1 / √(1 - 4pq) = 1 / √(1/9) = 3`.
omit hp in
example : ∑' n : ℕ, (n.centralBinom : ℝ≥0∞) * ((2 / 9 : ℝ≥0) : ℝ≥0∞) ^ n = 3 := by
  have h : √(1 - 4 * ((2 / 9 : ℝ≥0) : ℝ)) = 3⁻¹ := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  rw [NNReal.tsum_centralBinom_mul_pow, h]
  simp

-- So the walk started at `0` visits `0` three times on average, counting time zero, which is
-- `1 / (1 - ρ)` for the return probability `ρ = 2/3`.
example : ∑' n : ℕ, (integerWalk p ^ n) 0 {0} = 3 := by
  have hdrift : |2 * (2 / 3 : ℝ) - 1| = 3⁻¹ := by norm_num
  rw [integerWalk_tsum_pow_apply_self_eq_inv, hp, hdrift]
  simp

-- From any initial law, almost every realization of the walk visits each integer finitely
-- often.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℤ} {X : Ω → ℕ → ℤ}
    (hX : HasLaw X (markovChainLaw ν (integerWalk p)) P) :
    ∀ᵐ ω ∂P, ∀ y : ℤ, {n | X ω n = y}.Finite :=
  hX.integerWalk_ae_forall_finite_setOf_eq (by rw [hp]; norm_num)

end TwoThirds

end TauCeti.Examples.IntegerWalk
