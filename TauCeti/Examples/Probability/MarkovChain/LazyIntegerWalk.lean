/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Lazy

/-!
# Examples: the lazy symmetric walk on the integers

Worked values for `TauCeti.Probability.lazyIntegerWalk`, which stays put with probability `1 / 2`
and steps to each neighbour with probability `1 / 4`.

* Started at `0`, the walk is at `y ≥ -n` at time `n` with probability `(2n choose n + y) / 4 ^ n`;
  for instance it is back at `0` at time two with probability `6 / 16 = 3 / 8`.
* The walk is irreducible and aperiodic and has no invariant probability, so the mass of every
  state tends to zero. Yet the law at each time is a probability measure, at total variation
  distance `1` from the zero measure: the pointwise limit is not a limit in total variation.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §§1.6–1.8.
-/

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.Examples.LazyIntegerWalk

-- Started at `0`, the mass of `y ≥ -n` at time `n` is `(2n choose n + y) / 4 ^ n`.
example (n : ℕ) (y : ℤ) (hy : -(n : ℤ) ≤ y) :
    ((lazyIntegerWalk ^ n) ∘ₘ Measure.dirac 0) {y} =
      ((2 * n).choose (n + y).toNat : ℝ≥0∞) / 4 ^ n := by
  have hy' := Int.toNat_of_nonneg (by omega : 0 ≤ (n : ℤ) + y)
  rw [Measure.dirac_bind (Kernel.measurable _),
    ← lazyIntegerWalk_pow_apply_singleton n (n + y).toNat 0]
  congr 2
  omega

-- At time two the walk is back at `0` with probability `6 / 16 = 3 / 8`.
example : ((lazyIntegerWalk ^ 2) 0).real {0} = 3 / 8 := by
  have h := lazyIntegerWalk_pow_apply_singleton 2 2 0
  have h0 : (0 : ℤ) + ((2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = 0 := by norm_num
  rw [h0] at h
  rw [measureReal_def, h, ENNReal.toReal_div]
  norm_num [Nat.choose]

-- The walk is irreducible and aperiodic, with no invariant probability.
example : Kernel.IsIrreducible Measure.count lazyIntegerWalk ∧ lazyIntegerWalk.IsAperiodic ∧
    ¬ ∃ π : Measure ℤ, IsProbabilityMeasure π ∧ lazyIntegerWalk.Invariant π :=
  ⟨inferInstance, lazyIntegerWalk_isAperiodic,
    fun ⟨π, _, hπ⟩ => lazyIntegerWalk_not_invariant_of_isProbabilityMeasure π hπ⟩

-- Started at `0`, the mass of every state tends to zero, while the law at every time stays at
-- total variation distance `1` from the zero measure.
example (y : ℤ) :
    Tendsto (fun n : ℕ => ((lazyIntegerWalk ^ n) ∘ₘ Measure.dirac 0).real {y}) atTop (𝓝 0) ∧
      ∀ n : ℕ, tvDist ((lazyIntegerWalk ^ n) ∘ₘ Measure.dirac 0) 0 = 1 :=
  ⟨tendsto_lazyIntegerWalk_pow_comp_real_singleton _ y, fun _ => by simp [tvDist_zero_right]⟩

end TauCeti.Examples.LazyIntegerWalk
