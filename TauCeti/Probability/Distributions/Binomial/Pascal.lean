/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Pascal's rule for the binomial law

One more trial succeeds with probability `p` and then adds one to the count, or it fails with
probability `1 - p` and keeps the count. So `Bin(n + 1, p)` is the mixture of the shifted law
`Bin(n, p).map (· + 1)` with weight `p` and of `Bin(n, p)` with weight `1 - p`. On the masses of
the points this is Pascal's rule `Nat.choose_succ_succ`.

## Main statements

* `TauCeti.Probability.binomial_add_one`: the mixture identity for the measures.
* `TauCeti.Probability.binomial_add_one_real_apply`: the same identity for the mass of a set.

The proof writes `Bin(n + 1, p)` as the convolution `Bin(1, p) ∗ Bin(n, p)`
(`TauCeti.Probability.binomial_conv_binomial`) and expands the Bernoulli factor
`Bin(1, p) = Ber(1, 0, p)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti.Probability

/-- **Pascal's rule** for the binomial law: `Bin(n + 1, p)` is the mixture of the law of
`1 + B` with weight `p` and of the law of `B` with weight `1 - p`, for `B ~ Bin(n, p)`. -/
theorem binomial_add_one (n : ℕ) (p : unitInterval) :
    Bin(n + 1, p) = toNNReal p • Bin(n, p).map (· + 1) + toNNReal (σ p) • Bin(n, p) := by
  rw [add_comm n 1, ← binomial_conv_binomial, binomial_one_eq_bernoulliMeasure,
    bernoulliMeasure_def, Measure.add_conv]
  simp only [ENNReal.smul_def, Measure.conv_smul_left, Measure.dirac_conv, zero_add,
    Measure.map_id', add_comm 1]

/-- **Pascal's rule** for the mass of a set `s` under the binomial law. -/
theorem binomial_add_one_real_apply (n : ℕ) (p : unitInterval) (s : Set ℕ) :
    Bin(n + 1, p).real s =
      p * Bin(n, p).real ((· + 1) ⁻¹' s) + (1 - p) * Bin(n, p).real s := by
  rw [binomial_add_one, measureReal_add_apply, measureReal_nnreal_smul_apply,
    measureReal_nnreal_smul_apply, map_measureReal_apply .of_discrete .of_discrete]
  simp

end TauCeti.Probability
