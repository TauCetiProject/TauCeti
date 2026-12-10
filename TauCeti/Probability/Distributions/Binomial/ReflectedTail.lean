/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
import TauCeti.Probability.Distributions.Binomial.Complement

/-!
# Lower tails of the binomial law as upper tails of the failure count

In `n` trials, at most `k` successes means at least `n - k` failures, and the failure count has
the law `Bin(n, 1 - p)`. So the lower tail of `Bin(n, p)` at `k` is the upper tail of
`Bin(n, 1 - p)` at `n - k`, for every `k` (also for `n < k`, where both sides are `1`).

## Main statements

* `TauCeti.Probability.binomial_real_le_eq_binomial_symm_real_sub_le`: the lower tail of
  `Bin(n, p)` at `k` is the upper tail of `Bin(n, 1 - p)` at `n - k`.

The proof transports the tail along `TauCeti.Probability.map_sub_binomial`.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti.Probability

/-- The lower tail of `Bin(n, p)` at `k` is the upper tail of `Bin(n, 1 - p)` at `n - k`. -/
theorem binomial_real_le_eq_binomial_symm_real_sub_le (n k : ℕ) (p : unitInterval) :
    Bin(n, p).real {j | j ≤ k} = Bin(n, σ p).real {j | n - k ≤ j} := by
  rw [← map_sub_binomial, map_measureReal_apply .of_discrete .of_discrete]
  refine measureReal_congr ?_
  filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, p)))] with j hj
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, id_eq] at hj ⊢
  omega

end TauCeti.Probability
