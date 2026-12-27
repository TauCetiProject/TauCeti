/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RiffleShuffle.Basic
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Combinatorics.Words.Lyndon.FixedPoints

/-!
# Fixed points of a riffle shuffle

For `q ≥ 1`, the expected number of fixed points of a `q`-shuffle of `n` cards is
`1 + 1/q + ⋯ + 1/q^(n-1)` (`TauCeti.Probability.sum_riffleShuffle_mul_card_fixed`). The shuffle
gives each permutation the proportion of the `qⁿ` words of length `n` on `Fin q` that standardize
to it, and by `Tuple.sum_card_fixed_standardize` the standardizations of these words have
`q + q ^ 2 + ⋯ + q ^ n` fixed points in total.

For instance, the `2`-shuffle of two cards is the identity with probability `3/4` and the
transposition with probability `1/4`, and has `3/4 · 2 = 1 + 1/2` fixed points on average; the
`1`-shuffle is the identity and has `n` fixed points. As `q` grows the expectation tends to `1`,
the expected number of fixed points of a uniformly random permutation. The hypothesis `q ≠ 0` is
needed: for `n ≥ 1` the `0`-shuffle is the zero measure.

## References

* J. Fulman, *The combinatorics of biased riffle shuffles*, arXiv:math/9712240v1; Combinatorica
  18 (1998), 173–184, Corollary 2 and Remark 1, at equal weights.
* P. Diaconis, M. McGrath and J. Pitman, *Riffle shuffles, cycles, and descents*, Combinatorica
  15 (1995), 11–29.
-/

public section

open MeasureTheory Finset

namespace TauCeti.Probability

variable {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
  [MeasurableSingletonClass (Equiv.Perm (Fin n))]

/-- **Fixed points of a riffle shuffle.** For `q ≠ 0`, the expected number of fixed points of a
`q`-shuffle of `n` cards is `1 + 1/q + ⋯ + 1/q^(n-1)`. -/
theorem sum_riffleShuffle_mul_card_fixed {q : ℕ} (hq : q ≠ 0) :
    ∑ w : Equiv.Perm (Fin n), (riffleShuffle q n).real {w} * (#{j | w j = j} : ℝ) =
      ∑ j ∈ range n, ((q : ℝ)⁻¹) ^ j := by
  rw [sum_riffleShuffle_real_singleton_mul, ← Nat.cast_sum, Tuple.sum_card_fixed_standardize,
    Fintype.card_fin, Nat.cast_sum, sum_div, ← sum_range_reflect]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj := mem_range.mp hj
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have h : (q : ℝ) ^ n = q ^ (n - 1 - j + 1) * q ^ j := by
    rw [← pow_add]
    congr 1
    omega
  rw [Nat.cast_pow, h, div_mul_cancel_left₀ (pow_ne_zero _ hq), inv_pow]

end TauCeti.Probability
