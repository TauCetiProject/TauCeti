/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.UniformOn
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Combinatorics.Enumerative.Stirling.Surjection
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Covering every bin: the exact probability

Throw `N` balls independently and uniformly into `n` bins; an outcome is a map
`ω : Fin N → Fin n`, under the uniform law on all `n ^ N` maps. Every bin receives a ball exactly
when `ω` is surjective, that is, when the coupon collector's waiting time `T_n` for collecting all
`n` coupons is at most `N`.

By inclusion–exclusion over the set of empty bins, the probability that every bin is hit is
`∑_{k ≤ n} (-1)^k C(n, k) (1 - k/n)^N` for `n ≥ 1` (`uniformOn_real_surjective`, for maps from
any `N`-element type to any nonempty `n`-element type).

## Main results

* `TauCeti.Probability.uniformOn_real_surjective`: the probability that a uniform map from an
  `N`-element type to a nonempty `n`-element type is surjective is
  `∑_{k ≤ n} (-1)^k C(n, k) (1 - k/n)^N`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §1.9, the Twelvefold Way, entry 3, p. 75, for the number of surjections.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- **Inclusion–exclusion for covering every bin.** For a finite type `α` of `N` balls and a
nonempty finite type `β` of `n` bins, the probability that uniformly thrown balls hit every bin is
`∑_{k ≤ n} (-1)^k C(n, k) (1 - k/n)^N`. -/
theorem uniformOn_real_surjective {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    [MeasurableSpace β] [MeasurableSingletonClass β] :
    (uniformOn (Set.univ : Set (α → β))).real {ω | Function.Surjective ω} =
      ∑ k ∈ range (Fintype.card β + 1), (-1) ^ k * (Fintype.card β).choose k *
        (1 - k / Fintype.card β : ℝ) ^ Fintype.card α := by
  have hn' : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [measureReal_def, uniformOn_toReal, Set.univ_inter, Nat.card_univ, Nat.card_fun,
    Nat.card_eq_fintype_card (α := α), Nat.card_eq_fintype_card (α := β)]
  simp only [Set.mem_ofPred_eq]
  rw [← Int.cast_natCast, card_surjective_eq_sum_choose]
  push_cast
  rw [Finset.sum_div]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [one_sub_div hn', div_pow, mul_div_assoc]

/-- Three balls hit both of two bins with probability `3/4`, five balls hit all of three bins with
probability `50/81`, and four balls do so with probability `4/9`. -/
example :
    (uniformOn (Set.univ : Set (Fin 3 → Fin 2))).real {ω | Function.Surjective ω} = 3 / 4 ∧
    (uniformOn (Set.univ : Set (Fin 5 → Fin 3))).real {ω | Function.Surjective ω} = 50 / 81 ∧
    (uniformOn (Set.univ : Set (Fin 4 → Fin 3))).real {ω | Function.Surjective ω} = 4 / 9 := by
  simp only [uniformOn_real_surjective, Fintype.card_fin, sum_range_succ, sum_range_zero]
  norm_num [Nat.choose]

end TauCeti.Probability
