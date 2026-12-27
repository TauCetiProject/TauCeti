/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Data.Nat.Choose.Binomial.Mode

/-!
# Fixed-size sampling against Bernoulli sampling

Sampling each element of a finite set `P` independently with probability `p` gives a subset `T` with
probability `p ^ #T (1 - p) ^ (#P - #T)`. All subsets of a fixed size `s` have the same probability
`p ^ s (1 - p) ^ (#P - s)`, so a uniformly random `s`-subset is the independent sample conditioned
on having `s` elements.

When `s ≤ #P` is a mode of the binomial law, that is `(#P + 1) p ∈ [s, s + 1]`, as when `#P · p` is
a natural number `s` and `0 ≤ p ≤ 1` (`TauCeti.add_one_mul_mem_Icc_of_mul_eq`), the sample has `s`
elements with probability at least `1 / (#P + 1)`
(`TauCeti.one_le_add_one_mul_binomial_of_mem_Icc`). So the conditioning costs at most a factor
`#P + 1`: a family of `s`-subsets has at most `(#P + 1) C(#P, s)` times the probability that the
independent sample has the same property. For `s > #P` there are no `s`-subsets and the bound is
trivial. Concentration for the independent sample then transfers to sampling without replacement.

## Main results

* `TauCeti.card_filter_powersetCard_le_mul_sum_pow_mul_pow`: a family of `s`-subsets of `P` has at
  most `(#P + 1) C(#P, s)` times the probability that independent sampling of `P` gives a subset
  with the same property.
-/

public section

open Finset

namespace TauCeti

variable {α R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Fixed-size sampling against Bernoulli sampling.** When `s` is a mode of the binomial law of
`#P` trials at rate `p`, that is `(#P + 1) p ∈ [s, s + 1]`, a family of `s`-subsets of `P` has at
most `(#P + 1) C(#P, s)` times the probability that sampling each element of `P` independently at
rate `p` gives a subset with the same property. -/
theorem card_filter_powersetCard_le_mul_sum_pow_mul_pow {P : Finset α} {s : ℕ} {p : R}
    (hmode : ((#P : R) + 1) * p ∈ Set.Icc (s : R) (s + 1)) (Q : Finset α → Prop)
    [DecidablePred Q] :
    (#((P.powersetCard s).filter Q) : R) ≤
      (#P + 1) * (#P).choose s * ∑ T ∈ P.powerset.filter Q, p ^ #T * (1 - p) ^ (#P - #T) := by
  -- above `#P` there are no `s`-subsets and `C(#P, s) = 0`
  rcases lt_or_ge #P s with hsn | hsn
  · simp [powersetCard_eq_empty.2 hsn, Nat.choose_eq_zero_of_lt hsn]
  -- the mode condition places the rate in `[0, 1]`
  have hsn' : (s : R) ≤ #P := by exact_mod_cast hsn
  have hp0 : 0 ≤ p := by nlinarith [hmode.1, (Nat.cast_nonneg s : (0 : R) ≤ s)]
  have hp1 : 0 ≤ 1 - p := by nlinarith [hmode.2]
  have hmb := one_le_add_one_mul_binomial_of_mem_Icc hsn hmode
  -- every `s`-subset has the probability `p ^ s (1 - p) ^ (#P - s)`
  have hsum : (#((P.powersetCard s).filter Q) : R) * (p ^ s * (1 - p) ^ (#P - s)) ≤
      ∑ T ∈ P.powerset.filter Q, p ^ #T * (1 - p) ^ (#P - #T) := by
    calc (#((P.powersetCard s).filter Q) : R) * (p ^ s * (1 - p) ^ (#P - s))
        = ∑ T ∈ (P.powersetCard s).filter Q, p ^ #T * (1 - p) ^ (#P - #T) := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun T hT => by rw [(mem_powersetCard.1 (mem_filter.1 hT).1).2]
      _ ≤ ∑ T ∈ P.powerset.filter Q, p ^ #T * (1 - p) ^ (#P - #T) :=
          sum_le_sum_of_subset_of_nonneg
            (filter_subset_filter _ fun T hT => mem_powerset.2 (mem_powersetCard.1 hT).1)
            fun T _ _ => mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hp1 _)
  have hC : (0 : R) ≤ (#P + 1) * (#P).choose s := by positivity
  have hA : (0 : R) ≤ #((P.powersetCard s).filter Q) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hsum hC, mul_le_mul_of_nonneg_left hmb hA]

end TauCeti
