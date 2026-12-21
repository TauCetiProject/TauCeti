/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Data.Nat.Choose.Binomial.Mode

/-!
# Fixed-size sampling against Bernoulli sampling

Sampling each element of a finite set `P` independently with probability `p` gives a subset `T` with
probability `p ^ #T (1 - p) ^ (#P - #T)`, its **Bernoulli weight**. The weights sum to `1`, and all
subsets of a fixed size `s` have the same weight `p ^ s (1 - p) ^ (#P - s)`.

When `s` is a mode of the binomial law, `(#P + 1) p ∈ [s, s + 1]`, as when `#P · p` is a natural
number `s` and `0 ≤ p ≤ 1` (`TauCeti.add_one_mul_mem_Icc_of_mul_eq`), the subsets of size `s`
carry total weight at least `1 / (#P + 1)`: this is the binomial probability of `s` successes at
its mode (`TauCeti.one_le_add_one_mul_binomial_of_mem_Icc`). So a uniformly random `s`-subset is
the Bernoulli sample conditioned on having `s` elements, at a cost of the factor `(#P + 1)`: a
family of `s`-subsets has at most `(#P + 1) C(#P, s)` times the Bernoulli weight of the subsets
with the same property. Concentration for the Bernoulli sample then transfers to sampling without
replacement.

## Main definitions

* `TauCeti.bernoulliWeight p P T`: the probability that independent sampling of `P` at rate `p`
  gives exactly `T`.

## Main results

* `TauCeti.sum_powerset_bernoulliWeight`: the Bernoulli weights of the subsets of `P` sum to `1`.
* `TauCeti.bernoulliWeight_of_mem_powersetCard`: subsets of a fixed size have equal weights.
* `TauCeti.card_filter_powersetCard_le`: a family of `s`-subsets of `P` has at most
  `(#P + 1) C(#P, s)` times the Bernoulli weight of the subsets of `P` with the same property.
-/

public section

open Finset

namespace TauCeti

variable {α : Type*}

/-- The **Bernoulli weight** of `T ⊆ P` at rate `p`: the probability that sampling each element of
`P` independently with probability `p` gives exactly `T`. -/
def bernoulliWeight (p : ℝ) (P T : Finset α) : ℝ :=
  p ^ #T * (1 - p) ^ (#P - #T)

/-- The Bernoulli weight, unfolded. -/
theorem bernoulliWeight_def (p : ℝ) (P T : Finset α) :
    bernoulliWeight p P T = p ^ #T * (1 - p) ^ (#P - #T) :=
  (rfl)

/-- The Bernoulli weights of the subsets of `P` sum to `1`. -/
theorem sum_powerset_bernoulliWeight (p : ℝ) (P : Finset α) :
    ∑ T ∈ P.powerset, bernoulliWeight p P T = 1 := by
  simp only [bernoulliWeight_def]
  rw [sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]

/-- Subsets of `P` of a fixed size have the same Bernoulli weight. -/
theorem bernoulliWeight_of_mem_powersetCard {p : ℝ} {P T : Finset α} {s : ℕ}
    (hT : T ∈ P.powersetCard s) : bernoulliWeight p P T = p ^ s * (1 - p) ^ (#P - s) := by
  rw [bernoulliWeight_def, (mem_powersetCard.1 hT).2]

/-- Bernoulli weights at a rate in `[0, 1]` are nonnegative. -/
theorem bernoulliWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P T : Finset α) :
    0 ≤ bernoulliWeight p P T :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

/-- **Fixed-size sampling against Bernoulli sampling.** When `s` is a mode of the binomial law of
`#P` trials at rate `p`, that is `(#P + 1) p ∈ [s, s + 1]`, a family of `s`-subsets of `P` has at
most `(#P + 1) C(#P, s)` times the Bernoulli weight, at rate `p`, of the subsets of `P` with the
same property. -/
theorem card_filter_powersetCard_le {P : Finset α} {s : ℕ} {p : ℝ}
    (hmode : ((#P : ℝ) + 1) * p ∈ Set.Icc (s : ℝ) (s + 1)) (Q : Finset α → Prop)
    [DecidablePred Q] :
    (#((P.powersetCard s).filter Q) : ℝ) ≤
      (#P + 1) * (#P).choose s * ∑ T ∈ P.powerset.filter Q, bernoulliWeight p P T := by
  -- above `#P` there are no `s`-subsets and `C(#P, s) = 0`
  rcases lt_or_ge #P s with hsn | hsn
  · simp [powersetCard_eq_empty.2 hsn, Nat.choose_eq_zero_of_lt hsn]
  -- the mode condition places the rate in `[0, 1]`
  have hsn' : (s : ℝ) ≤ #P := by exact_mod_cast hsn
  have hp0 : 0 ≤ p := by nlinarith [hmode.1, (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hp1 : p ≤ 1 := by nlinarith [hmode.2]
  have hmb := one_le_add_one_mul_binomial_of_mem_Icc hsn hmode
  -- every `s`-subset has the weight `p ^ s (1 - p) ^ (#P - s)`
  have hsum : (#((P.powersetCard s).filter Q) : ℝ) * (p ^ s * (1 - p) ^ (#P - s)) ≤
      ∑ T ∈ P.powerset.filter Q, bernoulliWeight p P T := by
    calc (#((P.powersetCard s).filter Q) : ℝ) * (p ^ s * (1 - p) ^ (#P - s))
        = ∑ T ∈ (P.powersetCard s).filter Q, bernoulliWeight p P T := by
          rw [sum_congr rfl fun T hT =>
            bernoulliWeight_of_mem_powersetCard (p := p) (mem_filter.1 hT).1, sum_const,
            nsmul_eq_mul]
      _ ≤ ∑ T ∈ P.powerset.filter Q, bernoulliWeight p P T :=
          sum_le_sum_of_subset_of_nonneg
            (filter_subset_filter _ fun T hT => mem_powerset.2 (mem_powersetCard.1 hT).1)
            fun T _ _ => bernoulliWeight_nonneg hp0 hp1 P T
  have hC : (0 : ℝ) ≤ (#P + 1) * (#P).choose s := by positivity
  have hA : (0 : ℝ) ≤ #((P.powersetCard s).filter Q) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hsum hC, mul_le_mul_of_nonneg_left hmb hA]

end TauCeti
