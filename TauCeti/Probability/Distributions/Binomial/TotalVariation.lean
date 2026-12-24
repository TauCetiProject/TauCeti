/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Binomial
import TauCeti.Data.Nat.Choose.Central
import TauCeti.Data.Nat.Choose.Unimodal
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Total variation between consecutive fair binomial laws

The fair binomial law `Bin(n, 1/2)` gives mass `C(n, k) / 2ⁿ` to `k`. One more fair trial moves
it to `Bin(n + 1, 1/2)`, and by Pascal's rule the difference of the masses at `k + 1` is
`(C(n, k + 1) - C(n, k)) / 2ⁿ⁺¹`. Since the row `C(n, ·)` rises to its middle coefficient and
falls back, these differences add up in absolute value to `2 C(n, ⌊n/2⌋) - 2`, and

```text
tvDist Bin(n, 1/2) Bin(n + 1, 1/2) = C(n, ⌊n/2⌋) / 2ⁿ ≤ 1 / √(n + 1),
```

with Mathlib's normalization of `tvDist`, the `ℓ¹` distance of the masses. In particular one
extra fair trial changes the law less and less as `n` grows. This is the estimate behind the
convergence `‖κⁿ(x) - κⁿ⁺¹(x)‖ → 0` for a lazy Markov kernel `κ`, whose `n`-step law is a
mixture of the powers of the moving part with fair binomial weights.

## Main results

* `TauCeti.Probability.binomial_half_real_singleton`: `Bin(n, 1/2)` gives mass `C(n, k) / 2ⁿ`
  to `k`.
* `TauCeti.Probability.tvDist_binomial_half_add_one`:
  `tvDist Bin(n, 1/2) Bin(n + 1, 1/2) = C(n, ⌊n/2⌋) / 2ⁿ`.
* `TauCeti.Probability.tendsto_tvDist_binomial_half_add_one`: this distance tends to `0`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  proof of Lemma 14.16.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace TauCeti.Probability

/-- The fair binomial law `Bin(n, 1/2)` gives mass `C(n, k) / 2ⁿ` to `k`. This includes `k > n`,
where the binomial coefficient vanishes. -/
theorem binomial_half_real_singleton (n k : ℕ) :
    (binomial n unitInterval.half).real {k} = n.choose k / 2 ^ n := by
  rw [binomial_real_singleton, unitInterval.coe_half]
  rcases le_or_gt k n with hk | hk
  · rw [mul_assoc, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_cancel' hk,
      one_div, inv_pow, div_eq_mul_inv]
  · simp [Nat.choose_eq_zero_of_lt hk]

/-- **One more fair trial.** The total variation distance between the fair binomial laws with
`n` and `n + 1` trials is `C(n, ⌊n/2⌋) / 2ⁿ`, in Mathlib's normalization of `tvDist`. -/
theorem tvDist_binomial_half_add_one (n : ℕ) :
    tvDist (binomial n unitInterval.half) (binomial (n + 1) unitInterval.half) =
      n.choose (n / 2) / 2 ^ n := by
  set g : ℕ → ℝ := fun k => |(n.choose (k + 1) : ℝ) - n.choose k| / 2 ^ (n + 1) with hg
  have hpow : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  -- By Pascal's rule the masses at `k + 1` differ by `g k`; at `0` they differ by `1 / 2ⁿ⁺¹`.
  have hzero : |(binomial n unitInterval.half).real {0} -
      (binomial (n + 1) unitInterval.half).real {0}| = 1 / 2 ^ (n + 1) := by
    rw [binomial_half_real_singleton, binomial_half_real_singleton, Nat.choose_zero_right,
      Nat.choose_zero_right, hpow]
    rw [abs_of_nonneg (by field_simp; norm_num)]
    field_simp
    norm_num
  have hsucc (k : ℕ) : |(binomial n unitInterval.half).real {k + 1} -
      (binomial (n + 1) unitInterval.half).real {k + 1}| = g k := by
    rw [binomial_half_real_singleton, binomial_half_real_singleton, Nat.choose_succ_succ', hg,
      hpow]
    dsimp only
    rw [show (n.choose (k + 1) : ℝ) / 2 ^ n - ((n.choose k + n.choose (k + 1) : ℕ) : ℝ) /
        (2 * 2 ^ n) = ((n.choose (k + 1) : ℝ) - n.choose k) / (2 * 2 ^ n) by
      push_cast; field_simp; ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * 2 ^ n)]
  -- Beyond `n + 1` the masses vanish, and the remaining sum telescopes in absolute value.
  have hg0 : ∀ k ∉ range (n + 1), g k = 0 := fun k hk => by
    have hk : n < k := by simpa using hk
    simp [hg, Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (hk.trans k.lt_succ_self)]
  have hsum : ∑ k ∈ range n, |(n.choose (k + 1) : ℝ) - n.choose k| = 2 * n.choose (n / 2) - 2 := by
    exact_mod_cast Nat.sum_range_abs_choose_succ_sub_choose n
  rw [tvDist_eq_tsum_abs_singleton, summable_abs_measureReal_singleton_sub.tsum_eq_zero_add,
    hzero]
  simp only [hsucc]
  rw [tsum_eq_sum hg0, sum_range_succ, hg]
  simp only [← sum_div, hsum, Nat.choose_self, Nat.choose_succ_self, Nat.cast_zero, Nat.cast_one,
    zero_sub, abs_neg, abs_one, hpow]
  field_simp
  ring

/-- One more fair trial changes the fair binomial law less and less: the total variation distance
between `Bin(n, 1/2)` and `Bin(n + 1, 1/2)` tends to `0`. -/
theorem tendsto_tvDist_binomial_half_add_one :
    Tendsto (fun n : ℕ =>
      tvDist (binomial n unitInterval.half) (binomial (n + 1) unitInterval.half)) atTop (𝓝 0) := by
  -- `C(n, ⌊n/2⌋) / 2ⁿ ≤ 1 / √(n + 1)`.
  have hsqrt : Tendsto (fun n : ℕ => (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  refine squeeze_zero (fun n => tvDist_nonneg) (fun n => ?_) hsqrt
  rw [tvDist_binomial_half_add_one, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  exact Nat.choose_middle_mul_sqrt_le_two_pow n

end TauCeti.Probability
