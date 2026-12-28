/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.Separation
import TauCeti.Analysis.SpecialFunctions.Log.ScaledExp

/-!
# Mixing from a coupon-collector bound on the separation distance

The number of independent uniform draws from `n` coupons needed to see all of them exceeds `t` with
probability at most `n (1 - 1/n) ^ t`. Several chains have a strong stationary time with this tail,
so that their separation distance satisfies

```text
s_x(t) ≤ n (1 - 1/n) ^ t   for every x and t.
```

This file converts that bound into statements about total variation: the distance to stationarity is
at most `exp (-c)` once `t ≥ n log n + c n`, and the mixing time is at most
`⌈n log n + n log (1/ε)⌉₊`.

## Main statements

* `ProbabilityTheory.Kernel.tvToStationary_le_mul_exp_neg_of_sepDist_le`: `d(t) ≤ n exp (-t/n)`.
* `ProbabilityTheory.Kernel.tvToStationary_le_exp_neg_of_sepDist_le`: `d(t) ≤ exp (-c)` for
  `t ≥ n log n + c n`.
* `ProbabilityTheory.Kernel.mixingTime_le_ceil_mul_log_of_sepDist_le`: the bound on the mixing time.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Proposition 2.4 and Lemma 6.12.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {κ : Kernel α α}
  [IsMarkovKernel κ] {π : Measure α} [IsProbabilityMeasure π] {n : ℕ} [NeZero n]

/-- If the separation distance is at most `n (1 - 1/n) ^ t` for every starting point, then the
distance to stationarity at time `t` is at most `n exp (-t/n)`. -/
theorem tvToStationary_le_mul_exp_neg_of_sepDist_le {t : ℕ}
    (h : ∀ x, κ.sepDist π x t ≤ n * (1 - 1 / (n : ℝ)) ^ t) :
    κ.tvToStationary π t ≤ n * Real.exp (-((n : ℝ)⁻¹ * t)) := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure π
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 NeZero.one_le
  rw [tvToStationary_def]
  refine ciSup_le fun x ↦ (tvDist_pow_apply_div_two_le_sepDist.trans (h x)).trans ?_
  rw [mul_comm (n : ℝ)⁻¹, ← mul_neg, Real.exp_natCast_mul, one_div]
  gcongr
  · exact sub_nonneg.2 (inv_le_one_of_one_le₀ hn)
  · exact Real.one_sub_le_exp_neg _

/-- If the separation distance is at most `n (1 - 1/n) ^ t` for every starting point, and
`t ≥ n log n + c n`, then the distance to stationarity at time `t` is at most `exp (-c)`. -/
theorem tvToStationary_le_exp_neg_of_sepDist_le {t : ℕ} {c : ℝ}
    (h : ∀ x, κ.sepDist π x t ≤ n * (1 - 1 / (n : ℝ)) ^ t) (ht : n * Real.log n + c * n ≤ t) :
    κ.tvToStationary π t ≤ Real.exp (-c) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have ht' : Real.log n + c ≤ (n : ℝ)⁻¹ * t := by
    rw [le_inv_mul_iff₀ hn]
    linarith
  calc κ.tvToStationary π t ≤ n * Real.exp (-((n : ℝ)⁻¹ * t)) :=
        tvToStationary_le_mul_exp_neg_of_sepDist_le h
    _ ≤ n * Real.exp (-(Real.log n + c)) := by gcongr
    _ = Real.exp (-c) := by
      rw [Real.exp_neg_log_add hn, mul_div_cancel₀ _ hn.ne']

/-- If the separation distance is at most `n (1 - 1/n) ^ t` for every starting point and time,
then for `ε > 0` the mixing time is at most `⌈n log n + n log (1/ε)⌉₊`. -/
theorem mixingTime_le_ceil_mul_log_of_sepDist_le {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x (t : ℕ), κ.sepDist π x t ≤ n * (1 - 1 / (n : ℝ)) ^ t) :
    κ.mixingTime π ε ≤ ⌈n * Real.log n + n * Real.log (1 / ε)⌉₊ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hmix := mixingTime_le_ceil_log_sub_log_div (inv_pos.2 hn) hε fun t ↦
    tvToStationary_le_mul_exp_neg_of_sepDist_le (κ := κ) (π := π) fun x ↦ h x t
  have hlog : (Real.log n - Real.log ε) / (n : ℝ)⁻¹ =
      n * Real.log n + n * Real.log (1 / ε) := by
    rw [div_inv_eq_mul, one_div, Real.log_inv]
    ring
  rwa [hlog] at hmix

end ProbabilityTheory.Kernel
