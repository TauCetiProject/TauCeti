/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Sums of principal logarithms of numbers near `1`

Mathlib's `Complex.norm_log_one_add_half_le_self` bounds a single principal logarithm,
`‖log (1 + z)‖ ≤ 3/2 ‖z‖` for `‖z‖ ≤ 1/2`. Summed over a finite family `u` of complex numbers
with `‖uₖ - 1‖ ≤ 1/2`, it bounds `∑ₖ log uₖ`, a logarithm of `∏ₖ uₖ`, by `3/2 ∑ₖ ‖uₖ - 1‖`. This
is the estimate that places an `m`-th root `exp ((∑ₖ log uₖ) / m)` of such a product near `1`.

The real part of `log u` is `-(1 - Re u)` up to an error of order `‖u - 1‖²`. For rows of factors
that tend uniformly to `1`, with `∑ₖ ‖uₖ - 1‖` bounded, a limit `exp (-c)` of the products therefore
gives the limit `c` of the sums `∑ₖ (1 - Re uₖ)`. Applied to characteristic functions, this passes
from the law of a sum of independent variables to a sum over the individual variables.

## Main results

* `Complex.norm_sum_log_le_sum_norm_sub_one`: if `‖uₖ - 1‖ ≤ 1/2` for `k ∈ s`, then
  `‖∑ k ∈ s, log uₖ‖ ≤ 3/2 ∑ k ∈ s, ‖uₖ - 1‖`.
* `Filter.Tendsto.sum_one_sub_re_of_prod`: if `φ n i → 1` uniformly in `i`, with
  `∑ i, ‖φ n i - 1‖` bounded, and `∏ i, φ n i → exp (-c)`, then `∑ i, (1 - Re (φ n i)) → c`.
-/

public section

open Finset

namespace Complex

/-- **The sum of the principal logarithms of numbers near `1`.** If `‖uₖ - 1‖ ≤ 1/2` for every
`k ∈ s`, then `‖∑ k ∈ s, log uₖ‖ ≤ 3/2 ∑ k ∈ s, ‖uₖ - 1‖`. This sums
`Complex.norm_log_one_add_half_le_self` over `s`. -/
theorem norm_sum_log_le_sum_norm_sub_one {ι : Type*} {s : Finset ι} {u : ι → ℂ}
    (hu : ∀ k ∈ s, ‖u k - 1‖ ≤ 1 / 2) :
    ‖∑ k ∈ s, log (u k)‖ ≤ 3 / 2 * ∑ k ∈ s, ‖u k - 1‖ := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
  simpa using norm_log_one_add_half_le_self (hu k hk)

end Complex

open Filter
open scoped Topology

/-- If the factors `φ n i` tend to `1` uniformly in `i` and `∑ i, ‖φ n i - 1‖` is bounded, then
`∏ i, φ n i → exp (-c)` implies `∑ i, (1 - Re (φ n i)) → c`. -/
theorem Filter.Tendsto.sum_one_sub_re_of_prod {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {φ : ∀ n, ι n → ℂ} {M c : ℝ}
    (hprod : Tendsto (fun n ↦ ∏ i, φ n i) atTop (𝓝 (Real.exp (-c) : ℂ)))
    (hM : ∀ᶠ n in atTop, ∑ i, ‖φ n i - 1‖ ≤ M)
    (hsup : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, ‖φ n i - 1‖ ≤ δ) :
    Tendsto (fun n ↦ ∑ i, (1 - (φ n i).re)) atTop (𝓝 c) := by
  have hlog {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) : |Real.log ‖z‖ + (1 - z.re)| ≤ ‖z - 1‖ ^ 2 := by
    have h := Complex.norm_neg_log_one_sub_sub_le (z := 1 - z) (by rwa [norm_sub_rev])
    rw [sub_sub_cancel, norm_sub_rev (1 : ℂ) z] at h
    have hr := (Complex.abs_re_le_norm _).trans h
    rw [Complex.sub_re, Complex.neg_re, Complex.log_re, Complex.sub_re, Complex.one_re,
      sub_eq_add_neg, ← neg_add, abs_neg] at hr
    exact hr
  have hdiff : Tendsto (fun n ↦ ∑ i, (Real.log ‖φ n i‖ + (1 - (φ n i).re))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
    have hδ : 0 < min (1 / 2) (η / (|M| + 1)) := by positivity
    filter_upwards [hM, hsup _ hδ] with n hMn hn
    rw [Real.dist_0_eq_abs]
    calc |∑ i, (Real.log ‖φ n i‖ + (1 - (φ n i).re))|
        ≤ ∑ i, η / (|M| + 1) * ‖φ n i - 1‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (hlog ((hn i).trans (min_le_left _ _))).trans ?_
          rw [sq]
          gcongr
          exact (hn i).trans (min_le_right _ _)
      _ ≤ η / (|M| + 1) * |M| := by
          rw [← Finset.mul_sum]
          gcongr
          exact hMn.trans (le_abs_self M)
      _ < η := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          linarith
  have hnorm := hprod.norm
  rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] at hnorm
  have hlim := hdiff.sub (hnorm.log (Real.exp_pos _).ne')
  rw [Real.log_exp, zero_sub, neg_neg] at hlim
  refine hlim.congr' ?_
  filter_upwards [hsup (1 / 2) one_half_pos] with n hn
  have hne i : ‖φ n i‖ ≠ 0 := fun h0 ↦ by
    have := hn i
    rw [norm_eq_zero.1 h0, zero_sub, norm_neg, norm_one] at this
    linarith
  rw [norm_prod, Real.log_prod fun i _ ↦ hne i, Finset.sum_add_distrib, add_sub_cancel_left]
