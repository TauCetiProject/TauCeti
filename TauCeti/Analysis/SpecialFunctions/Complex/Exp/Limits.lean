/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Limits of the complex exponential

As `Re ζ → +∞`, `exp ζ` tends to infinity (Mathlib's `Complex.tendsto_exp_comap_re_atTop`), so
`exp (-ζ)` tends to `0`. In the logarithmic coordinate `z = exp ζ` this is `z⁻¹ → 0` as
`z → ∞`. On a finite index set `s`, `exp (t * f a)` is uniformly close to `1` on `s` for small
positive `t`.

## Main results

* `Complex.tendsto_exp_neg_comap_re_atTop`: `exp (-ζ) → 0` as `Re ζ → +∞`.
* `Complex.exists_pos_forall_mem_norm_exp_mul_sub_one_lt`: for a finite set `s` and `f : α → ℂ`,
  there exists `t > 0` such that `‖exp (t * f a) - 1‖ < ε` for all `a ∈ s`.
-/

public section

open Filter
open scoped Topology

namespace Complex

/-- `exp (-ζ)` tends to `0` as `Re ζ → +∞`. -/
theorem tendsto_exp_neg_comap_re_atTop :
    Tendsto (fun ζ ↦ exp (-ζ)) (comap re atTop) (𝓝 0) := by
  simpa only [Function.comp_def, exp_neg] using
    tendsto_inv₀_cobounded.comp tendsto_exp_comap_re_atTop

/-- For a finite set `s` and a function `f : α → ℂ`, for every `ε > 0` there exists `t > 0` such
that `exp (t * f a)` lies within `ε` of `1` for every `a ∈ s`. -/
theorem exists_pos_forall_mem_norm_exp_mul_sub_one_lt {α : Type*} (s : Finset α) (f : α → ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ a ∈ s, ‖exp ((t : ℂ) * f a) - 1‖ < ε := by
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ a ∈ s, ‖exp ((t : ℂ) * f a) - 1‖ < ε := by
    refine (Filter.eventually_all_finset s).mpr fun a _ ↦ ?_
    have hcont : Continuous fun t : ℝ ↦ exp ((t : ℂ) * f a) := by fun_prop
    have ht0 : Tendsto (fun t : ℝ ↦ exp ((t : ℂ) * f a)) (𝓝 0) (𝓝 1) := by
      simpa using (hcont.continuousAt (x := 0)).tendsto
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp ht0 ε hε
  exact (Filter.Eventually.and (f := 𝓝[>] (0 : ℝ)) self_mem_nhdsWithin
    (eventually_nhdsWithin_of_eventually_nhds hev)).exists

end Complex
