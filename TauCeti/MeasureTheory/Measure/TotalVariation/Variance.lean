/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Total variation from a distinguishing statistic

A square-integrable statistic whose means under two probability measures are far apart compared with
its standard deviations shows that the measures are far apart in total variation: by Chebyshev's
inequality each measure concentrates near its own mean, and the two neighbourhoods are disjoint.
This is the usual way to bound the mixing time of a Markov chain from below.

## Main results

* `MeasureTheory.one_sub_four_mul_variance_add_div_sq_le_tvDist_div_two`: if the means of `f` under
  `μ` and `ν` differ, then
  `1 - 4 (Var[f; μ] + Var[f; ν]) / (μ[f] - ν[f]) ^ 2 ≤ tvDist μ ν / 2`.

If moreover both variances are at most `σ ^ 2` and `|μ[f] - ν[f]| ≥ r σ` with `r, σ > 0`, the left
side is at least `1 - 8 / r ^ 2`, which is the form in the reference.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Proposition 7.9.
-/

public section

open ProbabilityTheory

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- **Total variation from a distinguishing statistic.** If a square-integrable statistic `f` has
different means under the probability measures `μ` and `ν`, then their total variation distance,
normalized to lie in `[0, 1]`, is at least
`1 - 4 (Var[f; μ] + Var[f; ν]) / (μ[f] - ν[f]) ^ 2`. -/
theorem one_sub_four_mul_variance_add_div_sq_le_tvDist_div_two [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : α → ℝ} (hμ : MemLp f 2 μ) (hν : MemLp f 2 ν)
    (h : μ[f] ≠ ν[f]) :
    1 - 4 * (Var[f; μ] + Var[f; ν]) / (μ[f] - ν[f]) ^ 2 ≤ tvDist μ ν / 2 := by
  set c := |μ[f] - ν[f]| / 2 with hc
  have hc0 : 0 < c := by
    have := abs_pos.2 (sub_ne_zero.2 h)
    positivity
  -- Chebyshev's inequality for each measure, at half the distance between the means.
  have cheb (ρ : Measure α) [IsProbabilityMeasure ρ] (hρ : MemLp f 2 ρ) :
      ρ.real {x | c ≤ |f x - ρ[f]|} ≤ Var[f; ρ] / c ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg f ρ) (sq_nonneg c))
      (meas_ge_le_variance_div_sq hρ hc0)
  set A := {x | c ≤ |f x - μ[f]|}
  -- A point close to the mean under `μ` is far from the mean under `ν`.
  have hsub : Aᶜ ⊆ {x | c ≤ |f x - ν[f]|} := fun x hx ↦ by
    have hx' : |f x - μ[f]| < c := not_le.1 hx
    have htri := abs_sub_le μ[f] (f x) ν[f]
    rw [abs_sub_comm μ[f] (f x)] at htri
    rw [Set.mem_ofPred_eq]
    linarith
  have hA : 1 ≤ ν.real A + ν.real Aᶜ := by
    simpa using measureReal_union_le (μ := ν) A Aᶜ
  have hAc := (measureReal_mono (μ := ν) hsub).trans (cheb ν hν)
  have htv := (abs_le.1 (abs_measureReal_sub_le_tvDist_div_two (μ := μ) (ν := ν) (by simp) A)).1
  have hsq : 4 * (Var[f; μ] + Var[f; ν]) / (μ[f] - ν[f]) ^ 2 =
      Var[f; μ] / c ^ 2 + Var[f; ν] / c ^ 2 := by
    rw [hc, div_pow, sq_abs, div_div_eq_mul_div, div_div_eq_mul_div, ← add_div]
    congr 1
    ring
  rw [hsq]
  linarith [cheb μ hμ]

end MeasureTheory
