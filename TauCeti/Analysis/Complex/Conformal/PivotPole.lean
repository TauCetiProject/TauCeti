/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Poles of the pivot rational expression

For `N ≥ 2`, consider the rational expression `z ↦ z^N/(z^N - 1)`. In Lean the value at `z^N = 1`
is `0`, because division by zero is `0`; this agrees with the totalized pivot map of §9.7. On the
guard `z^N ≠ 1` the expression is analytic. At every `N`th root of unity `ζ` it is not analytic:
along the sequence `z_n = ζ * (1 + 1/(n+1)) → ζ` we have `z_n^N ≠ 1` and
`(z_n^N - 1) * (z_n^N/(z_n^N - 1)) = z_n^N → 1`, whereas analyticity at `ζ` would give the limit
`(ζ^N - 1) * (ζ^N/(ζ^N - 1)) = 0` by continuity, a contradiction.

Consequently the set of non-analytic points (the poles) of the expression is exactly the set of
`N`th roots of unity.

## Main results

* `TauCeti.analyticAt_pivotRat_of_pow_ne_one`: analyticity off the roots of unity.
* `TauCeti.not_analyticAt_pivotRat_of_pow_eq_one`: non-analyticity at every root of unity for
  `N ≥ 2`.
* `TauCeti.poleSet_pivotRat`: the set of non-analytic points is `{x | x^N = 1}` for `N ≥ 2`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Topology

namespace TauCeti

/-- Off the roots of unity, the pivot rational expression `z ↦ z^N/(z^N - 1)` is analytic. -/
theorem analyticAt_pivotRat_of_pow_ne_one {N : ℕ} {x : ℂ} (hx : x ^ N ≠ 1) :
    AnalyticAt ℂ (fun z : ℂ => z ^ N / (z ^ N - 1)) x := by
  have hpow : AnalyticAt ℂ (fun z : ℂ => z ^ N) x := analyticAt_id.pow N
  have hden : AnalyticAt ℂ (fun z : ℂ => z ^ N - 1) x := hpow.sub analyticAt_const
  exact hpow.div hden (sub_ne_zero.mpr hx)

/-- The value of the pivot rational expression at a root of unity is `0` (division by zero). -/
private lemma pivotRat_at_root {N : ℕ} {ζ : ℂ} (hζ : ζ ^ N = 1) :
    ζ ^ N / (ζ ^ N - 1) = 0 := by
  simp [hζ]

/-- At every `N`th root of unity and `N ≥ 2`, the pivot rational expression is not analytic. -/
theorem not_analyticAt_pivotRat_of_pow_eq_one {N : ℕ} (hN : 2 ≤ N) {ζ : ℂ} (hζ : ζ ^ N = 1) :
    ¬ AnalyticAt ℂ (fun z : ℂ => z ^ N / (z ^ N - 1)) ζ := by
  intro h
  have hpowcont : ContinuousAt (fun z : ℂ => z ^ N) ζ := (continuous_pow N).continuousAt
  have hcont : ContinuousAt (fun z : ℂ => z ^ N / (z ^ N - 1)) ζ := h.continuousAt
  -- The sequence `z n = ζ * (1 + 1/(n + 1))` tends to `ζ` and satisfies `z n ^ N ≠ 1`.
  let u : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1)
  let z : ℕ → ℂ := fun n => ζ * (u n : ℂ)
  have hu : Tendsto u atTop (𝓝 1) := by
    simpa [u, one_div] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have huC : Tendsto (fun n => (u n : ℂ)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hu
  have hz : Tendsto z atTop (𝓝 ζ) := by
    simpa [z] using tendsto_const_nhds.mul huC
  have hzpow : Tendsto (fun n => z n ^ N) atTop (𝓝 1) := by
    simpa [Function.comp_def, hζ] using hpowcont.tendsto.comp hz
  have hzpow_ne (n : ℕ) : z n ^ N ≠ 1 := by
    have hgt : 1 < u n := by
      dsimp [u]
      have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith
    have hreal : (u n) ^ N ≠ 1 :=
      ne_of_gt (one_lt_pow₀ hgt (by omega))
    have hcast : (u n : ℂ) ^ N = ((u n) ^ N : ℂ) := by
      rw [← Complex.ofReal_pow]
    dsimp [z]
    rw [mul_pow, hζ, one_mul, hcast]
    exact_mod_cast hreal
  have hprod_lim : Tendsto (fun n => (z n ^ N - 1) * (z n ^ N / (z n ^ N - 1))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n => z n ^ N - 1) atTop (𝓝 0) := by
      simpa [sub_self] using hzpow.sub (tendsto_const_nhds (x := (1 : ℂ)))
    have hf : Tendsto (fun n => z n ^ N / (z n ^ N - 1)) atTop (𝓝 0) := by
      have := hcont.tendsto.comp hz
      simpa [Function.comp_def, pivotRat_at_root hζ] using this
    simpa using hsub.mul hf
  have hprod_eq : ∀ n : ℕ, (z n ^ N - 1) * (z n ^ N / (z n ^ N - 1)) = z n ^ N := by
    intro n
    have hd : z n ^ N - 1 ≠ 0 := sub_ne_zero.mpr (hzpow_ne n)
    field_simp [hd]
  have hprod_lim' : Tendsto (fun n => (z n ^ N - 1) * (z n ^ N / (z n ^ N - 1))) atTop (𝓝 1) := by
    simpa [hprod_eq] using hzpow
  have h01 : (0 : ℂ) = 1 := tendsto_nhds_unique hprod_lim hprod_lim'
  norm_num at h01

/-- For `N ≥ 2`, the set of non-analytic points of the pivot rational expression is exactly the
set of `N`th roots of unity. -/
theorem poleSet_pivotRat {N : ℕ} (hN : 2 ≤ N) :
    {x : ℂ | ¬ AnalyticAt ℂ (fun z : ℂ => z ^ N / (z ^ N - 1)) x} = {x : ℂ | x ^ N = 1} := by
  ext x
  constructor
  · intro hx
    by_contra h
    exact hx (analyticAt_pivotRat_of_pow_ne_one h)
  · intro hx
    exact not_analyticAt_pivotRat_of_pow_eq_one hN hx

end TauCeti
