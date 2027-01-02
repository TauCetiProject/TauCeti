/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic

/-!
# The pivot rational function

For `N : ℕ`, the pivot rational function of `ConformalMappingPartII` §9.7 is
`p_N(x) = x^N / (x^N - 1)` on `ℂ \ μ_N`. The native rational expression is totalized at the
`N`th roots of unity by `TauCeti.pivotMap N x`, which returns `0` when `x^N = 1`; all analytic
statements retain the omitted-root guard `x^N ≠ 1`.

On the guard, `pivotMap N x = x^N/(x^N - 1) = 1 + 1/(x^N - 1)`. The examples `p_2(2) = 4/3` and
`p_2(1) = 0` (the totalized value at the pole `1`) record the totalization. The map is analytic at
every point with `x^N ≠ 1`, and the composition `z ↦ pivotMap N (F z)` is analytic wherever `F`
is analytic and avoids the `N`th roots of unity, in particular for the roots-of-unity covering
`F_N`.

## Main results

* `TauCeti.pivotMap`: the totalized pivot rational function.
* `TauCeti.pivotMap_of_pow_ne_one`, `TauCeti.pivotMap_eq_one_add_of_pow_ne_one`: the formulas on
  the omitted-root guard.
* `TauCeti.pivotMap_zero`, `TauCeti.pivotMap_two_two`, `TauCeti.pivotMap_two_one`: the basic
  values and totalization at the pole.
* `TauCeti.analyticAt_pivotMap_of_pow_ne_one`: analyticity off the roots of unity.
* `TauCeti.analyticOnNhd_pivotMap_comp`: analyticity of `pivotMap N ∘ F` when `F` avoids the roots
  of unity.
-/

public section

noncomputable section

open Complex
open scoped Topology

namespace TauCeti

/-- The totalized pivot rational function `p_N(x) = x^N / (x^N - 1)`; at `x^N = 1` it is set to
`0`, and analytic statements use the guard `x^N ≠ 1`. -/
def pivotMap (N : ℕ) (x : ℂ) : ℂ :=
  if x ^ N = 1 then 0 else x ^ N / (x ^ N - 1)

/-- On the omitted-root guard `x^N ≠ 1`, `pivotMap` is `x^N / (x^N - 1)`. -/
theorem pivotMap_of_pow_ne_one {N : ℕ} {x : ℂ} (h : x ^ N ≠ 1) :
    pivotMap N x = x ^ N / (x ^ N - 1) := by
  simp [pivotMap, h]

/-- On the omitted-root guard, `p_N = 1 + u_N` with `u_N = 1/(x^N - 1)`. -/
theorem pivotMap_eq_one_add_of_pow_ne_one {N : ℕ} {x : ℂ} (h : x ^ N ≠ 1) :
    pivotMap N x = 1 + 1 / (x ^ N - 1) := by
  rw [pivotMap_of_pow_ne_one h]
  have hne : x ^ N - 1 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

/-- The totalized pivot function at `0` vanishes for every `N`. -/
theorem pivotMap_zero (N : ℕ) : pivotMap N 0 = 0 := by
  by_cases hN : N = 0
  · subst N
    simp [pivotMap]
  · simp [pivotMap, zero_pow hN]

/-- `p_2(2) = 4/3`. -/
theorem pivotMap_two_two : pivotMap 2 2 = 4 / 3 := by
  norm_num [pivotMap]

/-- The totalized value at `x = 1`, a genuine pole of `p_2`, is `0`. -/
theorem pivotMap_two_one : pivotMap 2 1 = 0 := by
  norm_num [pivotMap]

/-- Off the roots of unity, the totalized pivot function is analytic. -/
theorem analyticAt_pivotMap_of_pow_ne_one {N : ℕ} {x : ℂ} (h : x ^ N ≠ 1) :
    AnalyticAt ℂ (pivotMap N) x := by
  have hcont : ContinuousAt (fun z : ℂ => z ^ N) x := (continuous_pow N).continuousAt
  have hne : ∀ᶠ z in 𝓝 x, z ^ N ≠ 1 := hcont.eventually_ne h
  have hpow : AnalyticAt ℂ (fun z : ℂ => z ^ N) x := analyticAt_id.pow N
  have hden : AnalyticAt ℂ (fun z : ℂ => z ^ N - 1) x := hpow.sub analyticAt_const
  have hden_ne : x ^ N - 1 ≠ 0 := sub_ne_zero.mpr h
  have hrat : AnalyticAt ℂ (fun z : ℂ => z ^ N / (z ^ N - 1)) x := hpow.div hden hden_ne
  refine hrat.congr ?_
  filter_upwards [hne] with z hz
  exact (pivotMap_of_pow_ne_one hz).symm

/-- The composition `z ↦ pivotMap N (F z)` is analytic wherever `F` is analytic and avoids the
`N`th roots of unity. -/
theorem analyticOnNhd_pivotMap_comp {N : ℕ} {F : ℂ → ℂ} {U : Set ℂ}
    (hF : AnalyticOnNhd ℂ F U) (hFpow : ∀ z ∈ U, (F z) ^ N ≠ 1) :
    AnalyticOnNhd ℂ (fun z => pivotMap N (F z)) U := by
  intro z hz
  exact (analyticAt_pivotMap_of_pow_ne_one (hFpow z hz)).comp (hF z hz)

end TauCeti
