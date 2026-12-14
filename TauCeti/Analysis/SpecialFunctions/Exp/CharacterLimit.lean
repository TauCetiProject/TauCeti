/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.CountablyGenerated

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Limits of the characters `exp (i u x)`

Let `(mₙ)` be a family of reals, indexed along a filter, such that `exp (i u mₙ)` converges to a
limit `ψ u` for every real `u`. This file records two facts about such families.

* If `ψ` is continuous with `ψ 0 = 1`, then `(mₙ)` is eventually bounded: averaging over
  `u ∈ [0, a]` for small `a`, the averages of `exp (i u mₙ)` stay away from `0`, while they are
  at most `2 / (a |mₙ|)` by `TauCeti.norm_integral_cexp_le_of_ne_zero`.
* Every cluster point `m'` of `(mₙ)` satisfies `ψ u = exp (i u m')`.

Together they show that the `mₙ` converge, the form in which they identify the means of a
convergent family of Gaussian laws.

## Main declarations

* `TauCeti.exists_eventually_abs_le_of_tendsto_cexp`: `(mₙ)` is eventually bounded when the
  limit `ψ` is continuous with `ψ 0 = 1`.
* `TauCeti.eq_cexp_of_mapClusterPt`: `ψ u = exp (i u m')` for every cluster point `m'` of `(mₙ)`.
-/

public section

open MeasureTheory Filter Topology Complex
open scoped Interval

namespace TauCeti

variable {ι : Type*} {l : Filter ι}

/-- If `exp (i u mₙ)` converges for every `u` to a limit `ψ u` with `ψ` continuous and
`ψ 0 = 1`, then the family `mₙ` is eventually bounded. -/
theorem exists_eventually_abs_le_of_tendsto_cexp [l.IsCountablyGenerated] {m : ι → ℝ}
    {ψ : ℝ → ℂ} (hψ : Continuous ψ) (hψ0 : ψ 0 = 1)
    (h : ∀ u : ℝ, Tendsto (fun n ↦ cexp (u * m n * I)) l (𝓝 (ψ u))) :
    ∃ R, ∀ᶠ n in l, |m n| ≤ R := by
  -- Choose `a > 0` with `‖ψ u - 1‖ ≤ 1 / 2` on `[0, a]`.
  obtain ⟨δ, hδ, hψδ⟩ := Metric.continuousAt_iff.1 (hψ.continuousAt (x := 0)) (1 / 2) (by norm_num)
  set a := δ / 2 with ha
  have ha0 : 0 < a := by positivity
  have hψa : ∀ u ∈ Ι (0 : ℝ) a, ‖ψ u - 1‖ ≤ 1 / 2 := by
    intro u hu
    rw [Set.uIoc_of_le ha0.le] at hu
    have hu' : dist u 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
      linarith [hu.2]
    simpa [hψ0, dist_eq_norm] using (hψδ hu').le
  -- The average of `ψ` over `[0, a]` has norm at least `a / 2`.
  have hJ : a / 2 ≤ ‖∫ u in (0 : ℝ)..a, ψ u‖ := by
    have hsub : ‖(∫ u in (0 : ℝ)..a, ψ u) - a‖ ≤ 1 / 2 * a := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hψa
      rw [intervalIntegral.integral_sub (hψ.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, real_smul, mul_one] at h1
      rwa [abs_of_pos ha0] at h1
    have := norm_sub_norm_le (a : ℂ) (∫ u in (0 : ℝ)..a, ψ u)
    rw [norm_sub_rev, norm_real, Real.norm_eq_abs, abs_of_pos ha0] at this
    linarith
  -- The averages of `u ↦ exp (i u mₙ)` converge to the average of `ψ`.
  have hI : Tendsto (fun n ↦ ∫ u in (0 : ℝ)..a, cexp (u * m n * I)) l
      (𝓝 (∫ u in (0 : ℝ)..a, ψ u)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
      (Eventually.of_forall fun n ↦ (by fun_prop : Continuous fun u : ℝ ↦
        cexp (u * m n * I)).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun u _ ↦ by
        rw [← ofReal_mul, norm_exp_ofReal_mul_I])
      intervalIntegrable_const (Eventually.of_forall fun u _ ↦ h u)
  have hev : ∀ᶠ n in l, a / 4 < ‖∫ u in (0 : ℝ)..a, cexp (u * m n * I)‖ :=
    hI.norm.eventually (lt_mem_nhds (by linarith))
  refine ⟨8 / a, hev.mono fun n hn ↦ ?_⟩
  rcases eq_or_ne (m n) 0 with h0 | h0
  · rw [h0, abs_zero]
    positivity
  · have hle := hn.trans_le
      (by simpa only [ofReal_mul] using norm_integral_cexp_le_of_ne_zero h0 0 a)
    have hpos : 0 < |m n| := abs_pos.2 h0
    rw [lt_div_iff₀ hpos] at hle
    rw [le_div_iff₀ ha0]
    linarith

/-- If `exp (i u mₙ)` converges to `ψ u`, then `ψ u = exp (i u m')` for every cluster point `m'`
of `(mₙ)`. -/
theorem eq_cexp_of_mapClusterPt {m : ι → ℝ} {ψ : ℝ → ℂ} {m' : ℝ}
    (h : ∀ u : ℝ, Tendsto (fun n ↦ cexp (u * m n * I)) l (𝓝 (ψ u))) (hm' : MapClusterPt m' l m)
    (u : ℝ) : ψ u = cexp (u * m' * I) :=
  (eq_of_nhds_neBot <| (hm'.tendsto_comp
    ((by fun_prop : Continuous fun x : ℝ ↦ cexp (u * x * I)).tendsto m')).neBot.mono
      (inf_le_inf_left _ (h u))).symm

end TauCeti

end
