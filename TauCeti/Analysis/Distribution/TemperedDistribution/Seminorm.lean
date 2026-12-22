/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Tempered distributions are bounded by finitely many Schwartz seminorms

A tempered distribution `T` with values in a normed space is continuous on Schwartz space, so it
is bounded by a constant times a finite sum of the Schwartz seminorms
`p_{k,n}(f) = sup ‖x‖ ^ k ‖D^n f(x)‖`. In particular `T` has finite order: there is an `N` such
that `T (g i) → 0` along every family of Schwartz functions `g i` whose seminorms `p_{k,n}` with
`n ≤ N` all tend to zero.

## Main declarations

* `TemperedDistribution.exists_norm_le_sum_seminorm`: `‖T f‖ ≤ c ∑_{(k, n) ∈ S} p_{k,n}(f)`.
* `TemperedDistribution.exists_tendsto_zero_of_tendsto_seminorm`: `T` has finite order.
-/

public section

open Filter
open scoped Topology SchwartzMap

namespace TemperedDistribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Tempered distributions are bounded by finitely many Schwartz seminorms.** For a tempered
distribution `T` there are a finite set `S` of pairs `(k, n)` and a constant `c ≥ 0` with
`‖T f‖ ≤ c ∑_{(k, n) ∈ S} p_{k,n}(f)` for every Schwartz function `f`. -/
theorem exists_norm_le_sum_seminorm (T : 𝓢'(E, F)) :
    ∃ (S : Finset (ℕ × ℕ)) (c : ℝ), 0 ≤ c ∧
      ∀ f : 𝓢(E, ℂ), ‖T f‖ ≤ c * ∑ i ∈ S, SchwartzMap.seminorm ℂ i.1 i.2 f := by
  have hq : Continuous ((normSeminorm ℂ F).comp (T : 𝓢(E, ℂ) →L[ℂ] F).toLinearMap) :=
    continuous_norm.comp (T : 𝓢(E, ℂ) →L[ℂ] F).continuous
  obtain ⟨S, c, -, hc⟩ := Seminorm.bound_sum_of_continuous (schwartz_withSeminorms ℂ E ℂ) _ hq
  exact ⟨S, c, c.val_nonneg, fun f ↦
    (hc f).trans_eq (by simp [schwartzSeminormFamily, NNReal.smul_def])⟩

/-- **Tempered distributions have finite order.** For a tempered distribution `T` there is an `N`
such that `T (g i) → 0` along every family of Schwartz functions `g i` whose seminorms
`p_{k,n}(g i)` with `n ≤ N` all tend to zero. -/
theorem exists_tendsto_zero_of_tendsto_seminorm (T : 𝓢'(E, F)) :
    ∃ N : ℕ, ∀ {ι : Type*} {l : Filter ι} {g : ι → 𝓢(E, ℂ)},
      (∀ k n, n ≤ N → Tendsto (fun i ↦ SchwartzMap.seminorm ℝ k n (g i)) l (𝓝 0)) →
        Tendsto (fun i ↦ T (g i)) l (𝓝 0) := by
  obtain ⟨S, c, -, hc⟩ := T.exists_norm_le_sum_seminorm
  refine ⟨S.sup Prod.snd, fun {_ _ g} hg ↦ squeeze_zero_norm (fun i ↦ hc (g i)) ?_⟩
  simpa [SchwartzMap.seminorm_eq_seminorm ℂ ℝ] using (tendsto_finsetSum S fun i hi ↦
    hg i.1 i.2 (Finset.le_sup (f := Prod.snd) hi)).const_mul c

end TemperedDistribution
