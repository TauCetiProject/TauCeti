/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Order.Northcott.Enumeration

/-!
# Enumerating the zeros of an analytic function by increasing norm

Let `g` be analytic on the whole of a proper preconnected field, such as `ℝ` or `ℂ`, and not
identically zero. Only finitely many zeros of `g` lie in a bounded set, so any infinite set `S` of
zeros of `g`, for instance the zeros of an entire function in a quadrant or a sector, is listed by a
sequence `z₀, z₁, …` in which every element of `S` occurs exactly once and
`‖z₀‖ ≤ ‖z₁‖ ≤ ⋯`. Zeros of equal norm are listed in an arbitrary order. By
`AnalyticOnNhd.tendsto_norm_cofinite_atTop_of_injective_of_eq_zero`, `‖zₙ‖ → ∞` along any such
sequence.

## Main results

* `AnalyticOnNhd.exists_injective_monotone_norm_range_eq`: the enumeration exists.
-/

public section

open Function Metric Set

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] [PreconnectedSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Enumeration of zeros by increasing norm.** If `g` is analytic on the whole of a proper
preconnected field and nonzero somewhere, then any infinite set `S` of zeros of `g` is listed by a
sequence without repetitions and with nondecreasing norms. -/
theorem AnalyticOnNhd.exists_injective_monotone_norm_range_eq {g : 𝕜 → E} {x : 𝕜}
    (hg : AnalyticOnNhd 𝕜 g univ) (hgx : g x ≠ 0) {S : Set 𝕜} (hS : ∀ z ∈ S, g z = 0)
    (hinf : S.Infinite) :
    ∃ z : ℕ → 𝕜, Injective z ∧ Monotone (fun n ↦ ‖z n‖) ∧ range z = S :=
  TauCeti.exists_injective_monotone_comp_range_eq_of_finite_sep_le hinf norm fun R ↦
    (hg.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (mem_univ x) hgx
      (isCompact_closedBall 0 R) (subset_univ _)).subset fun z hz ↦
        ⟨mem_closedBall_zero_iff.2 hz.2, hS z hz.1⟩
