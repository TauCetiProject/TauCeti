/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Basic

import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# Local ball regularization for meromorphic functions

For a Banach space `E` (`[CompleteSpace E]`), a function `f : 𝕜 → E` is meromorphic on an open
set `U` if and only if around every `x ∈ U` there is a ball `Metric.ball x r ⊆ U`, a natural
number `n`, and a function `g` analytic on `Metric.ball x r` such that `g z = (z - x) ^ n • f z`
for all `z ≠ x` in `Metric.ball x r`. The value `f x` is irrelevant. Only the backward direction
(`TauCeti.meromorphicAt_of_ball_analyticOnNhd_pow_smul`) holds without completeness on `E`.

## Main results

* `MeromorphicAt.exists_ball_analyticOnNhd_pow_smul`: a function meromorphic at `x` admits a
  local polynomial-factor regularization analytic on an open ball centered at `x`.
* `TauCeti.meromorphicAt_of_ball_analyticOnNhd_pow_smul`: local ball regularization implies
  meromorphy at `x` without assuming completeness.
* `TauCeti.meromorphicAt_iff_exists_ball_analyticOnNhd_pow_smul`: pointwise characterization of
  meromorphy by local ball regularization.
* `TauCeti.meromorphicOn_iff_exists_ball_analyticOnNhd_pow_smul`: characterization of
  `MeromorphicOn f U` on an open set `U` by local ball regularizations inside `U`.
-/

public section

open Filter Metric

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A function meromorphic at `x` with values in a Banach space admits a polynomial factor
`(z - x) ^ n` such that `(z - x) ^ n • f z` agrees off `x` with a function analytic on a
nonempty open ball around `x`. -/
theorem MeromorphicAt.exists_ball_analyticOnNhd_pow_smul [CompleteSpace E] {f : 𝕜 → E} {x : 𝕜}
    (hf : MeromorphicAt f x) :
    ∃ (n : ℕ) (r : ℝ) (g : 𝕜 → E), 0 < r ∧ AnalyticOnNhd 𝕜 g (ball x r) ∧
      ∀ z ∈ ball x r, z ≠ x → g z = (z - x) ^ n • f z := by
  rcases hf with ⟨n, hn⟩
  obtain ⟨r, hr, hball⟩ := hn.exists_ball_analyticOnNhd
  exact ⟨n, r, fun z ↦ (z - x) ^ n • f z, hr, hball, fun _ _ _ ↦ rfl⟩

namespace TauCeti

/-- If on some open ball around `x`, `(z - x) ^ n • f z` agrees off `x` with a function analytic on
the ball, then `f` is meromorphic at `x`. No completeness assumption on `E` is needed. -/
theorem meromorphicAt_of_ball_analyticOnNhd_pow_smul {f : 𝕜 → E} {x : 𝕜} {n : ℕ} {r : ℝ}
    {g : 𝕜 → E} (hr : 0 < r) (hg : AnalyticOnNhd 𝕜 g (ball x r))
    (hfg : ∀ z ∈ ball x r, z ≠ x → g z = (z - x) ^ n • f z) :
    MeromorphicAt f x := by
  refine ⟨n + 1, ?_⟩
  have hgx : AnalyticAt 𝕜 (fun z ↦ (z - x) • g z) x :=
    (analyticAt_id.sub analyticAt_const).smul (hg x (mem_ball_self hr))
  refine hgx.congr ?_
  filter_upwards [ball_mem_nhds x hr] with z hz
  by_cases hzx : z = x
  · subst hzx
    simp [pow_succ']
  · rw [hfg z hz hzx, smul_smul, ← pow_succ']

/-- A function into a Banach space is meromorphic at `x` if and only if, on some open ball around
`x`, multiplying it by `(z - x) ^ n` agrees off `x` with a function analytic on the ball. The value
`f x` is irrelevant. -/
theorem meromorphicAt_iff_exists_ball_analyticOnNhd_pow_smul [CompleteSpace E] {f : 𝕜 → E} {x : 𝕜} :
    MeromorphicAt f x ↔
      ∃ (n : ℕ) (r : ℝ) (g : 𝕜 → E), 0 < r ∧ AnalyticOnNhd 𝕜 g (ball x r) ∧
        ∀ z ∈ ball x r, z ≠ x → g z = (z - x) ^ n • f z :=
  ⟨MeromorphicAt.exists_ball_analyticOnNhd_pow_smul,
    fun ⟨_, _, _, hr, hg, hfg⟩ ↦ meromorphicAt_of_ball_analyticOnNhd_pow_smul hr hg hfg⟩

/-- On an open set `U`, a Banach-space-valued function satisfies `MeromorphicOn f U` if and only
if every `x ∈ U` has an open ball `Metric.ball x r ⊆ U` on which some `(z - x) ^ n • f z` agrees
off `x` with a function analytic on the ball. -/
theorem meromorphicOn_iff_exists_ball_analyticOnNhd_pow_smul [CompleteSpace E] {f : 𝕜 → E}
    {U : Set 𝕜} (hU : IsOpen U) :
    MeromorphicOn f U ↔
      ∀ x ∈ U, ∃ (n : ℕ) (r : ℝ) (g : 𝕜 → E), 0 < r ∧ ball x r ⊆ U ∧
        AnalyticOnNhd 𝕜 g (ball x r) ∧
        ∀ z ∈ ball x r, z ≠ x → g z = (z - x) ^ n • f z := by
  constructor
  · intro hf x hx
    obtain ⟨n, r₁, g, hr₁, hg, hfg⟩ := (hf x hx).exists_ball_analyticOnNhd_pow_smul
    obtain ⟨r₂, hr₂, hsub⟩ := Metric.isOpen_iff.mp hU x hx
    refine ⟨n, min r₁ r₂, g, lt_min hr₁ hr₂, (ball_subset_ball (min_le_right _ _)).trans hsub,
      hg.mono (ball_subset_ball (min_le_left _ _)), fun z hz hzx ↦ ?_⟩
    exact hfg z (ball_subset_ball (min_le_left _ _) hz) hzx
  · intro h x hx
    obtain ⟨n, r, g, hr, -, hg, hfg⟩ := h x hx
    exact meromorphicAt_of_ball_analyticOnNhd_pow_smul hr hg hfg

end TauCeti
