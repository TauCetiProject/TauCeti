/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Deriv

/-!
# Continuity of an L-series on a closed half-plane of summability

If a Dirichlet series is summable at `s`, then at every point `z` with `s.re ≤ z.re` its terms
have norms at most those of the terms at `s`, so the series converges uniformly on the closed
half-plane `{z | s.re ≤ z.re}` and `LSeries a` is continuous there. Continuity along the vertical
line `s + ℝ * I` and from the right along the real axis are special cases.

Mathlib's `LSeries_differentiableOn` gives more, but only *strictly* inside the half-plane of
absolute convergence: it needs `abscissaOfAbsConv a < s.re`, whereas `LSeriesSummable a s` only
gives `abscissaOfAbsConv a ≤ s.re`. The line through a point of summability may therefore be the
boundary line of that half-plane, which is exactly the situation in the Wiener--Ikehara argument.

## Main results

* `LSeriesSummable.continuousOn_LSeries`: `LSeries a` is continuous on the closed half-plane
  `{z | s.re ≤ z.re}` whenever `LSeriesSummable a s`.
* `LSeriesSummable.norm_LSeries_le`: on the same closed half-plane, `‖LSeries a z‖` is at most
  `∑' n, ‖LSeries.term a s n‖`.
* `LSeriesSummable.isBounded_image`: the image of the same closed half-plane under
  `LSeries a` is bounded.
* `TauCeti.LSeries.continuous_vertical`: `fun t : ℝ ↦ LSeries a (s + t * I)` is continuous, with no
  summability hypothesis (when `LSeriesSummable a s` fails the function is identically `0`).
* `TauCeti.LSeries.continuous_term_vertical`: `fun t : ℝ ↦ LSeries.term a (s + t * I) n` is
  continuous along any vertical line.
* `LSeriesSummable.tendsto_LSeries_nhdsGE`: at a real point of summability `σ`, the values of
  `LSeries a` along the real half-line `[σ, ∞)` tend to its value at `σ`.
-/

public section

namespace LSeriesSummable

open Complex Filter Topology

variable {a : ℕ → ℂ} {s : ℂ}

/-- A Dirichlet series summable at `s` is continuous on the closed half-plane
`{z | s.re ≤ z.re}`, including its boundary line `{z | z.re = s.re}`. When
`s.re = abscissaOfAbsConv a`, Mathlib's `LSeries_differentiableOn` says nothing on that line. -/
theorem continuousOn_LSeries (hs : LSeriesSummable a s) :
    ContinuousOn (LSeries a) {z : ℂ | s.re ≤ z.re} :=
  continuousOn_tsum
    (fun n z _ ↦ (LSeries.hasDerivAt_term a n z).continuousAt.continuousWithinAt)
    (summable_norm_iff.mpr hs) (fun n _ hz ↦ LSeries.norm_term_le_of_re_le_re a hz n)

/-- A Dirichlet series summable at `s` is bounded on the closed half-plane `{z | s.re ≤ z.re}` by
the sum of the norms of its terms at `s`. -/
theorem norm_LSeries_le (hs : LSeriesSummable a s) {z : ℂ} (hz : s.re ≤ z.re) :
    ‖LSeries a z‖ ≤ ∑' n, ‖LSeries.term a s n‖ := by
  have hz' : LSeriesSummable a z := hs.of_re_le_re hz
  exact (norm_tsum_le_tsum_norm hz'.norm).trans
    (hz'.norm.tsum_le_tsum (fun n ↦ LSeries.norm_term_le_of_re_le_re a hz n) hs.norm)

/-- A summable Dirichlet series is bounded on the closed half-plane to the right of a point of
summability. -/
theorem isBounded_image (hs : LSeriesSummable a s) :
    Bornology.IsBounded (Set.image (LSeries a) {z : ℂ | s.re ≤ z.re}) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨∑' n, ‖LSeries.term a s n‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hs.norm_LSeries_le hz

/-- Approaching a real point of summability `σ` along the real half-line `[σ, ∞)`, the values of
a Dirichlet series converge to its value at `σ`. -/
theorem tendsto_LSeries_nhdsGE {σ : ℝ} (hs : LSeriesSummable a σ) :
    Tendsto (fun τ : ℝ ↦ LSeries a τ) (𝓝[≥] σ) (𝓝 (LSeries a σ)) :=
  (hs.continuousOn_LSeries σ (by simp)).tendsto.comp <|
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun τ hτ ↦ by simpa using hτ

end LSeriesSummable

namespace TauCeti.LSeries

open Complex

/-- A Dirichlet series is continuous along any vertical line `{s + t * I | t : ℝ}`. If it is
summable at `s` this is `continuousOn_LSeries`; otherwise it is summable at no point of the line,
so it vanishes identically. -/
theorem continuous_vertical (a : ℕ → ℂ) (s : ℂ) :
    Continuous fun t : ℝ ↦ LSeries a (s + t * I) := by
  by_cases hs : LSeriesSummable a s
  · exact hs.continuousOn_LSeries.comp_continuous (by fun_prop) fun t ↦ by simp
  · have h0 (t : ℝ) : LSeries a (s + t * I) = 0 :=
      LSeries.eq_zero_of_not_LSeriesSummable _ _
        fun h ↦ hs ((LSeriesSummable_iff_of_re_eq_re (by simp)).mp h)
    simp only [h0]
    exact continuous_const

/-- Each `L`-series term `t ↦ LSeries.term a (s + t * I) n` is continuous along any vertical
line. -/
theorem continuous_term_vertical (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    Continuous fun t : ℝ ↦ LSeries.term a (s + t * I) n := by
  have hline : Continuous fun t : ℝ ↦ s + (t : ℂ) * I := by fun_prop
  exact continuous_iff_continuousAt.mpr fun t ↦ ContinuousAt.comp
    (g := fun z : ℂ ↦ LSeries.term a z n)
    (LSeries.hasDerivAt_term a n (s + (t : ℂ) * I)).continuousAt hline.continuousAt

end TauCeti.LSeries
