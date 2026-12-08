/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.CutoffStraightening
import TauCeti.Topology.Algebra.Order.Round

/-!
# Periodic cut-offs through the signed distance to the nearest integer

For a cut-off profile `χ : ℝ → ℝ` vanishing outside `(-R, R)` and a width `ε > 0`, the weight
`x ↦ χ((x - round x) / ε)` is `1`-periodic, since `x - round x` is the signed distance from `x` to
the nearest integer. It vanishes near every point at distance more than `R ε` from the integers
(`TauCeti.eventually_comp_sub_round_div_eq_zero`), and is nonzero only within `R ε` of the nearest
integer (`TauCeti.abs_sub_round_lt_of_comp_sub_round_div_ne_zero`). When `R ε < 1 / 2` the weight
therefore vanishes near the half-integers, where rounding jumps, and elsewhere rounding is locally
constant, so the weight is as smooth as `χ` (`TauCeti.contDiff_comp_sub_round_div`).
-/

public section

open Filter
open scoped Topology

namespace TauCeti

variable {χ : ℝ → ℝ} {R ε : ℝ}

/-- If `χ` vanishes outside `(-R, R)` and every integer lies at distance at least `a > R ε` from
`x`, the weight `χ((y - round y) / ε)` vanishes for `y` near `x`. -/
theorem eventually_comp_sub_round_div_eq_zero {a x : ℝ} (hχR : ∀ u, R ≤ |u| → χ u = 0)
    (hε : 0 < ε) (hRa : R * ε < a) (hx : ∀ j : ℤ, a ≤ |x - j|) :
    ∀ᶠ y in 𝓝 x, χ ((y - round y) / ε) = 0 := by
  filter_upwards [Metric.ball_mem_nhds x (sub_pos.2 hRa)] with y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  refine comp_div_eq_zero_of_mul_le_abs hχR hε ?_
  have h₁ := hx (round y)
  have h₂ : |x - round y| ≤ |x - y| + |y - round y| := abs_sub_le _ _ _
  rw [abs_sub_comm x y] at h₂
  linarith

/-- Where the weight `χ((x - round x) / ε)` is nonzero, `x` lies within `R ε` of its nearest
integer, for a profile `χ` vanishing outside `(-R, R)`. -/
theorem abs_sub_round_lt_of_comp_sub_round_div_ne_zero {x : ℝ} (hχR : ∀ u, R ≤ |u| → χ u = 0)
    (hε : 0 < ε) (hx : χ ((x - round x) / ε) ≠ 0) : |x - round x| < R * ε := by
  by_contra hle
  exact hx (comp_div_eq_zero_of_mul_le_abs hχR hε (not_lt.1 hle))

/-- The `1`-periodic weight `x ↦ χ((x - round x) / ε)` is as smooth as `χ` once `χ` vanishes
outside `(-R, R)` with `R ε < 1 / 2`: near a half-integer it vanishes, elsewhere rounding is
locally constant. -/
theorem contDiff_comp_sub_round_div {n : WithTop ℕ∞} (hχ : ContDiff ℝ n χ)
    (hχR : ∀ u, R ≤ |u| → χ u = 0) (hε : 0 < ε) (hRε : R * ε < 1 / 2) :
    ContDiff ℝ n fun x : ℝ ↦ χ ((x - round x) / ε) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  rcases lt_or_ge |x - round x| (1 / 2) with hx | hx
  · have heq : (fun y : ℝ ↦ χ ((y - round y) / ε)) =ᶠ[𝓝 x] fun y ↦ χ ((y - round x) / ε) := by
      filter_upwards [eventually_round_eq hx] with y hy
      rw [hy]
    exact (hχ.comp ((contDiff_id.sub contDiff_const).div_const ε)).contDiffAt.congr_of_eventuallyEq
      heq
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (eventually_comp_sub_round_div_eq_zero hχR hε hRε fun j ↦ hx.trans (round_le x j))

end TauCeti
