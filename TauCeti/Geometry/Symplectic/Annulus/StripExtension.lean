/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiff.PeriodicExtension
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Periodic extensions of densities from the annulus strip

The strip `ℝ × [a, b]` covers the annulus `(ℝ / ℤ) × [a, b]` under the deck translation
`(x, y) ↦ (x + 1, y)`, and a function on the annulus is a function on the strip which is
`1`-periodic in `x`. A function `Cⁿ` on the closed strip and `1`-periodic in `x` there is the
restriction of a function `Cⁿ` on the plane and `1`-periodic in `x` everywhere
(`TauCeti.exists_contDiff_periodic_eqOn_univ_prod_Icc`).

This file adds a positive lower bound. A density `ρ` which is moreover positive on the strip
`ℝ × [0, 1]` extends to a density `Cⁿ` on the plane, `1`-periodic in `x`, and bounded below by a
positive constant (`TauCeti.exists_contDiff_periodic_le_eqOn_univ_prod_Icc`): a periodic extension
is bounded below on a band `ℝ × (-δ, 1 + δ)` by compactness
(`TauCeti.IsCompact.exists_pos_forall_le_of_periodic`), and a bump function of the height,
equal to `1` on `[0, 1]` and supported in the band, interpolates between it and the constant `1`.
So `ρ dx ∧ dy` extends to a positive area form on the whole cylinder `(ℝ / ℤ) × ℝ` whose vertical
integrals diverge, as the density normalization of the whole plane needs.
-/

public section

noncomputable section

open Function Set Metric

namespace TauCeti

/-- **Periodic densities bounded below.** A density `Cⁿ`, `1`-periodic in `x` and positive on the
closed strip `ℝ × [0, 1]` is the restriction of a density `Cⁿ` on the whole plane, `1`-periodic in
`x` everywhere and bounded below by a positive constant. -/
theorem exists_contDiff_periodic_le_eqOn_univ_prod_Icc {n : ℕ∞} {ρ : ℝ × ℝ → ℝ}
    (hρ : ContDiffOn ℝ n ρ (univ ×ˢ Icc 0 1))
    (hper : ∀ x, ∀ y ∈ Icc (0 : ℝ) 1, ρ (x + 1, y) = ρ (x, y))
    (hpos : ∀ x, ∀ y ∈ Icc (0 : ℝ) 1, 0 < ρ (x, y)) :
    ∃ ρ' : ℝ × ℝ → ℝ, ContDiff ℝ n ρ' ∧ (∀ x y, ρ' (x + 1, y) = ρ' (x, y)) ∧
      (∃ c > 0, ∀ p, c ≤ ρ' p) ∧ EqOn ρ' ρ (univ ×ˢ Icc 0 1) := by
  obtain ⟨g, hg, hgper, hgρ⟩ := exists_contDiff_periodic_eqOn_univ_prod_Icc hρ hper
  obtain ⟨m, hm, δ, hδ, hgm⟩ := isCompact_Icc.exists_pos_forall_le_of_periodic hg.continuous hgper
    fun x y hy ↦ by rw [hgρ (mk_mem_prod (mem_univ x) hy)]; exact hpos x y hy
  rw [Real.thickening_Icc hδ zero_le_one, zero_sub] at hgm
  -- A bump `χ` of the height, equal to `1` on `[0, 1]` and supported in `(-δ, 1 + δ)`, replaces
  -- `g` by `1` outside the band on which `g ≥ m`.
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1 / 2 + δ, by norm_num, by linarith⟩
  have hχband {y : ℝ} (hy : χ y ≠ 0) : y ∈ Ioo (-δ) (1 + δ) := by
    have h : y ∈ ball (1 / 2 : ℝ) (1 / 2 + δ) := χ.support_eq ▸ hy
    rw [Real.ball_eq_Ioo] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hχstrip {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : χ y = 1 :=
    χ.one_of_mem_closedBall (by rw [Real.closedBall_eq_Icc]; exact ⟨by linarith [hy.1],
      by linarith [hy.2]⟩)
  refine ⟨fun p ↦ χ p.2 * g p + (1 - χ p.2),
    ((χ.contDiff.comp contDiff_snd).mul hg).add (contDiff_const.sub (χ.contDiff.comp contDiff_snd)),
    fun x y ↦ by simp only [hgper], ⟨min m 1, lt_min hm one_pos, fun p ↦ ?_⟩, fun p hp ↦ ?_⟩
  · -- A convex combination of `g p ≥ m` and `1`, where the bump does not vanish.
    rcases eq_or_ne (χ p.2) 0 with h | h
    · simp [h]
    · have hgp : min m 1 ≤ g p := (min_le_left _ _).trans (hgm p.1 p.2 (hχband h))
      nlinarith [χ.nonneg (x := p.2), χ.le_one (x := p.2), min_le_right m 1]
  · simp [hχstrip hp.2, hgρ hp]

end TauCeti
