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
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.ContDiff.Periodization
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Periodic extensions of functions from the annulus strip

The strip `ℝ × [a, b]` covers the annulus `(ℝ / ℤ) × [a, b]` under the deck translation
`(x, y) ↦ (x + 1, y)`, and a function on the annulus is a function on the strip which is
`1`-periodic in `x`. This file extends such functions from the closed strip to the whole plane,
keeping the periodicity.

* A function `Cⁿ` on the closed strip and `1`-periodic in `x` there is the restriction of a
  function `Cⁿ` on the plane and `1`-periodic in `x` everywhere
  (`TauCeti.exists_contDiff_periodic_eqOn_univ_prod_Icc`). Seeley's extension across the two
  boundary lines (`TauCeti.HalfSpaceExtension.exists_contDiff_eqOn_prod_Icc`) gives some extension,
  which need not be periodic off the strip; it is periodic in `x` over the heights `y ∈ [a, b]`, so
  it agrees there with a `C^n` function periodic in `x` everywhere
  (`TauCeti.exists_contDiff_eqOn_prod_univ_of_periodic`).
* A density `ρ` which is moreover positive on the strip `ℝ × [0, 1]` extends to a density `Cⁿ`
  on the plane, `1`-periodic in `x`, and bounded below by a positive constant
  (`TauCeti.exists_contDiff_periodic_le_eqOn_univ_prod_Icc`): a periodic extension is bounded below
  on a band `ℝ × (-δ, 1 + δ)` by compactness, and a bump function of the height, equal to `1` on
  `[0, 1]` and supported in the band, interpolates between it and the constant `1`. So `ρ dx ∧ dy`
  extends to a positive area form on the whole cylinder `(ℝ / ℤ) × ℝ` whose vertical integrals
  diverge, as the density normalization of the whole plane needs.
-/

public section

noncomputable section

open Function Set Metric

namespace TauCeti

/-- **Periodic extension from the strip.** A function `Cⁿ` on the closed strip `ℝ × [a, b]` and
`1`-periodic in `x` there is the restriction of a function `Cⁿ` on the whole plane and `1`-periodic
in `x` everywhere. -/
theorem exists_contDiff_periodic_eqOn_univ_prod_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {n : ℕ∞} {f : ℝ × ℝ → F} {a b : ℝ}
    (hf : ContDiffOn ℝ n f (univ ×ˢ Icc a b))
    (hper : ∀ x, ∀ y ∈ Icc a b, f (x + 1, y) = f (x, y)) :
    ∃ g : ℝ × ℝ → F, ContDiff ℝ n g ∧ (∀ x y, g (x + 1, y) = g (x, y)) ∧
      EqOn g f (univ ×ˢ Icc a b) := by
  obtain ⟨g, hg, hgf⟩ := HalfSpaceExtension.exists_contDiff_eqOn_prod_Icc hf
  -- With the coordinates exchanged, `g` is periodic in the second one over `y ∈ [a, b]`.
  have hswap : ContDiff ℝ n fun z : ℝ × ℝ ↦ (z.2, z.1) := contDiff_snd.prodMk contDiff_fst
  obtain ⟨g', hg', hg'g, hg'per⟩ := exists_contDiff_eqOn_prod_univ_of_periodic (hg.comp hswap)
    (s := Icc a b) fun y hy x ↦ by
      simp only [comp_apply]
      rw [hgf ⟨mem_univ _, hy⟩, hgf ⟨mem_univ _, hy⟩, hper x y hy]
  refine ⟨fun p ↦ g' (p.2, p.1), hg'.comp hswap, fun x y ↦ hg'per y x, fun p hp ↦ ?_⟩
  simp only
  rw [hg'g ⟨hp.2, mem_univ _⟩, comp_apply]
  exact hgf hp

/-- A function continuous on the plane, `1`-periodic in `x` and positive on the strip `ℝ × [0, 1]`
is bounded below by a positive constant on a band `ℝ × (-δ, 1 + δ)` around the strip. -/
private theorem exists_pos_forall_le_of_periodic {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hper : ∀ x y, g (x + 1, y) = g (x, y)) (hpos : ∀ x, ∀ y ∈ Icc (0 : ℝ) 1, 0 < g (x, y)) :
    ∃ m > 0, ∃ δ > 0, ∀ x, ∀ y ∈ Ioo (-δ) (1 + δ), m ≤ g (x, y) := by
  have hint (x y : ℝ) (k : ℤ) : g (x + k, y) = g (x, y) := by
    simpa using (show Periodic (fun x ↦ g (x, y)) 1 from fun x ↦ hper x y).int_mul k x
  -- The minimum of `g` over the unit square bounds `g` below on the strip.
  obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_isMinOn
      ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩ hg.continuousOn
  have hp₀pos : 0 < g p₀ := hpos p₀.1 p₀.2 hp₀.2
  have hstrip (x : ℝ) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : g p₀ ≤ g (x, y) :=
    calc g p₀ ≤ g (Int.fract x, y) := hmin ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, hy⟩
      _ = g (x, y) := by rw [← hint (Int.fract x) y ⌊x⌋, Int.fract_add_floor]
  -- The open set where `g > g p₀ / 2` contains the strip and is periodic, so it contains a band.
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_univ_prod_thickening_subset_open
    (W := {p | g p₀ / 2 < g p}) (isOpen_lt continuous_const hg)
    (fun x y k (h : g p₀ / 2 < g (x, y)) ↦ show g p₀ / 2 < g (x + k, y) by rwa [hint])
    fun p hp ↦ show g p₀ / 2 < g p by linarith [hstrip p.1 p.2 hp.2]
  refine ⟨g p₀ / 2, half_pos hp₀pos, δ, hδ, fun x y hy ↦ le_of_lt (hsub ⟨mem_univ _, ?_⟩)⟩
  rwa [Real.thickening_Icc hδ zero_le_one, zero_sub]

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
  obtain ⟨m, hm, δ, hδ, hgm⟩ := exists_pos_forall_le_of_periodic hg.continuous hgper
    fun x y hy ↦ by rw [hgρ (mk_mem_prod (mem_univ x) hy)]; exact hpos x y hy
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
