/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic

/-!
# Smooth approximation retaining local Lipschitz constants

A map which is Lipschitz on a neighbourhood of a compact set `s` has smooth approximations which are
uniformly close on `s` and whose derivative at each point `x` of `s` is bounded by the Lipschitz
constant of the map near `x`. This refines
`LipschitzOnWith.exists_contDiff_dist_lt_norm_fderiv_le`, where the bound is one constant for all
points of `s`.

## Main declarations

* `LipschitzOnWith.exists_contDiff_dist_lt_norm_fderiv_le_ball`: approximation at a fixed scale.
* `LipschitzOnWith.exists_seq_contDiff_tendstoUniformlyOn_eventually_norm_fderiv_le`: a sequence of
  approximations whose derivatives at `x` are eventually bounded by each local Lipschitz constant
  at `x`.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped Convolution ContDiff NNReal Topology

namespace LipschitzOnWith

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : ℝ≥0} {f : E → F}
  {s U : Set E}

/-- A map which is Lipschitz on a neighbourhood of a compact set `s` has smooth approximations,
uniformly close on `s`, whose derivative at each `x ∈ s` is bounded by every Lipschitz constant of
the map on the ball of radius `δ` about `x`. -/
theorem exists_contDiff_dist_lt_norm_fderiv_le_ball (hf : LipschitzOnWith K f U)
    (hs : IsCompact s) (hU : U ∈ 𝓝ˢ s) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ (∀ x ∈ s, dist (g x) (f x) < ε) ∧
      ∀ x ∈ s, ∀ L : ℝ≥0, LipschitzOnWith L f (ball x δ) → ‖fderiv ℝ g x‖ ≤ L := by
  obtain ⟨G, hG, hGf⟩ := hf.extend_finite_dimension
  obtain ⟨r, hr, hrU⟩ := hs.exists_thickening_subset_open isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hU)
  have hρ : 0 < min r δ / 2 := half_pos (lt_min hr hδ)
  borelize E
  obtain ⟨φ, hφ, hsmooth, -, herr⟩ := hG.exists_contDiffBump_normed_convolution hρ hε
  refine ⟨_, hsmooth, fun x hx ↦ ?_, fun x hx L hL ↦ ?_⟩
  · rw [hGf (interior_subset (hrU (self_subset_thickening hr s hx)))]
    exact herr x
  -- Near `x`, the mollification only sees values of `G` in `ball x (min r δ)`, where `G = f`.
  · have hmem {y t : E} (hy : y ∈ ball x (min r δ / 2)) (ht : t ∈ ball (0 : E) φ.rOut) :
        y - t ∈ ball x (min r δ) := by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      rw [mem_ball_zero_iff] at ht
      calc ‖y - t - x‖ ≤ ‖y - x‖ + ‖t‖ := by
            simpa only [sub_right_comm] using _root_.norm_sub_le (y - x) t
        _ < min r δ := by linarith
    have hGf' {z : E} (hz : z ∈ ball x (min r δ)) : G z = f z :=
      (hGf (interior_subset (hrU (ball_subset_thickening hx r
        (ball_subset_ball (min_le_left _ _) hz))))).symm
    refine norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds x hρ)
      (LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_)
    refine φ.dist_normed_convolution_le_of_dist_sub_le hG.continuous fun t ht ↦ ?_
    rw [hGf' (hmem hy ht), hGf' (hmem hz ht), ← dist_sub_right y z t]
    exact hL.dist_le_mul _ (ball_subset_ball (min_le_right _ _) (hmem hy ht)) _
      (ball_subset_ball (min_le_right _ _) (hmem hz ht))

/-- A map which is `K`-Lipschitz on a neighbourhood of a compact set `s` is the uniform limit on `s`
of smooth maps `g j` such that `‖Dg j‖ ≤ K` on `s`, and such that at each `x ∈ s` every Lipschitz
constant of the map near `x` bounds `‖Dg j(x)‖` for large `j`. -/
theorem exists_seq_contDiff_tendstoUniformlyOn_eventually_norm_fderiv_le
    (hf : LipschitzOnWith K f U) (hs : IsCompact s) (hU : U ∈ 𝓝ˢ s) :
    ∃ g : ℕ → E → F, (∀ j, ContDiff ℝ ∞ (g j)) ∧ TendstoUniformlyOn g f atTop s ∧
      (∀ j, ∀ x ∈ s, ‖fderiv ℝ (g j) x‖ ≤ K) ∧
      ∀ x ∈ s, ∀ L : ℝ≥0, ∀ V ∈ 𝓝 x, LipschitzOnWith L f V →
        ∀ᶠ j in atTop, ‖fderiv ℝ (g j) x‖ ≤ L := by
  obtain ⟨r, hr, hrU⟩ := hs.exists_thickening_subset_open isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hU)
  have hpos (j : ℕ) : 0 < min r (1 / ((j : ℝ) + 1)) := lt_min hr Nat.one_div_pos_of_nat
  choose g hg hgf hgL using fun j : ℕ ↦
    hf.exists_contDiff_dist_lt_norm_fderiv_le_ball hs hU (Nat.one_div_pos_of_nat (n := j)) (hpos j)
  refine ⟨g, hg, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_, fun j x hx ↦ hgL j x hx K ?_,
    fun x hx L V hV hL ↦ ?_⟩
  · filter_upwards [(tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 ε hε]
      with j hj x hx
    rw [dist_comm]
    exact (hgf j x hx).trans hj
  · exact hf.mono ((ball_subset_ball (min_le_left _ _)).trans
      ((ball_subset_thickening hx r).trans (hrU.trans interior_subset)))
  · obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
    filter_upwards [(tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 δ hδ] with j hj
    exact hgL j x hx L (hL.mono
      ((ball_subset_ball ((min_le_right _ _).trans hj.le)).trans hδV))

end LipschitzOnWith
