/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Uniform linear approximation along a compact set

A strict derivative `g' x` of `g` at `x` approximates `g` on a neighbourhood of `x` with any
prescribed constant. If `g` has a strict derivative at every point of a compact set, then balls of
one common radius work at all of its points (`IsCompact.exists_approximatesLinearOn_ball`).
Continuity of `g'` along the set is not a hypothesis: near `x` the map `g - g' x` has a small
Lipschitz constant, which bounds its derivative `g' y - g' x`.

If `g` is `C²` at the points of a compact set `s`, its increments `g (p + w) - g p` over a short
vector `w` depend on the base point `p ∈ s` in a Lipschitz way, with a constant proportional to
`‖w‖` (`IsCompact.exists_norm_image_add_sub_sub_le`). The points `p`, `q ∈ s` may be far apart, and
the segment between them need not be close to `s`.
-/

public section

open Metric Set
open scoped NNReal Topology

/-- **Uniform linear approximation along a compact set.** If `g` has strict derivative `g' x` at
every point `x` of a compact set `s`, then for every `c > 0` there is one radius `δ > 0` such that
`g' x` approximates `g` with constant `c` on the ball of radius `δ` around every `x ∈ s`. -/
theorem IsCompact.exists_approximatesLinearOn_ball {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {g : E → F} {g' : E → E →L[𝕜] F} {s : Set E} (hs : IsCompact s)
    (hg : ∀ x ∈ s, HasStrictFDerivAt g (g' x) x) {c : ℝ≥0} (hc : 0 < c) :
    ∃ δ > (0 : ℝ), ∀ x ∈ s, ApproximatesLinearOn g (g' x) (ball x δ) c := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hloc (x : s) : ∃ U : Set E, IsOpen U ∧ (x : E) ∈ U ∧
      ApproximatesLinearOn g (g' x) U (c / 2) ∧ ∀ y ∈ s ∩ U, ‖g' y - g' x‖ ≤ (c / 2 : ℝ≥0) := by
    obtain ⟨V, hV, happ⟩ := (hg x x.property).approximates_deriv_on_nhds (Or.inr hc2)
    obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.mp hV
    have happ := happ.mono_set hU
    exact ⟨U, hUo, hxU, happ, fun y hy ↦
      happ.norm_sub_le_of_hasFDerivAt (hUo.mem_nhds hy.2) (hg y hy.1).hasFDerivAt⟩
  choose U hUo hxU happ hnorm using hloc
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hs hUo
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU _⟩
  refine ⟨δ, hδ, fun x hx y hy z hz ↦ ?_⟩
  obtain ⟨i, hi⟩ := hball x hx
  have h1 := happ i y (hi hy) z (hi hz)
  have h2 := (g' x - g' i).le_of_opNorm_le (hnorm i x ⟨hx, hi (mem_ball_self hδ)⟩) (y - z)
  calc ‖g y - g z - g' x (y - z)‖
      = ‖(g y - g z - g' i (y - z)) - (g' x - g' i) (y - z)‖ := by
        rw [sub_apply]; abel_nf
    _ ≤ (c / 2 : ℝ≥0) * ‖y - z‖ + (c / 2 : ℝ≥0) * ‖y - z‖ :=
        (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = c * ‖y - z‖ := by push_cast; ring

/-- **Second differences along a compact set.** If `g` is `C²` at every point of a compact set `s`,
then there are `K ≥ 0` and `δ > 0` such that
`‖(g (p + w) - g p) - (g (q + w) - g q)‖ ≤ K ‖p - q‖ ‖w‖` for all `p, q ∈ s` and `‖w‖ ≤ δ`. -/
theorem IsCompact.exists_norm_image_add_sub_sub_le {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {g : E → F} {s : Set E} (hs : IsCompact s) (hg : ∀ x ∈ s, ContDiffAt 𝕜 2 g x) :
    ∃ K ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p ∈ s, ∀ q ∈ s, ∀ w : E, ‖w‖ ≤ δ →
      ‖(g (p + w) - g p) - (g (q + w) - g q)‖ ≤ K * ‖p - q‖ * ‖w‖ := by
  obtain ⟨δ₁, hδ₁, hdiff⟩ := hs.exists_cthickening_subset_open
    (isOpen_setOfPred_eventually_nhds (p := fun x ↦ DifferentiableAt 𝕜 g x))
    fun x hx ↦ ((hg x hx).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero
  obtain ⟨K, δ₂, hδ₂, hK⟩ := hs.exists_lipschitzOnWith_cthickening (f := fderiv 𝕜 g) fun x hx ↦
    ((hg x hx).fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  refine ⟨K, K.coe_nonneg, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp q hq w hw ↦ ?_⟩
  have hmem {δ : ℝ} (hδ : min δ₁ δ₂ ≤ δ) {x : E} (hx : x ∈ s) {v : E}
      (hv : v ∈ closedBall (0 : E) (min δ₁ δ₂)) : x + v ∈ cthickening δ s :=
    closedBall_subset_cthickening hx δ (by
      simpa [dist_eq_norm] using (mem_closedBall_zero_iff.1 hv).trans hδ)
  have hd {x : E} (hx : x ∈ s) {v : E} (hv : v ∈ closedBall (0 : E) (min δ₁ δ₂)) :
      HasFDerivAt (fun v ↦ g (x + v)) (fderiv 𝕜 g (x + v)) v :=
    (hasFDerivAt_comp_add_left x).2
      (hdiff (hmem (min_le_left _ _) hx hv)).self_of_nhds.hasFDerivAt
  let _ : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  -- The mean value inequality for `v ↦ g (p + v) - g (q + v)` on a ball around `0`.
  have h := (convex_closedBall (0 : E) (min δ₁ δ₂)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun v ↦ g (p + v) - g (q + v)) (C := K * ‖p - q‖)
    (fun v hv ↦ ((hd hp hv).sub (hd hq hv)).hasFDerivWithinAt)
    (fun v hv ↦ (hK.norm_sub_le (hmem (min_le_right _ _) hp hv)
      (hmem (min_le_right _ _) hq hv)).trans_eq (by rw [add_sub_add_right_eq_sub]))
    (mem_closedBall_self (lt_min hδ₁ hδ₂).le) (mem_closedBall_zero_iff.2 hw)
  simp only [add_zero, sub_zero] at h
  rwa [sub_sub_sub_comm]
