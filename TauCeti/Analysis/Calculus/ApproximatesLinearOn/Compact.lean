/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Uniform linear approximation along a compact set

A strict derivative `g' x` of `g` at `x` approximates `g` on a neighbourhood of `x` with any
prescribed constant. If `g` has a strict derivative at every point of a compact set, then balls of
one common radius work at all of its points (`IsCompact.exists_approximatesLinearOn_ball`).
Continuity of `g'` along the set is not a hypothesis: near `x` the map `g - g' x` has a small
Lipschitz constant, which bounds its derivative `g' y - g' x`.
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
    exact ⟨U, hUo, hxU, happ, fun y hy ↦ ((hg y hy.1).hasFDerivAt.sub
      (g' x).hasFDerivAt).le_of_lipschitzOn (hUo.mem_nhds hy.2) happ.lipschitzOnWith⟩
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
