/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Convex.Lipschitz

/-!
# `C¹` functions along Lipschitz maps

A `C¹` function on a set `W` of unique differentiability need not be Lipschitz on `W` when `W` is
not convex, but it is Lipschitz along every Lipschitz map of a convex compact set into `W`: near
each point the composite is controlled by the differential, which is bounded along the compact
image, and on a convex set such local bounds give a global Lipschitz bound.

## Main results

* `ContDiffOn.exists_lipschitzOnWith_comp`: a `C¹` function on a set of unique differentiability
  is Lipschitz along every Lipschitz map of a convex compact set into this set.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace TauCeti

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **A `C¹` function is Lipschitz along Lipschitz maps.** If `u` is `C¹` on a set `W` of unique
differentiability and `γ` is a Lipschitz map of a convex compact set `s` into `W`, then `u ∘ γ` is
Lipschitz on `s`. -/
theorem _root_.ContDiffOn.exists_lipschitzOnWith_comp {u : F → G} {W : Set F} {γ : E → F}
    {s : Set E} {K : ℝ≥0} (hu : ContDiffOn ℝ 1 u W) (hW : UniqueDiffOn ℝ W) (hs : Convex ℝ s)
    (hs' : IsCompact s) (hγ : LipschitzOnWith K γ s) (hγW : MapsTo γ s W) :
    ∃ C, LipschitzOnWith C (u ∘ γ) s := by
  obtain ⟨M, hM⟩ := hs'.exists_bound_of_continuousOn
    ((hu.continuousOn_fderivWithin hW le_rfl).comp hγ.continuousOn hγW)
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, lipschitzOnWith_empty _ _⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ ht₀)
  refine ⟨((M + 1) * K).toNNReal, hs.lipschitzOnWith_of_locally_dist_le fun t ht ↦ ?_⟩
  have hd := (hu.differentiableOn one_ne_zero _ (hγW ht)).hasFDerivWithinAt.isLittleO.bound one_pos
  filter_upwards [((hγ.continuousOn t ht).tendsto_nhdsWithin hγW).eventually hd,
    self_mem_nhdsWithin] with r hr hrs
  have h1 : ‖fderivWithin ℝ u W (γ t) (γ r - γ t)‖ ≤ M * ‖γ r - γ t‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hM t ht)
  have h2 := norm_le_insert' (u (γ r) - u (γ t)) (fderivWithin ℝ u W (γ t) (γ r - γ t))
  have h3 : ‖γ r - γ t‖ ≤ K * dist r t := by
    rw [← dist_eq_norm]
    exact hγ.dist_le_mul r hrs t ht
  rw [Real.coe_toNNReal _ (mul_nonneg (by linarith) K.coe_nonneg), Function.comp_apply,
    Function.comp_apply, dist_eq_norm]
  calc ‖u (γ r) - u (γ t)‖ ≤ (M + 1) * ‖γ r - γ t‖ := by linarith
    _ ≤ (M + 1) * (K * dist r t) := by gcongr
    _ = (M + 1) * K * dist r t := by ring

end TauCeti
