/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Approximation by nowhere vanishing maps into a space of larger dimension

A continuous map from a closed subset of a finite-dimensional real normed space `E` to a real
normed space `F` of larger dimension is uniformly approximated by continuous maps on `E` without
zeros. Extend the map to `E` (Tietze) and approximate the extension by a differentiable map. The
range of a differentiable map into a space of larger dimension has dense complement, so a small
translation of the approximation has no zeros.

## Main results

* `TauCeti.exists_continuous_forall_ne_zero_norm_sub_lt`: approximation by nowhere vanishing maps.

## References

* M. W. Hirsch, *Differential Topology*, Chapter 3.
-/

public section

open Module

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Approximation by nowhere vanishing maps.** A continuous map from a closed subset `K` of a
finite-dimensional space `E` to a space of larger dimension is uniformly approximated on `K` by
continuous maps on `E` without zeros. -/
theorem exists_continuous_forall_ne_zero_norm_sub_lt (hdim : finrank ℝ E < finrank ℝ F)
    {K : Set E} (hK : IsClosed K) {g : E → F} (hg : ContinuousOn g K) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E → F, Continuous h ∧ (∀ x, h x ≠ 0) ∧ ∀ x ∈ K, ‖h x - g x‖ < ε := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (pos_of_gt hdim)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hK
    (⟨K.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hg⟩ : C(K, F))
  -- Approximate the extension `G` by a differentiable map `f`, then translate `f` off zero.
  obtain ⟨f, hf, hfG, -⟩ := G.continuous.exists_contDiff_approx 1 continuous_const
    (fun _ ↦ half_pos hε)
  obtain ⟨c, hc, hcε⟩ := ((hf.differentiable one_ne_zero).dense_compl_range_of_finrank_lt_finrank
    hdim).exists_dist_lt 0 (half_pos hε)
  refine ⟨fun x ↦ f x - c, hf.continuous.sub continuous_const,
    fun x hx ↦ hc ⟨x, sub_eq_zero.1 hx⟩, fun x hx ↦ ?_⟩
  have hGx : G x = g x := congr($hG ⟨x, hx⟩)
  calc ‖f x - c - g x‖ = ‖(f x - G x) - c‖ := by rw [hGx]; congr 1; abel
    _ ≤ ‖f x - G x‖ + ‖c‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hfG x) (by simpa using hcε)
    _ = ε := add_halves ε

end TauCeti
